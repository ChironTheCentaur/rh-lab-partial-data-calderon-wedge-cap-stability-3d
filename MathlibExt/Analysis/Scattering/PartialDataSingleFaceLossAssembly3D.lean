/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D

/-!
# Assembly of the partial-to-full loss `hloss` (AH89, rung 2, piece b2): cutoffs and frame cover

The shell estimate `abs_weakAnisoDtNPairing_sub_le_shell` bounds the full DtN pairing difference
by `L²` norms of `w = u₁ - u₂` weighted by two cutoffs `ψ`, `ζ`. This file supplies

* **Step A (explicit cutoffs).** `psiCut a b` and `zetaCut a' a b b'`, products over the three
  coordinates of the 1-D cutoff `cut1 a b t = s((b - t)/(b - a)) s((b + t)/(b - a))`,
  `s = Real.smoothTransition`. `psiCut a b = 1` on the cube `‖x‖_∞ ≤ a`, `0` off `‖x‖_∞ < b`;
  `zetaCut = 1` on the frame `a ≤ ‖x‖_∞ ≤ b` and vanishes, with its gradient, off the frame
  `a' ≤ ‖x‖_∞ ≤ b'`. Gradient bounds are explicit in `stepSlope = ⨆ |s'|`:
  `|∂ⱼ psiCut| ≤ 2 stepSlope / (b - a)`,
  `|∂ⱼ zetaCut| ≤ 2 stepSlope / (b' - b) + 2 stepSlope / (a - a')`.
  `shell_inputs` packages exactly the cutoff hypotheses of `abs_weakAnisoDtNPairing_sub_le_shell`,
  and `integral_sq_zetaCut_mul_le`, `integral_sq_mul_grad_zetaCut_le` reduce its two `w`-norms
  to `∫_{frame} w²`.
* **Step B (finite ball cover).** `frameGrid a' b' ρ`: at most `(⌊4b'/ρ⌋₊ + 1)³` points of the
  frame `frameSet (a' - ρ) (b' + ρ)` whose closed `ρ`-balls cover `frameSet a' b'`; hence
  `∫_{frameSet a' b'} g ≤ #frameGrid · M` whenever `∫_{B̄(p, ρ)} g ≤ M` at every grid point
  (`setIntegral_frameSet_le_card_mul`).

## Not in this file (yet)

Steps C–G of the handoff (transport of the smooth slab representative to the half-ball estimate,
the data hypothesis, the chain around the frame, the complex split, and `hloss` itself). They use
the inputs S1–S3 (smooth representatives near the face and in the interior), which land in other
threads; until then the assembly is conditional on them.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D

/-! ## Step A.1: the smooth step and its slope -/

theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases lt_or_ge t 0 with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      (eventually_lt_nhds h).mono fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [this.deriv_eq, deriv_const]
  · have h1 : 1 < t := by
      by_contra h1; exact ht ⟨h, not_lt.1 h1⟩
    have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      (eventually_gt_nhds h1).mono fun s hs => Real.smoothTransition.one_of_one_le hs.le
    rw [this.deriv_eq, deriv_const]

theorem bddAbove_abs_deriv_smoothTransition :
    BddAbove (Set.range fun t => |deriv Real.smoothTransition t|) := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨t, rfl⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  · dsimp only; rw [deriv_smoothTransition_eq_zero ht, abs_zero]; exact le_max_right _ _

/-- The slope bound `sup |s'|` of Mathlib's smooth step `s = Real.smoothTransition`. -/
def stepSlope : ℝ := ⨆ t, |deriv Real.smoothTransition t|

theorem abs_deriv_smoothTransition_le (t : ℝ) :
    |deriv Real.smoothTransition t| ≤ stepSlope :=
  le_ciSup bddAbove_abs_deriv_smoothTransition t

theorem stepSlope_nonneg : 0 ≤ stepSlope :=
  (abs_nonneg _).trans (abs_deriv_smoothTransition_le 0)

/-! ## Step A.2: the 1-D cutoff -/

/-- The 1-D cutoff: `1` on `[-a, a]`, `0` off `(-b, b)`. -/
def cut1 (a b t : ℝ) : ℝ :=
  Real.smoothTransition ((b - t) / (b - a)) * Real.smoothTransition ((b + t) / (b - a))

theorem contDiff_cut1 (a b : ℝ) : ContDiff ℝ ∞ (cut1 a b) := by
  unfold cut1
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const _))

theorem cut1_nonneg (a b t : ℝ) : 0 ≤ cut1 a b t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem mul_le_one_of_le {p q : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1) (_hq0 : 0 ≤ q) (hq : q ≤ 1) :
    p * q ≤ 1 := by nlinarith

theorem cut1_le_one (a b t : ℝ) : cut1 a b t ≤ 1 :=
  mul_le_one_of_le (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)

theorem abs_cut1_le_one (a b t : ℝ) : |cut1 a b t| ≤ 1 := by
  rw [abs_of_nonneg (cut1_nonneg a b t)]; exact cut1_le_one a b t

theorem cut1_eq_one {a b t : ℝ} (hab : a < b) (ht : |t| ≤ a) : cut1 a b t = 1 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h1 : 1 ≤ (b - t) / (b - a) := by
    rw [le_div_iff₀ hba]; linarith [le_abs_self t]
  have h2 : 1 ≤ (b + t) / (b - a) := by
    rw [le_div_iff₀ hba]; linarith [neg_abs_le t]
  unfold cut1
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, one_mul]

theorem cut1_eq_zero {a b t : ℝ} (hab : a < b) (ht : b ≤ |t|) : cut1 a b t = 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  unfold cut1
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
      hba.le), zero_mul]
  · rw [abs_of_neg h] at ht
    rw [Real.smoothTransition.zero_of_nonpos (x := (b + t) / (b - a))
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le), mul_zero]

theorem abs_deriv_cut1_le {a b : ℝ} (hab : a < b) (t : ℝ) :
    |deriv (cut1 a b) t| ≤ 2 * stepSlope / (b - a) := by
  have hba : 0 < b - a := sub_pos.2 hab
  set s := Real.smoothTransition
  have hs : ∀ u, HasDerivAt s (deriv s u) u := fun u =>
    ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num) u).hasDerivAt
  have hu : HasDerivAt (fun t : ℝ => (b - t) / (b - a)) (-1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).const_sub b).div_const (b - a)
  have hv : HasDerivAt (fun t : ℝ => (b + t) / (b - a)) (1 / (b - a)) t := by
    simpa using ((hasDerivAt_id t).const_add b).div_const (b - a)
  have hd := ((hs _).comp t hu).mul ((hs _).comp t hv)
  have heq : deriv (cut1 a b) t = deriv s ((b - t) / (b - a)) * (-1 / (b - a)) *
      s ((b + t) / (b - a)) + s ((b - t) / (b - a)) *
        (deriv s ((b + t) / (b - a)) * (1 / (b - a))) := hd.deriv
  rw [heq]
  have h1 := abs_deriv_smoothTransition_le ((b - t) / (b - a))
  have h2 := abs_deriv_smoothTransition_le ((b + t) / (b - a))
  have h3 : |s ((b + t) / (b - a))| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have h4 : |s ((b - t) / (b - a))| ≤ 1 := by
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  have hinv : |1 / (b - a)| = 1 / (b - a) := abs_of_pos (by positivity)
  have hinv' : |-1 / (b - a)| = 1 / (b - a) := by rw [neg_div, abs_neg, hinv]
  have hK := stepSlope_nonneg
  calc _ ≤ |deriv s ((b - t) / (b - a)) * (-1 / (b - a)) * s ((b + t) / (b - a))| +
        |s ((b - t) / (b - a)) * (deriv s ((b + t) / (b - a)) * (1 / (b - a)))| :=
        abs_add_le _ _
    _ = |deriv s ((b - t) / (b - a))| * (1 / (b - a)) * |s ((b + t) / (b - a))| +
        |s ((b - t) / (b - a))| * (|deriv s ((b + t) / (b - a))| * (1 / (b - a))) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, hinv, hinv']
    _ ≤ stepSlope * (1 / (b - a)) * 1 + 1 * (stepSlope * (1 / (b - a))) := by
        have hp : 0 ≤ 1 / (b - a) := by positivity
        gcongr
    _ = 2 * stepSlope / (b - a) := by ring

/-! ## Step A.3: products over the coordinates -/

theorem continuous_supNorm3 : Continuous supNorm3 := by
  unfold supNorm3
  have hc : ∀ i : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  exact ((hc 0).abs.max ((hc 1).abs.max (hc 2).abs))

theorem supNorm3_nonneg (x : EuclideanSpace ℝ (Fin 3)) : 0 ≤ supNorm3 x :=
  (abs_nonneg _).trans (abs_le_supNorm3 x 0)

theorem exists_abs_eq_supNorm3 (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ i : Fin 3, |x i| = supNorm3 x := by
  unfold supNorm3
  rcases le_total |x 0| (max |x 1| |x 2|) with h | h
  · rcases le_total |x 1| |x 2| with h' | h'
    · exact ⟨2, by rw [max_eq_right h', max_eq_right (by rwa [max_eq_right h'] at h)]⟩
    · exact ⟨1, by rw [max_eq_left h', max_eq_right (by rwa [max_eq_left h'] at h)]⟩
  · exact ⟨0, (max_eq_left h).symm⟩

theorem isClosed_frameSet (r m : ℝ) : IsClosed (frameSet r m) :=
  (isClosed_le continuous_const continuous_supNorm3).inter
    (isClosed_le continuous_supNorm3 continuous_const)

theorem measurableSet_frameSet (r m : ℝ) : MeasurableSet (frameSet r m) :=
  (isClosed_frameSet r m).measurableSet

/-- The product `c(x₀) c(x₁) c(x₂)` of a 1-D profile. -/
def cube3 (c : ℝ → ℝ) (x : R3) : ℝ := c (x 0) * c (x 1) * c (x 2)

theorem contDiff_cube3 {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) : ContDiff ℝ ∞ (cube3 c) := by
  unfold cube3
  exact ((hc.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
    (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
    (hc.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

theorem gradVec_eq_deriv_line {f : R3 → ℝ} (hf : Differentiable ℝ f) (x : R3) (j : Fin 3) :
    gradVec f x j = deriv (fun s : ℝ => f (x + s • EuclideanSpace.single j (1 : ℝ))) 0 := by
  have hl : HasDerivAt (fun s : ℝ => x + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have h := (hf (x + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hl
  rw [zero_smul, add_zero] at h
  exact h.deriv.symm

theorem abs_gradVec_cube3_le {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hc1 : ∀ t, |c t| ≤ 1)
    {K : ℝ} (hK : ∀ t, |deriv c t| ≤ K) (x : R3) (j : Fin 3) :
    |gradVec (cube3 c) x j| ≤ K := by
  have hd : Differentiable ℝ c := hc.differentiable (by simp)
  rw [gradVec_eq_deriv_line ((contDiff_cube3 hc).differentiable (by simp))]
  have hsh : ∀ y : ℝ, HasDerivAt (fun s : ℝ => c (y + s)) (deriv c y) 0 := fun y => by
    have h := HasDerivAt.comp_const_add y 0 (hd (y + 0)).hasDerivAt
    rw [add_zero] at h
    exact h
  have hab : ∀ p q : ℝ, |p| ≤ 1 → |q| ≤ 1 → ∀ d : ℝ, |d| ≤ K → |d * (p * q)| ≤ K := by
    intro p q hp hq d hdK
    rw [abs_mul, abs_mul]
    have : |p| * |q| ≤ 1 := mul_le_one_of_le (abs_nonneg _) hp (abs_nonneg _) hq
    nlinarith [abs_nonneg d, abs_nonneg p, abs_nonneg q, mul_nonneg (abs_nonneg p) (abs_nonneg q)]
  fin_cases j
  · have he : (fun s : ℝ => cube3 c (x + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
        fun s => c (x 0 + s) * (c (x 1) * c (x 2)) := by
      funext s; simp [cube3]; ring
    simp only [Fin.zero_eta, Fin.isValue] at he ⊢
    rw [he, ((hsh (x 0)).mul_const _).deriv]
    exact hab _ _ (hc1 _) (hc1 _) _ (hK _)
  · have he : (fun s : ℝ => cube3 c (x + s • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) =
        fun s => c (x 1 + s) * (c (x 0) * c (x 2)) := by
      funext s; simp [cube3]; ring
    simp only [Fin.mk_one, Fin.isValue] at he ⊢
    rw [he, ((hsh (x 1)).mul_const _).deriv]
    exact hab _ _ (hc1 _) (hc1 _) _ (hK _)
  · have he : (fun s : ℝ => cube3 c (x + s • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
        fun s => c (x 2 + s) * (c (x 0) * c (x 1)) := by
      funext s; simp [cube3]; ring
    simp only [Fin.reduceFinMk, Fin.isValue] at he ⊢
    rw [he, ((hsh (x 2)).mul_const _).deriv]
    exact hab _ _ (hc1 _) (hc1 _) _ (hK _)

theorem abs_cube3_le_one {c : ℝ → ℝ} (hc1 : ∀ t, |c t| ≤ 1) (x : R3) : |cube3 c x| ≤ 1 := by
  unfold cube3
  rw [abs_mul, abs_mul]
  have h01 : |c (x 0)| * |c (x 1)| ≤ 1 :=
    mul_le_one_of_le (abs_nonneg _) (hc1 _) (abs_nonneg _) (hc1 _)
  exact mul_le_one_of_le (by positivity) h01 (abs_nonneg _) (hc1 _)

theorem cube3_cut1_eq_one {a b : ℝ} (hab : a < b) {x : R3} (hx : supNorm3 x ≤ a) :
    cube3 (cut1 a b) x = 1 := by
  unfold cube3
  rw [cut1_eq_one hab ((abs_le_supNorm3 x 0).trans hx), cut1_eq_one hab
    ((abs_le_supNorm3 x 1).trans hx), cut1_eq_one hab ((abs_le_supNorm3 x 2).trans hx)]
  ring

theorem cube3_cut1_eq_zero {a b : ℝ} (hab : a < b) {x : R3} (hx : b ≤ supNorm3 x) :
    cube3 (cut1 a b) x = 0 := by
  obtain ⟨i, hi⟩ := exists_abs_eq_supNorm3 x
  have h0 : cut1 a b (x i) = 0 := cut1_eq_zero hab (hi ▸ hx)
  unfold cube3
  fin_cases i
  · simp only [Fin.zero_eta] at h0; rw [h0]; ring
  · simp only [Fin.mk_one] at h0; rw [h0]; ring
  · simp only [Fin.reduceFinMk] at h0; rw [h0]; ring

theorem gradVec_eq_zero_of_eventuallyEq {f : R3 → ℝ} {x : R3} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) (j : Fin 3) : gradVec f x j = 0 := by
  unfold gradVec
  rw [h.fderiv_eq, fderiv_const_apply]; rfl

theorem cube3_cut1_eventually_one {a b : ℝ} (hab : a < b) {x : R3} (hx : supNorm3 x < a) :
    cube3 (cut1 a b) =ᶠ[𝓝 x] fun _ => 1 :=
  Filter.eventually_of_mem ((continuous_supNorm3.isOpen_preimage _ isOpen_Iio).mem_nhds hx)
    fun _ hy => cube3_cut1_eq_one hab (le_of_lt hy)

theorem cube3_cut1_eventually_zero {a b : ℝ} (hab : a < b) {x : R3} (hx : b < supNorm3 x) :
    cube3 (cut1 a b) =ᶠ[𝓝 x] fun _ => 0 :=
  Filter.eventually_of_mem ((continuous_supNorm3.isOpen_preimage _ isOpen_Ioi).mem_nhds hx)
    fun _ hy => cube3_cut1_eq_zero hab (le_of_lt hy)

/-! ## Step A.4: the two cutoffs of the shell estimate -/

/-- `ψ`: `1` on `‖x‖_∞ ≤ a`, `0` on `‖x‖_∞ ≥ b`. -/
def psiCut (a b : ℝ) : R3 → ℝ := cube3 (cut1 a b)

/-- `ζ`: `1` on `a ≤ ‖x‖_∞ ≤ b`, `0` off `a' < ‖x‖_∞ < b'`. -/
def zetaCut (a' a b b' : ℝ) (x : R3) : ℝ := cube3 (cut1 b b') x * (1 - cube3 (cut1 a' a) x)

/-- Gradient bound of `psiCut`. -/
def psiSlope (a b : ℝ) : ℝ := 2 * stepSlope / (b - a)

/-- Gradient bound of `zetaCut`. -/
def zetaSlope (a' a b b' : ℝ) : ℝ := 2 * stepSlope / (b' - b) + 2 * stepSlope / (a - a')

theorem contDiff_psiCut (a b : ℝ) : ContDiff ℝ ∞ (psiCut a b) := contDiff_cube3 (contDiff_cut1 a b)

theorem contDiff_zetaCut (a' a b b' : ℝ) : ContDiff ℝ ∞ (zetaCut a' a b b') := by
  unfold zetaCut
  exact (contDiff_cube3 (contDiff_cut1 b b')).mul (contDiff_const.sub
    (contDiff_cube3 (contDiff_cut1 a' a)))

theorem abs_gradVec_psiCut_le {a b : ℝ} (hab : a < b) (x : R3) (j : Fin 3) :
    |gradVec (psiCut a b) x j| ≤ psiSlope a b :=
  abs_gradVec_cube3_le (contDiff_cut1 a b) (abs_cut1_le_one a b) (abs_deriv_cut1_le hab) x j

theorem psiSlope_nonneg {a b : ℝ} (hab : a < b) : 0 ≤ psiSlope a b := by
  unfold psiSlope; have := stepSlope_nonneg; have : 0 < b - a := sub_pos.2 hab; positivity

theorem zetaSlope_nonneg {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') : 0 ≤ zetaSlope a' a b b' := by
  unfold zetaSlope; have := stepSlope_nonneg
  have : 0 < b' - b := sub_pos.2 hb; have : 0 < a - a' := sub_pos.2 ha; positivity

theorem psiCut_eq_one {a b : ℝ} (hab : a < b) {x : R3} (hx : supNorm3 x ≤ a) : psiCut a b x = 1 :=
  cube3_cut1_eq_one hab hx

theorem psiCut_eq_zero {a b : ℝ} (hab : a < b) {x : R3} (hx : b ≤ supNorm3 x) :
    psiCut a b x = 0 :=
  cube3_cut1_eq_zero hab hx

/-- Inside the cube `‖x‖_∞ < a`, `ψ = 1` and `∇ψ = 0`. -/
theorem psiCut_inner {a b : ℝ} (hab : a < b) {x : R3} (hx : supNorm3 x < a) :
    psiCut a b x = 1 ∧ ∀ j : Fin 3, gradVec (psiCut a b) x j = 0 :=
  ⟨psiCut_eq_one hab hx.le, gradVec_eq_zero_of_eventuallyEq (cube3_cut1_eventually_one hab hx)⟩

/-- `∇ψ ≠ 0` only on the frame `a ≤ ‖x‖_∞ ≤ b`. -/
theorem mem_frameSet_of_gradVec_psiCut_ne {a b : ℝ} (hab : a < b) {x : R3} {j : Fin 3}
    (hx : gradVec (psiCut a b) x j ≠ 0) : x ∈ frameSet a b := by
  refine ⟨not_lt.1 fun h => hx ((psiCut_inner hab h).2 j), not_lt.1 fun h => hx ?_⟩
  exact gradVec_eq_zero_of_eventuallyEq (cube3_cut1_eventually_zero hab h) j

/-- `ψ` vanishes on `∂Q_L` once `b ≤ L/2`. -/
theorem vanishesBoxBdryR_psiCut {a b L : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hbL : b ≤ L / 2) :
    VanishesBoxBdryR L (psiCut a b) := by
  intro j y _
  have hL : 0 < L / 2 := by linarith
  have hcoord : ∀ t : ℝ, (boxPoint b3 j t y) j = t := fun t => by
    have := boxPoint_inner_same b3 j t y
    simpa [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using this
  constructor
  · refine psiCut_eq_zero hab (le_trans ?_ (abs_le_supNorm3 _ j))
    rw [hcoord, abs_of_pos hL]; exact hbL
  · refine psiCut_eq_zero hab (le_trans ?_ (abs_le_supNorm3 _ j))
    rw [hcoord, show -L / 2 = -(L / 2) by ring, abs_neg, abs_of_pos hL]; exact hbL

theorem abs_zetaCut_le_one (a' a b b' : ℝ) (x : R3) : |zetaCut a' a b b' x| ≤ 1 := by
  unfold zetaCut
  have h1 : 0 ≤ cube3 (cut1 b b') x := by
    unfold cube3; exact mul_nonneg (mul_nonneg (cut1_nonneg _ _ _) (cut1_nonneg _ _ _))
      (cut1_nonneg _ _ _)
  have h2 : cube3 (cut1 b b') x ≤ 1 :=
    (le_abs_self _).trans (abs_cube3_le_one (abs_cut1_le_one _ _) x)
  have h3 : 0 ≤ cube3 (cut1 a' a) x := by
    unfold cube3; exact mul_nonneg (mul_nonneg (cut1_nonneg _ _ _) (cut1_nonneg _ _ _))
      (cut1_nonneg _ _ _)
  have h4 : cube3 (cut1 a' a) x ≤ 1 :=
    (le_abs_self _).trans (abs_cube3_le_one (abs_cut1_le_one _ _) x)
  rw [abs_of_nonneg (mul_nonneg h1 (by linarith))]
  nlinarith

theorem gradVec_mul {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (x : R3) (j : Fin 3) :
    gradVec (fun y => f y * g y) x j = f x * gradVec g x j + g x * gradVec f x j := by
  unfold gradVec
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp [smul_eq_mul]

theorem gradVec_const_sub (g : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradVec (fun y => 1 - g y) x j = -gradVec g x j := by
  unfold gradVec
  rw [fderiv_const_sub]
  simp

theorem abs_gradVec_zetaCut_le {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') (x : R3) (j : Fin 3) :
    |gradVec (zetaCut a' a b b') x j| ≤ zetaSlope a' a b b' := by
  have hdo : Differentiable ℝ (cube3 (cut1 b b')) :=
    (contDiff_cube3 (contDiff_cut1 b b')).differentiable (by simp)
  have hdi : Differentiable ℝ (cube3 (cut1 a' a)) :=
    (contDiff_cube3 (contDiff_cut1 a' a)).differentiable (by simp)
  have hdi' : Differentiable ℝ (fun y => 1 - cube3 (cut1 a' a) y) :=
    (differentiable_const _).sub hdi
  have he : zetaCut a' a b b' = fun y => cube3 (cut1 b b') y * (1 - cube3 (cut1 a' a) y) := rfl
  rw [he, gradVec_mul hdo hdi', gradVec_const_sub]
  have go := abs_gradVec_cube3_le (contDiff_cut1 b b') (abs_cut1_le_one b b')
    (abs_deriv_cut1_le hb) x j
  have gi := abs_gradVec_cube3_le (contDiff_cut1 a' a) (abs_cut1_le_one a' a)
    (abs_deriv_cut1_le ha) x j
  have co := abs_cube3_le_one (abs_cut1_le_one b b') x
  have ci0 : 0 ≤ cube3 (cut1 a' a) x := by
    unfold cube3; exact mul_nonneg (mul_nonneg (cut1_nonneg _ _ _) (cut1_nonneg _ _ _))
      (cut1_nonneg _ _ _)
  have ci1 : cube3 (cut1 a' a) x ≤ 1 :=
    (le_abs_self _).trans (abs_cube3_le_one (abs_cut1_le_one _ _) x)
  have ci : |1 - cube3 (cut1 a' a) x| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  unfold zetaSlope
  calc _ ≤ |cube3 (cut1 b b') x * -gradVec (cube3 (cut1 a' a)) x j| +
        |(1 - cube3 (cut1 a' a) x) * gradVec (cube3 (cut1 b b')) x j| := abs_add_le _ _
    _ = |cube3 (cut1 b b') x| * |gradVec (cube3 (cut1 a' a)) x j| +
        |1 - cube3 (cut1 a' a) x| * |gradVec (cube3 (cut1 b b')) x j| := by
        rw [abs_mul, abs_mul, abs_neg]
    _ ≤ 1 * (2 * stepSlope / (a - a')) + 1 * (2 * stepSlope / (b' - b)) := by
        gcongr
    _ = _ := by ring

/-- `ζ = 1` on the frame `a ≤ ‖x‖_∞ ≤ b`. -/
theorem zetaCut_eq_one {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') {x : R3}
    (hx : x ∈ frameSet a b) : zetaCut a' a b b' x = 1 := by
  unfold zetaCut
  rw [cube3_cut1_eq_one hb hx.2, cube3_cut1_eq_zero ha hx.1]; ring

/-- Off the frame `a' ≤ ‖x‖_∞ ≤ b'`, `ζ` vanishes with its gradient (locally). -/
theorem zetaCut_eventually_zero {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') {x : R3}
    (hx : x ∉ frameSet a' b') : zetaCut a' a b b' =ᶠ[𝓝 x] fun _ => 0 := by
  simp only [frameSet, mem_ofPred_eq, not_and_or, not_le] at hx
  rcases hx with h | h
  · exact (cube3_cut1_eventually_one ha h).mono fun y hy => by
      unfold zetaCut; rw [hy]; ring
  · exact (cube3_cut1_eventually_zero hb h).mono fun y hy => by
      unfold zetaCut; rw [hy]; ring

theorem zetaCut_off_frame {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') {x : R3}
    (hx : x ∉ frameSet a' b') :
    zetaCut a' a b b' x = 0 ∧ ∀ j : Fin 3, gradVec (zetaCut a' a b b') x j = 0 :=
  ⟨(zetaCut_eventually_zero ha hb hx).self_of_nhds,
    gradVec_eq_zero_of_eventuallyEq (zetaCut_eventually_zero ha hb hx)⟩

/-- **The cutoff hypotheses of `abs_weakAnisoDtNPairing_sub_le_shell`.** For a region `S`
(where the tensors differ from `1`) inside the cube `‖x‖_∞ < a'`, and `a' < a < b < b'`,
`b ≤ L/2`, the cutoffs `psiCut a b`, `zetaCut a' a b b'` satisfy all the cutoff hypotheses
of the shell estimate, with `Kψ = psiSlope a b`, `Kζ = zetaSlope a' a b b'`. -/
theorem shell_inputs {L a' a b b' : ℝ} (ha0 : 0 ≤ a) (ha : a' < a) (hab : a < b) (hb : b < b')
    (hbL : b ≤ L / 2) {S : R3 → Prop} (hS : ∀ x, S x → supNorm3 x < a') :
    ContDiff ℝ 2 (psiCut a b) ∧ VanishesBoxBdryR L (psiCut a b) ∧
      (∀ x, S x → psiCut a b x = 1 ∧ ∀ j : Fin 3, gradVec (psiCut a b) x j = 0) ∧
      (∀ x j, |gradVec (psiCut a b) x j| ≤ psiSlope a b) ∧
      ContDiff ℝ 2 (zetaCut a' a b b') ∧ (∀ x, |zetaCut a' a b b' x| ≤ 1) ∧
      (∀ x j, |gradVec (zetaCut a' a b b') x j| ≤ zetaSlope a' a b b') ∧
      (∀ x, S x → zetaCut a' a b b' x = 0 ∧ ∀ j : Fin 3, gradVec (zetaCut a' a b b') x j = 0) ∧
      (∀ x j, gradVec (psiCut a b) x j ≠ 0 → zetaCut a' a b b' x = 1) := by
  refine ⟨(contDiff_psiCut a b).of_le (by simp), vanishesBoxBdryR_psiCut ha0 hab hbL,
    fun x hx => psiCut_inner hab ((hS x hx).trans ha), abs_gradVec_psiCut_le hab,
    (contDiff_zetaCut a' a b b').of_le (by simp), abs_zetaCut_le_one a' a b b',
    abs_gradVec_zetaCut_le ha hb, fun x hx => zetaCut_off_frame ha hb ?_,
    fun x j hx => zetaCut_eq_one ha hb (mem_frameSet_of_gradVec_psiCut_ne hab hx)⟩
  exact fun h => absurd h.1 (not_le.2 (hS x hx))

/-! ## Step A.5: the two `w`-norms of the shell estimate on the frame -/

theorem integral_sq_zetaCut_mul_le {a' a b b' : ℝ} (ha : a' < a) (hb : b < b') {μ : Measure R3}
    {f : R3 → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, (zetaCut a' a b b' x * f x) ^ 2 ∂μ ≤ ∫ x in frameSet a' b', f x ^ 2 ∂μ := by
  rw [← integral_indicator (measurableSet_frameSet a' b')]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _)
    (hf.indicator (measurableSet_frameSet a' b')) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ frameSet a' b'
  · dsimp only; rw [indicator_of_mem hx, mul_pow]
    have : zetaCut a' a b b' x ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_zetaCut_le_one a' a b b' x, abs_nonneg (zetaCut a' a b b' x)]
    nlinarith [sq_nonneg (f x)]
  · dsimp only; rw [indicator_of_notMem hx, (zetaCut_off_frame ha hb hx).1]; simp

theorem integral_sq_mul_grad_zetaCut_le {a' a b b' : ℝ} (ha : a' < a) (hb : b < b')
    {μ : Measure R3} {f : R3 → ℝ} (hf : Integrable (fun x => f x ^ 2) μ) :
    ∫ x, f x ^ 2 * ∑ j : Fin 3, gradVec (zetaCut a' a b b') x j ^ 2 ∂μ ≤
      3 * zetaSlope a' a b b' ^ 2 * ∫ x in frameSet a' b', f x ^ 2 ∂μ := by
  rw [← integral_indicator (measurableSet_frameSet a' b'), ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun j _ => sq_nonneg _))
    ((hf.indicator (measurableSet_frameSet a' b')).const_mul _) (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ frameSet a' b'
  · dsimp only; rw [indicator_of_mem hx]
    have hj : ∀ j : Fin 3, gradVec (zetaCut a' a b b') x j ^ 2 ≤ zetaSlope a' a b b' ^ 2 :=
      fun j => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_gradVec_zetaCut_le ha hb x j) 2
    have hs : ∑ j : Fin 3, gradVec (zetaCut a' a b b') x j ^ 2 ≤ 3 * zetaSlope a' a b b' ^ 2 := by
      simp only [Fin.sum_univ_three]; linarith [hj 0, hj 1, hj 2]
    have := mul_le_mul_of_nonneg_left hs (sq_nonneg (f x))
    linarith
  · dsimp only; rw [indicator_of_notMem hx]
    simp [(zetaCut_off_frame ha hb hx).2]

/-! ## Step B: a finite ball cover of the frame -/

/-- Number of grid steps per axis. -/
def gridN (b' ρ : ℝ) : ℕ := ⌊4 * b' / ρ⌋₊

/-- Grid point `(-b' + i₀ h, -b' + i₁ h, -b' + i₂ h)`, `h = ρ/2`. -/
def gridPt (b' ρ : ℝ) (i : Fin 3 → ℕ) : R3 := WithLp.toLp 2 fun j => -b' + (i j : ℝ) * (ρ / 2)

open Classical in
/-- The grid points of the frame `frameSet (a' - ρ) (b' + ρ)` (`ρ`-balls around them cover
`frameSet a' b'`). -/
def frameGrid (a' b' ρ : ℝ) : Finset R3 :=
  ((Fintype.piFinset fun _ : Fin 3 => Finset.range (gridN b' ρ + 1)).image (gridPt b' ρ)).filter
    (· ∈ frameSet (a' - ρ) (b' + ρ))

theorem card_frameGrid_le (a' b' ρ : ℝ) : (frameGrid a' b' ρ).card ≤ (gridN b' ρ + 1) ^ 3 := by
  classical
  unfold frameGrid
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  simp

theorem frameGrid_subset (a' b' ρ : ℝ) {p : R3} (hp : p ∈ frameGrid a' b' ρ) :
    p ∈ frameSet (a' - ρ) (b' + ρ) := by
  classical
  unfold frameGrid at hp
  exact (Finset.mem_filter.1 hp).2

/-- **The grid covers the frame.** -/
theorem exists_frameGrid_near {a' b' ρ : ℝ} (hρ : 0 < ρ) {x : R3} (hx : x ∈ frameSet a' b') :
    ∃ p ∈ frameGrid a' b' ρ, x ∈ closedBall p ρ := by
  classical
  set h := ρ / 2 with hh
  have hh0 : 0 < h := by positivity
  have hb' : 0 ≤ b' := (supNorm3_nonneg x).trans hx.2
  let i : Fin 3 → ℕ := fun j => ⌊(x j + b') / h⌋₊
  have hxj : ∀ j, |x j| ≤ b' := fun j => (abs_le_supNorm3 x j).trans hx.2
  have hnn : ∀ j, 0 ≤ (x j + b') / h := fun j => div_nonneg (by linarith [neg_abs_le (x j), hxj j])
    hh0.le
  have hlo : ∀ j, (i j : ℝ) * h ≤ x j + b' := fun j => by
    have := Nat.floor_le (hnn j); rwa [le_div_iff₀ hh0] at this
  have hhi : ∀ j, x j + b' < ((i j : ℝ) + 1) * h := fun j => by
    have := Nat.lt_floor_add_one ((x j + b') / h); rwa [div_lt_iff₀ hh0] at this
  have hi : ∀ j, i j ≤ gridN b' ρ := fun j => by
    unfold gridN
    refine Nat.floor_le_floor ?_
    rw [div_le_div_iff₀ hh0 hρ, hh]
    nlinarith [le_abs_self (x j), hxj j]
  set p := gridPt b' ρ i
  have hpj : ∀ j, p j = -b' + (i j : ℝ) * h := fun j => rfl
  have hsup : supNorm3 (x - p) ≤ h := by
    have hc : ∀ j, |(x - p) j| ≤ h := fun j => by
      simp only [PiLp.sub_apply, hpj]
      rw [abs_le]; constructor <;> linarith [hlo j, hhi j]
    exact max_le (hc 0) (max_le (hc 1) (hc 2))
  have hd : ‖x - p‖ ≤ ρ := (norm_le_two_supNorm3 _).trans (by linarith)
  have hmem : p ∈ frameSet (a' - ρ) (b' + ρ) := by
    have h1 := supNorm3_le_add x p
    have h2 := supNorm3_le_add p x
    rw [norm_sub_rev] at h2
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨p, ?_, by rw [mem_closedBall, dist_eq_norm]; exact hd⟩
  unfold frameGrid
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨i, ?_, rfl⟩, hmem⟩
  simp only [Fintype.mem_piFinset, Finset.mem_range]
  exact fun j => Nat.lt_succ_of_le (hi j)

/-- **Integral over the frame ≤ sum over the grid balls.** -/
theorem setIntegral_frameSet_le_sum {a' b' ρ : ℝ} (hρ : 0 < ρ) {μ : Measure R3} {g : R3 → ℝ}
    (hg : ∀ x, 0 ≤ g x) (hgi : ∀ p ∈ frameGrid a' b' ρ, IntegrableOn g (closedBall p ρ) μ) :
    ∫ x in frameSet a' b', g x ∂μ ≤ ∑ p ∈ frameGrid a' b' ρ, ∫ x in closedBall p ρ, g x ∂μ := by
  rw [← integral_indicator (measurableSet_frameSet a' b')]
  have hsum : ∀ p ∈ frameGrid a' b' ρ, ∫ x in closedBall p ρ, g x ∂μ =
      ∫ x, (closedBall p ρ).indicator g x ∂μ := fun p _ =>
    (integral_indicator measurableSet_closedBall).symm
  rw [Finset.sum_congr rfl hsum, ← integral_finsetSum _ fun p hp =>
    (integrable_indicator_iff measurableSet_closedBall).2 (hgi p hp)]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg (fun y _ => hg y) x)
    (integrable_finsetSum _ fun p hp =>
      (integrable_indicator_iff measurableSet_closedBall).2 (hgi p hp))
    (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ frameSet a' b'
  · rw [indicator_of_mem hx]
    obtain ⟨q, hq, hxq⟩ := exists_frameGrid_near hρ hx
    calc g x = (closedBall q ρ).indicator g x := (indicator_of_mem hxq g).symm
      _ ≤ ∑ p ∈ frameGrid a' b' ρ, (closedBall p ρ).indicator g x :=
        Finset.single_le_sum (f := fun p => (closedBall p ρ).indicator g x)
          (fun p _ => indicator_nonneg (fun y _ => hg y) x) hq
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun p _ => indicator_nonneg (fun y _ => hg y) x

/-- **Frame integral from ball bounds.** If `∫_{B̄(p, ρ)} g ≤ M` at every point `p` of the frame
`frameSet (a' - ρ) (b' + ρ)`, then `∫_{frameSet a' b'} g ≤ (⌊4b'/ρ⌋₊ + 1)³ M`. -/
theorem setIntegral_frameSet_le_card_mul {a' b' ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    {μ : Measure R3} {g : R3 → ℝ} (hg : ∀ x, 0 ≤ g x)
    (hgi : ∀ p ∈ frameSet (a' - ρ) (b' + ρ), IntegrableOn g (closedBall p ρ) μ)
    (hball : ∀ p ∈ frameSet (a' - ρ) (b' + ρ), ∫ x in closedBall p ρ, g x ∂μ ≤ M) :
    ∫ x in frameSet a' b', g x ∂μ ≤ ((gridN b' ρ + 1) ^ 3 : ℕ) * M := by
  refine (setIntegral_frameSet_le_sum hρ hg fun p hp =>
    hgi p (frameGrid_subset a' b' ρ hp)).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ M fun p hp => hball p (frameGrid_subset a' b' ρ hp)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_frameGrid_le a' b' ρ) hM

/-! ## Step E: the chain around the frame, summed over the grid -/

theorem integrableOn_sq_closedBall_of_rep {w U : R3 → ℝ} (hU : Continuous U) {x : R3} {ρ R : ℝ}
    (hρR : ρ < R) (hwU : ∀ᵐ y ∂(volume.restrict (ball x R)), w y = U y) :
    IntegrableOn (fun y => w y ^ 2) (closedBall x ρ) volume := by
  refine (integrableOn_sq_closedBall hU x ρ).congr_fun_ae ?_
  have h := (ae_restrict_iff' (μ := volume) measurableSet_ball).1 hwU
  rw [EventuallyEq, ae_restrict_iff' measurableSet_closedBall]
  filter_upwards [h] with y hy hyr
  rw [hy (closedBall_subset_ball hρR hyr)]

open Laplacian in
/-- **`L²` smallness on the whole frame from smallness at the front ball.** With the hypotheses
of `frame_chain` on the enlarged frame `frameSet (a' - ρ) (b' + ρ)` (front point at
`m = b' + ρ`), `∫_{frameSet a' b'} w² ≤ (⌊4b'/ρ⌋₊ + 1)³ δ₀^{θ^{4N}} M^{1 - θ^{4N}}`. -/
theorem setIntegral_frameSet_sq_le_of_front {w : R3 → ℝ} {a' b' ρ M δ₀ : ℝ} {N : ℕ}
    (hN : 0 < N) (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀) (hr : 0 < a' - ρ)
    (hlen : 4 * (b' + ρ) ≤ N * ρ)
    (hrep : ∀ x ∈ frameSet (a' - ρ) (b' + ρ), ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧ ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), w y = U y)
    (hbig : ∀ x ∈ frameSet (a' - ρ) (b' + ρ), ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ M)
    (h0 : ∫ y in closedBall (frontPoint (b' + ρ)) ρ, w y ^ 2 ≤ δ₀) :
    ∫ x in frameSet a' b', w x ^ 2 ≤
      ((gridN b' ρ + 1) ^ 3 : ℕ) *
        (δ₀ ^ (chainExponent ^ (4 * N)) * M ^ (1 - chainExponent ^ (4 * N))) := by
  refine setIntegral_frameSet_le_card_mul hρ (by positivity) (fun x => sq_nonneg _) ?_ ?_
  · intro p hp
    obtain ⟨U, hU, -, hae⟩ := hrep p hp
    exact integrableOn_sq_closedBall_of_rep hU.continuous (by linarith) hae
  · intro p hp
    exact frame_chain hN hρ hM hδ₀ hr hlen hrep hbig h0 hp

/-- The frame lies in the box when `b' < L/2`, so `μBox3`-integrals over it are volume integrals. -/
theorem frameSet_subset_box {a' b' L : ℝ} (hb' : b' < L / 2) :
    frameSet a' b' ⊆ boxSetND b3 L := by
  intro x hx j
  have h := (abs_le_supNorm3 x j).trans hx.2
  have hj : inner ℝ (b3 j) x = x j := by
    simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [hj]
  constructor <;> [linarith [neg_abs_le (x j)]; linarith [le_abs_self (x j)]]

theorem setIntegral_frameSet_muBox3 {a' b' L : ℝ} (hb' : b' < L / 2) (g : R3 → ℝ) :
    ∫ x in frameSet a' b', g x ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) =
      ∫ x in frameSet a' b', g x := by
  rw [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3,
    Measure.restrict_restrict (measurableSet_frameSet a' b'),
    inter_eq_left.2 (frameSet_subset_box hb')]

/-! ## Step F: real to complex traces -/

section Complexify

open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

theorem norm_complex_combo_sub_le (p q r s p' q' r' s' : ℝ) :
    ‖(((p - q : ℝ) : ℂ) + Complex.I * ((r + s : ℝ) : ℂ)) -
        (((p' - q' : ℝ) : ℂ) + Complex.I * ((r' + s' : ℝ) : ℂ))‖ ≤
      |p - p'| + |q - q'| + |r - r'| + |s - s'| := by
  have he : (((p - q : ℝ) : ℂ) + Complex.I * ((r + s : ℝ) : ℂ)) -
      (((p' - q' : ℝ) : ℂ) + Complex.I * ((r' + s' : ℝ) : ℂ)) =
      (((p - p') - (q - q') : ℝ) : ℂ) + Complex.I * (((r - r') + (s - s') : ℝ) : ℂ) := by
    push_cast; ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h1 := abs_sub (p - p') (q - q')
  have h2 := abs_add_le (r - r') (s - s')
  linarith

/-- **Complexification of a real loss bound.** If for every real `g ∈ H¹(Q_L)` and real `C²`
test `h` the real pairing difference is at most `λ ‖g‖_{H¹} ‖h‖_{H¹}`, then for complex `C²`
traces the complex pairing difference is at most `4 λ ‖g₁‖_{H¹} ‖g₂‖_{H¹}`. -/
theorem norm_weakIsoDtNPairingC_sub_le_of_real {L c_min C_max lam : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlam : 0 ≤ lam)
    (hreal : ∀ (g : H1Box3 L) (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      |weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁) g
          (embH1 L hL h (hh.of_le (by norm_num))) -
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂) g
          (embH1 L hL h (hh.of_le (by norm_num)))| ≤
        lam * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          Real.sqrt (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
            h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num)))))
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    ‖weakIsoDtNPairingC hL hc_min hγ₁ hbnd₁ (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
          (embH1C L hL g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC hL hc_min hγ₂ hbnd₂ (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
          (embH1C L hL g₂ (hg₂.of_le (by norm_num)))‖ ≤
      4 * lam * Real.sqrt (h1NormSqC L (embH1C L hL g₁ (hg₁.of_le (by norm_num)))) *
        Real.sqrt (h1NormSqC L (embH1C L hL g₂ (hg₂.of_le (by norm_num)))) := by
  set G₁ := embH1C L hL g₁ (hg₁.of_le (by norm_num))
  set G₂ := embH1C L hL g₂ (hg₂.of_le (by norm_num))
  have hr : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hi : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  have hG₂1 : G₂.1 = embH1 L hL (fun x => (g₂ x).re) (hr.of_le (by norm_num)) := rfl
  have hG₂2 : G₂.2 = embH1 L hL (fun x => (g₂ x).im) (hi.of_le (by norm_num)) := rfl
  set P₁ := weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
  set P₂ := weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
  have hC : ∀ (γ : R3 → ℝ) (hγ : Continuous γ) (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max),
      weakIsoDtNPairingC hL hc_min hγ hb G₁ G₂ =
        (((weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb)
            G₁.1 G₂.1 - weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ)
              (isAnisoElliptic_isoMat3 hb) G₁.2 G₂.2 : ℝ) : ℂ) +
          Complex.I * ((weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ)
            (isAnisoElliptic_isoMat3 hb) G₁.1 G₂.2 + weakAnisoDtNPairing hL hc_min
              (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hb) G₁.2 G₂.1 : ℝ) : ℂ)) :=
    fun _ _ _ => rfl
  rw [hC γ₁ hγ₁ hbnd₁, hC γ₂ hγ₂ hbnd₂]
  refine (norm_complex_combo_sub_le _ _ _ _ _ _ _ _).trans ?_
  set N := fun u : H1Box3 L => Real.sqrt (h1ValNormSq L u + h1GradNormSq L u)
  have hN₁1 : N G₁.1 ≤ Real.sqrt (h1NormSqC L G₁) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₁.2‖,
      sq_nonneg ‖h1GradLp L G₁.2‖])
  have hN₁2 : N G₁.2 ≤ Real.sqrt (h1NormSqC L G₁) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₁.1‖,
      sq_nonneg ‖h1GradLp L G₁.1‖])
  have hN₂1 : N G₂.1 ≤ Real.sqrt (h1NormSqC L G₂) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₂.2‖,
      sq_nonneg ‖h1GradLp L G₂.2‖])
  have hN₂2 : N G₂.2 ≤ Real.sqrt (h1NormSqC L G₂) := Real.sqrt_le_sqrt (by
    unfold h1NormSqC; unfold h1ValNormSq h1GradNormSq; nlinarith [sq_nonneg ‖h1ValLp L G₂.1‖,
      sq_nonneg ‖h1GradLp L G₂.1‖])
  have e : ∀ (u : H1Box3 L) (v : H1Box3 L), N u ≤ Real.sqrt (h1NormSqC L G₁) →
      N v ≤ Real.sqrt (h1NormSqC L G₂) →
      lam * N u * N v ≤ lam * Real.sqrt (h1NormSqC L G₁) * Real.sqrt (h1NormSqC L G₂) :=
    fun u v hu hv => by
      have h0u : 0 ≤ N u := Real.sqrt_nonneg _
      have h0v : 0 ≤ N v := Real.sqrt_nonneg _
      calc lam * N u * N v ≤ lam * Real.sqrt (h1NormSqC L G₁) * N v := by gcongr
        _ ≤ _ := by gcongr
  have t1 := (hreal G₁.1 _ hr).trans (e _ _ hN₁1 (hG₂1 ▸ hN₂1))
  have t2 := (hreal G₁.2 _ hi).trans (e _ _ hN₁2 (hG₂2 ▸ hN₂2))
  have t3 := (hreal G₁.1 _ hi).trans (e _ _ hN₁1 (hG₂2 ▸ hN₂2))
  have t4 := (hreal G₁.2 _ hr).trans (e _ _ hN₁2 (hG₂1 ▸ hN₂1))
  rw [hG₂1, hG₂2]
  linarith

end Complexify

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
