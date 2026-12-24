/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import MathlibExt.Analysis.PDE.LaplaceMeanValue

/-!
# Weyl's lemma on a ball

`exists_smooth_harmonic_rep_ball_of_weak`: if `u` is integrable on `ball x₀ r` in `ℝᵈ` and
weakly harmonic there (`∫_{ball x₀ r} u · Δφ = 0` for every smooth `φ` with
`tsupport φ ⊆ ball x₀ r`), then there is a smooth `U : ℝᵈ → ℝ`, harmonic on `ball x₀ (r/2)`,
with `U = u` a.e. on `ball x₀ (r/2)`.

Route (no Fourier analysis, no distributions):

1. `radK s y = smoothTransition (1 - ‖y‖²/s²)` is a smooth *radial* bump supported in
   `closedBall 0 s`. For `h` harmonic near `closedBall x s`,
   `∫ radK s y · (h (x - y) - h x) dy = 0` (`integral_radK_mul_sub_eq_zero`): write
   `radK s y = ∫_{‖y‖}^{s} (-g')` with `g t = smoothTransition (1 - t²/s²)`, swap the two
   integrals (Fubini on `ℝᵈ × ℝ`) and use the ball mean-value property
   (`LaplaceMeanValue.harmonicOnNhd_iff_forall_average_closedBall`) on every ball `closedBall x t`.
2. For any smooth compactly supported kernel `k` supported in `closedBall 0 ρ`, the convolution
   `k ⋆ f` (with `f` the zero extension of `u`) is smooth and harmonic at every `x` with
   `closedBall x ρ ⊆ ball x₀ r` (`laplacian_conv_eq_zero_of_weak`); the Laplacian falls on `k`
   and the weak equation is applied to the test `y ↦ k (x - y)`.
3. `U := K ⋆ f`, `K` the normalised radial bump of radius `r/4`. With Mathlib's bump functions
   `φₙ` (radius `→ 0`), `Pₙ := φₙ ⋆ f` is harmonic, so by step 1 `Pₙ x = (K ⋆ Pₙ) x`, and
   `K ⋆ (φₙ ⋆ f) = φₙ ⋆ (K ⋆ f) = φₙ ⋆ U` (associativity and commutativity of convolution).
   Hence `Pₙ = φₙ ⋆ U` on `ball x₀ (r/2)`. The left side tends to `f` a.e. (Lebesgue
   differentiation, `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`) and the
   right side to `U` (continuity), so `U = u` a.e. there.

The Laplacian-of-convolution step adapts `laplacian_conv_apply` of
`MathlibExt.Analysis.Scattering.BoxMollifierCaccioppoli3D` (atlas-lean draft #1001) to real
functions; it is restated here so that this file depends on Mathlib and `LaplaceMeanValue` only.
-/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Metric Set Filter Topology InnerProductSpace Laplacian
open scoped ContDiff Convolution
open ContinuousLinearMap (lsmul)

namespace MathlibExt.Analysis.PDE.WeylLemmaBall

open MathlibExt.Analysis.PDE.LaplaceMeanValueWanted

variable {d : ℕ}

/-! ### 1. The radial bump and its mean-value identity -/

/-- Radial profile `g_s t = smoothTransition (1 - t²/s²)`. -/
noncomputable def radProf (s t : ℝ) : ℝ := Real.smoothTransition (1 - t ^ 2 / s ^ 2)

/-- Smooth radial bump `radK s y = smoothTransition (1 - ‖y‖²/s²)`, supported in
`closedBall 0 s`. -/
noncomputable def radK (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.smoothTransition (1 - ‖y‖ ^ 2 / s ^ 2)

lemma radK_eq_radProf (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : radK s y = radProf s ‖y‖ := rfl

lemma contDiff_radProf (s : ℝ) {n : ℕ∞} : ContDiff ℝ n (radProf s) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_id.pow 2).div_const _))

lemma contDiff_radK (s : ℝ) {n : ℕ∞} : ContDiff ℝ n (radK (d := d) s) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

lemma radProf_eq_zero {s t : ℝ} (hs : 0 < s) (ht : s ≤ |t|) : radProf s t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : s ^ 2 ≤ t ^ 2 := by
    rw [← sq_abs t]; exact pow_le_pow_left₀ hs.le ht 2
  have : 1 ≤ t ^ 2 / s ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith

lemma radK_eq_zero {s : ℝ} (hs : 0 < s) {y : EuclideanSpace ℝ (Fin d)} (hy : s ≤ ‖y‖) :
    radK s y = 0 := by
  rw [radK_eq_radProf]; exact radProf_eq_zero hs (by rwa [abs_norm])

lemma radK_nonneg (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) : 0 ≤ radK s y :=
  Real.smoothTransition.nonneg _

lemma radK_zero (s : ℝ) : radK s (0 : EuclideanSpace ℝ (Fin d)) = 1 := by
  simp [radK]

lemma hasCompactSupport_radK {s : ℝ} (hs : 0 < s) :
    HasCompactSupport (radK (d := d) s) :=
  HasCompactSupport.intro (isCompact_closedBall 0 s) fun y hy => by
    rw [mem_closedBall, dist_zero_right, not_le] at hy
    exact radK_eq_zero hs hy.le

lemma tsupport_radK_sub_subset {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin d)) :
    tsupport (fun y => radK (d := d) s (x - y)) ⊆ closedBall x s := by
  refine closure_minimal (fun y hy => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  by_contra hlt
  exact hy (radK_eq_zero hs (le_of_not_ge hlt))

lemma integral_radK_pos {s : ℝ} (hs : 0 < s) :
    0 < ∫ y : EuclideanSpace ℝ (Fin d), radK s y :=
  (contDiff_radK (n := 0) s).continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    (hasCompactSupport_radK hs) (radK_nonneg s) (x := 0) (by rw [radK_zero]; exact one_ne_zero)

/-- The ball mean value property, written for the reflected function on `closedBall 0 t`. -/
lemma setIntegral_closedBall_sub_eq_zero {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hh : ContDiffOn ℝ 2 h V)
    (hharm : HarmonicOnNhd h V) {x : EuclideanSpace ℝ (Fin d)} {t : ℝ} (ht : 0 < t)
    (hball : closedBall x t ⊆ V) :
    ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) t, (h (x - y) - h x) = 0 := by
  have hmv := (harmonicOnNhd_iff_forall_average_closedBall hV hh).mp hharm x t ht hball
  have hcont : ContinuousOn h (closedBall x t) := (hh.continuousOn).mono hball
  have hint : IntegrableOn h (closedBall x t) :=
    hcont.integrableOn_compact (isCompact_closedBall x t)
  have hvol : volume.real (closedBall x t) ≠ 0 :=
    (ENNReal.toReal_pos (measure_closedBall_pos volume x ht).ne'
      measure_closedBall_lt_top.ne).ne'
  -- `∫_{closedBall x t} (h - h x) = 0`
  have h1 : ∫ y in closedBall x t, (h y - h x) = 0 := by
    rw [integral_sub hint (integrableOn_const (measure_closedBall_lt_top.ne)),
      setIntegral_const, smul_eq_mul]
    rw [setAverage_eq, smul_eq_mul] at hmv
    have : ∫ y in closedBall x t, h y = volume.real (closedBall x t) * h x := by
      field_simp at hmv; linarith
    rw [this]; ring
  -- translate `y ↦ x - y`
  have h2 : ∫ y in closedBall (0 : EuclideanSpace ℝ (Fin d)) t, (h (x - y) - h x) =
      ∫ y in closedBall x t, (h y - h x) := by
    rw [← integral_indicator isClosed_closedBall.measurableSet,
      ← integral_indicator isClosed_closedBall.measurableSet]
    have hfun : (closedBall (0 : EuclideanSpace ℝ (Fin d)) t).indicator
        (fun y => h (x - y) - h x) =
        fun y => (closedBall x t).indicator (fun z => h z - h x) (x - y) := by
      funext y
      have hmem : x - y ∈ closedBall x t ↔ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) t := by
        simp [mem_closedBall, dist_eq_norm]
      by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) t
      · rw [indicator_of_mem hy, indicator_of_mem (hmem.mpr hy)]
      · rw [indicator_of_notMem hy, indicator_of_notMem (fun h' => hy (hmem.mp h'))]
    rw [hfun, integral_sub_left_eq_self
      (fun z => (closedBall x t).indicator (fun z => h z - h x) z) volume x]
  rw [h2, h1]

/-- The radial profile reproduces `radK` from its derivative: for every `y`,
`∫_{t ∈ (‖y‖, s]} -g'(t) dt = radK s y`. -/
lemma integral_Ioc_neg_deriv_radProf {s : ℝ} (hs : 0 < s) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Ioc ‖y‖ s, -deriv (radProf s) t = radK s y := by
  by_cases hys : ‖y‖ ≤ s
  · rw [integral_neg, ← intervalIntegral.integral_of_le hys,
      intervalIntegral.integral_deriv_eq_sub
        (fun t _ => ((contDiff_radProf (n := 1) s).differentiable one_ne_zero) t)
        (((contDiff_radProf (n := 1) s).continuous_deriv le_rfl).intervalIntegrable _ _),
      radProf_eq_zero hs (le_of_eq (abs_of_pos hs).symm), radK_eq_radProf]
    ring
  · push Not at hys
    rw [Ioc_eq_empty (not_lt.mpr hys.le), Measure.restrict_empty, integral_zero_measure,
      radK_eq_zero hs hys.le]

/-- **Radial mean value identity.** If `h` is `C²` and harmonic on an open `V ⊇ closedBall x s`,
then `∫ radK s y · (h (x - y) - h x) dy = 0`. -/
theorem integral_radK_mul_sub_eq_zero {h : EuclideanSpace ℝ (Fin d) → ℝ}
    {V : Set (EuclideanSpace ℝ (Fin d))} (hV : IsOpen V) (hh : ContDiffOn ℝ 2 h V)
    (hharm : HarmonicOnNhd h V) {x : EuclideanSpace ℝ (Fin d)} {s : ℝ} (hs : 0 < s)
    (hball : closedBall x s ⊆ V) :
    ∫ y, radK s y * (h (x - y) - h x) = 0 := by
  set S : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ s ∧ ‖p.1‖ ≤ p.2} with hS
  set G : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p => -deriv (radProf s) p.2 * (h (x - p.1) - h x) with hG
  set F : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y t => S.indicator G (y, t) with hF
  have hSm : MeasurableSet S := by
    refine (measurableSet_lt measurable_const measurable_snd).inter
      ((measurableSet_le measurable_snd measurable_const).inter
        (measurableSet_le (measurable_norm.comp measurable_fst) measurable_snd))
  -- integrability on `E × ℝ`
  have hK : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin d)) s ×ˢ Icc (0 : ℝ) s) :=
    (isCompact_closedBall 0 s).prod isCompact_Icc
  have hSK : S ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) s ×ˢ Icc (0 : ℝ) s := by
    rintro ⟨y, t⟩ ⟨ht0, hts, hyt⟩
    exact ⟨by rw [mem_closedBall, dist_zero_right]; linarith, ht0.le, hts⟩
  have hGc : ContinuousOn G (closedBall (0 : EuclideanSpace ℝ (Fin d)) s ×ˢ Icc (0 : ℝ) s) := by
    have hd : Continuous (deriv (radProf s)) :=
      (contDiff_radProf (n := 1) s).continuous_deriv le_rfl
    have hhc : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ => h (x - p.1))
        (closedBall (0 : EuclideanSpace ℝ (Fin d)) s ×ˢ Icc (0 : ℝ) s) := by
      refine (hh.continuousOn.mono hball).comp (continuous_const.sub continuous_fst).continuousOn ?_
      rintro ⟨y, t⟩ ⟨hy, -⟩
      simpa [mem_closedBall, dist_eq_norm] using hy
    exact ((hd.comp continuous_snd).neg.continuousOn).mul (hhc.sub continuousOn_const)
  have hInt : Integrable (Function.uncurry F) (volume.prod volume) := by
    have : Function.uncurry F = S.indicator G := by funext p; rfl
    rw [this]
    exact ((hGc.integrableOn_compact hK).mono_set hSK).integrable_indicator hSm
  -- inner integral in `t`
  have hinner_t : ∀ y : EuclideanSpace ℝ (Fin d), ∫ t, F y t = radK s y * (h (x - y) - h x) := by
    intro y
    have hset : {t : ℝ | (y, t) ∈ S} =ᵐ[volume] Ioc ‖y‖ s := by
      have h1 : Ioc ‖y‖ s ⊆ {t : ℝ | (y, t) ∈ S} := fun t ht =>
        ⟨lt_of_le_of_lt (norm_nonneg y) ht.1, ht.2, ht.1.le⟩
      have h2 : {t : ℝ | (y, t) ∈ S} ⊆ Icc ‖y‖ s := fun t ht => ⟨ht.2.2, ht.2.1⟩
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun t ht => ?_) (Real.volume_singleton (a := ‖y‖)),
        by rw [sdiff_eq_empty.mpr h1, measure_empty]⟩
      obtain ⟨ht1, ht2⟩ := ht
      have := h2 ht1
      rw [mem_singleton_iff]
      by_contra hne
      exact ht2 ⟨lt_of_le_of_ne this.1 (Ne.symm hne), this.2⟩
    have hF' : (fun t => F y t) = {t : ℝ | (y, t) ∈ S}.indicator
        (fun t => -deriv (radProf s) t * (h (x - y) - h x)) := by
      funext t
      by_cases ht : (y, t) ∈ S
      · simp only [hF, indicator_of_mem ht, indicator_of_mem (show t ∈ {t | (y, t) ∈ S} from ht),
          hG]
      · simp only [hF, indicator_of_notMem ht,
          indicator_of_notMem (show t ∉ {t | (y, t) ∈ S} from ht)]
    have hmeas : MeasurableSet {t : ℝ | (y, t) ∈ S} :=
      hSm.preimage (measurable_const.prodMk measurable_id)
    rw [hF', integral_indicator hmeas, setIntegral_congr_set hset, integral_mul_const,
      integral_Ioc_neg_deriv_radProf hs]
  -- inner integral in `y`
  have hinner_y : ∀ t : ℝ, ∫ y, F y t = 0 := by
    intro t
    by_cases ht : 0 < t ∧ t ≤ s
    · have hF' : (fun y => F y t) = (closedBall (0 : EuclideanSpace ℝ (Fin d)) t).indicator
          (fun y => -deriv (radProf s) t * (h (x - y) - h x)) := by
        funext y
        have hmem : (y, t) ∈ S ↔ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) t := by
          simp [hS, mem_closedBall, dist_zero_right, ht.1, ht.2]
        by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) t
        · simp only [hF, indicator_of_mem (hmem.mpr hy), indicator_of_mem hy, hG]
        · simp only [hF, indicator_of_notMem (fun h' => hy (hmem.mp h')),
            indicator_of_notMem hy]
      rw [hF', integral_indicator isClosed_closedBall.measurableSet, integral_const_mul,
        setIntegral_closedBall_sub_eq_zero hV hh hharm ht.1
          ((closedBall_subset_closedBall ht.2).trans hball), mul_zero]
    · have : (fun y => F y t) = fun _ => 0 := by
        funext y
        exact indicator_of_notMem (fun (hp : (y, t) ∈ S) => ht ⟨hp.1, hp.2.1⟩) _
      rw [this, integral_zero]
  calc ∫ y, radK s y * (h (x - y) - h x) = ∫ y, ∫ t, F y t := by
        simp_rw [hinner_t]
    _ = ∫ t, ∫ y, F y t := integral_integral_swap hInt
    _ = 0 := by simp_rw [hinner_y, integral_zero]

/-! ### 2. Laplacian of a convolution; weakly harmonic ⇒ convolutions are harmonic -/

/-- Second derivatives of a `C²` function, as an iterated directional derivative. -/
lemma fderiv_fderiv_apply' {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ 2 w)
    (x a b : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ w) x a b = fderiv ℝ (fun y => fderiv ℝ w y b) x a := by
  have hc : DifferentiableAt ℝ (fderiv ℝ w) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
  rw [fderiv_clm_apply hc (differentiableAt_const b)]
  simp

/-- The `i`-th pure second derivative in the standard basis. -/
noncomputable def secondDeriv (i : Fin d) (k : EuclideanSpace ℝ (Fin d) → ℝ)
    (t : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fderiv ℝ (fun s => fderiv ℝ k s (EuclideanSpace.basisFun (Fin d) ℝ i)) t
    (EuclideanSpace.basisFun (Fin d) ℝ i)

lemma laplacian_eq_sum_secondDeriv {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ 2 k)
    (t : EuclideanSpace ℝ (Fin d)) : Δ k t = ∑ i, secondDeriv i k t := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis k (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  exact fderiv_fderiv_apply' hk t _ _

lemma hasCompactSupport_fderiv_apply' {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : HasCompactSupport k)
    (e : EuclideanSpace ℝ (Fin d)) : HasCompactSupport fun t => fderiv ℝ k t e :=
  (hk.fderiv ℝ).mono fun t ht h0 => ht (by simp [h0])

lemma contDiff_fderiv_apply' {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ (⊤ : ℕ∞) k)
    (e : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ (⊤ : ℕ∞) fun t => fderiv ℝ k t e :=
  (hk.fderiv_right (m := (⊤ : ℕ∞)) le_rfl).clm_apply contDiff_const

lemma contDiff_two_of_top' {k : EuclideanSpace ℝ (Fin d) → ℝ} (h : ContDiff ℝ (⊤ : ℕ∞) k) :
    ContDiff ℝ 2 k :=
  h.of_le (WithTop.coe_le_coe.mpr le_top)

open ContinuousLinearMap in
/-- `∂_e (k ⋆ f)(x) = ((∂_e k) ⋆ f)(x)` for a `C¹` compactly supported kernel, `f ∈ L¹_loc`. -/
lemma fderiv_conv_apply' {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : HasCompactSupport k)
    (hk1 : ContDiff ℝ 1 k) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    (x e : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] f) x e =
      ((fun t => fderiv ℝ k t e) ⋆[lsmul ℝ ℝ, volume] f) x := by
  have h := hk.hasFDerivAt_convolution_left (lsmul ℝ ℝ) hk1 hf x
  rw [h.fderiv]
  have hex := (hk.fderiv ℝ).convolutionExists_left ((lsmul ℝ ℝ).precompL _)
    (hk1.continuous_fderiv one_ne_zero) hf x
  rw [convolution_def, ContinuousLinearMap.integral_apply hex, convolution_def]
  rfl

open ContinuousLinearMap in
/-- **Laplacian of a convolution:** `Δ(k ⋆ f)(x) = ∫ Δk(x - y) f(y) dy`, `k ∈ C^∞_c`,
`f ∈ L¹_loc` (real version of `BoxMollifierCaccioppoli3D.laplacian_conv_apply`). -/
theorem laplacian_conv_apply' {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : HasCompactSupport k)
    (hk1 : ContDiff ℝ (⊤ : ℕ∞) k) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : LocallyIntegrable f volume) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (k ⋆[lsmul ℝ ℝ, volume] f) x = ∫ y, Δ k (x - y) * f y := by
  set b := EuclideanSpace.basisFun (Fin d) ℝ
  have hkf : ContDiff ℝ 2 (k ⋆[lsmul ℝ ℝ, volume] f) :=
    hk.contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_two_of_top' hk1) hf
  have hk2 : ContDiff ℝ 2 k := contDiff_two_of_top' hk1
  rw [laplacian_eq_sum_secondDeriv hkf x]
  have hterm : ∀ i, secondDeriv i (k ⋆[lsmul ℝ ℝ, volume] f) x =
      ∫ y, secondDeriv i k (x - y) * f y := by
    intro i
    unfold secondDeriv
    have hfun : (fun s => fderiv ℝ (k ⋆[lsmul ℝ ℝ, volume] f) s (b i)) =
        (fun t => fderiv ℝ k t (b i)) ⋆[lsmul ℝ ℝ, volume] f :=
      funext fun s => fderiv_conv_apply' hk (hk1.of_le (by exact_mod_cast le_top)) hf s (b i)
    rw [hfun, fderiv_conv_apply' (hasCompactSupport_fderiv_apply' hk (b i))
        ((contDiff_fderiv_apply' hk1 (b i)).of_le (by exact_mod_cast le_top)) hf,
      convolution_eq_swap]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp [b]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  have hint : ∀ i, Integrable (fun y => secondDeriv i k (x - y) * f y) volume := by
    intro i
    have hc : Continuous (secondDeriv i k) :=
      ((contDiff_fderiv_apply' (contDiff_fderiv_apply' hk1 (b i)) (b i)).continuous)
    have hcs : HasCompactSupport (secondDeriv i k) :=
      hasCompactSupport_fderiv_apply' (hasCompactSupport_fderiv_apply' hk (b i)) (b i)
    have hc' : Continuous fun y => secondDeriv i k (x - y) :=
      hc.comp (continuous_const.sub continuous_id)
    have hcs' : HasCompactSupport fun y => secondDeriv i k (x - y) := by
      have := hcs.comp_homeomorph ((Homeomorph.neg _).trans (Homeomorph.addLeft x))
      convert this using 1
      funext y; simp [sub_eq_add_neg]
    exact hf.integrable_smul_left_of_hasCompactSupport hc' hcs'
  rw [← integral_finsetSum _ fun i _ => hint i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [laplacian_eq_sum_secondDeriv hk2, Finset.sum_mul]

/-- `Δ_y [k(x - y)] = (Δk)(x - y)` for `k ∈ C²`. -/
theorem laplacian_comp_sub_left' {k : EuclideanSpace ℝ (Fin d) → ℝ} (hk : ContDiff ℝ 2 k)
    (x y : EuclideanSpace ℝ (Fin d)) : Δ (fun s => k (x - s)) y = Δ k (x - y) := by
  have hk' : ContDiff ℝ 2 (fun s => k (x - s)) := hk.comp (contDiff_const.sub contDiff_id)
  rw [laplacian_eq_sum_secondDeriv hk', laplacian_eq_sum_secondDeriv hk]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold secondDeriv
  set e := EuclideanSpace.basisFun (Fin d) ℝ i
  have hd1 : ∀ s, fderiv ℝ (fun s => k (x - s)) s e = -fderiv ℝ k (x - s) e := by
    intro s
    have h := ((hk.differentiable two_ne_zero) (x - s)).hasFDerivAt.comp s
      ((hasFDerivAt_const x s).sub (hasFDerivAt_id s))
    rw [show (fun s => k (x - s)) = k ∘ HSub.hSub x from rfl, h.fderiv]
    simp
  have hg : ContDiff ℝ 1 fun s => fderiv ℝ k s e :=
    (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  simp_rw [hd1]
  have h2 := (((hg.differentiable one_ne_zero) (x - y)).hasFDerivAt.comp y
    ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).neg
  rw [show (fun s => -fderiv ℝ k (x - s) e) = -((fun s => fderiv ℝ k s e) ∘ HSub.hSub x)
    from rfl, h2.fderiv]
  simp

/-- Weak harmonicity of a globally defined `f` on an open set `W`: `∫ f · Δφ = 0` for every
smooth `φ` with `tsupport φ ⊆ W`. -/
def IsWeaklyHarmonicIn (W : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ W → ∫ y, f y * Δ φ y = 0

/-- **Weakly harmonic ⇒ convolutions are harmonic.** If `k ∈ C^∞` with
`tsupport k ⊆ closedBall 0 ρ` and `f ∈ L¹_loc` is weakly harmonic in `W`, then
`Δ (k ⋆ f) x = 0` whenever `closedBall x ρ ⊆ W`. -/
theorem laplacian_conv_eq_zero_of_weak {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk1 : ContDiff ℝ (⊤ : ℕ∞) k) {ρ : ℝ} (hks : tsupport k ⊆ closedBall 0 ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hweak : IsWeaklyHarmonicIn W f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : closedBall x ρ ⊆ W) :
    Δ (k ⋆[lsmul ℝ ℝ, volume] f) x = 0 := by
  have hk : HasCompactSupport k :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ)
      ((subset_tsupport _).trans hks)
  rw [laplacian_conv_apply' hk hk1 hf]
  have htest : tsupport (fun y => k (x - y)) ⊆ closedBall x ρ := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    have : x - y ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) ρ := hks (subset_tsupport _ hy)
    rw [mem_closedBall, dist_zero_right] at this
    rwa [mem_closedBall, dist_comm, dist_eq_norm]
  have h := hweak (fun y => k (x - y)) (hk1.comp (contDiff_const.sub contDiff_id))
    (htest.trans hx)
  simp_rw [laplacian_comp_sub_left' (contDiff_two_of_top' hk1) x] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [mul_comm]

/-- The convolution `k ⋆ f` is harmonic (in Mathlib's sense) on `ball x₀ (r - ρ)` when `f` is
weakly harmonic in `ball x₀ r`. -/
theorem harmonicOnNhd_conv_of_weak {k : EuclideanSpace ℝ (Fin d) → ℝ}
    (hk1 : ContDiff ℝ (⊤ : ℕ∞) k) {ρ : ℝ} (hks : tsupport k ⊆ closedBall 0 ρ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : LocallyIntegrable f volume)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hweak : IsWeaklyHarmonicIn (ball x₀ r) f) :
    HarmonicOnNhd (k ⋆[lsmul ℝ ℝ, volume] f) (ball x₀ (r - ρ)) := by
  have hk : HasCompactSupport k :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ρ)
      ((subset_tsupport _).trans hks)
  intro x hx
  refine ⟨(hk.contDiff_convolution_left (lsmul ℝ ℝ) (contDiff_two_of_top' hk1) hf).contDiffAt, ?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  refine laplacian_conv_eq_zero_of_weak hk1 hks hf hweak fun z hz => ?_
  rw [mem_ball] at hy ⊢
  rw [mem_closedBall] at hz
  linarith [dist_triangle z y x₀]

/-! ### 3. Commuting two smooth kernels past an integrable function -/

lemma lsmul_flip_real : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
  ext; simp

lemma conv_comm_kernels {a b : EuclideanSpace ℝ (Fin d) → ℝ} :
    a ⋆[lsmul ℝ ℝ, volume] b = b ⋆[lsmul ℝ ℝ, volume] a := by
  rw [← convolution_flip, lsmul_flip_real]

lemma conv_assoc_kernels {a b f : EuclideanSpace ℝ (Fin d) → ℝ} (ha : HasCompactSupport a)
    (hac : Continuous a) (hb : HasCompactSupport b) (hbc : Continuous b)
    (hf : Integrable f volume) (x : EuclideanSpace ℝ (Fin d)) :
    ((a ⋆[lsmul ℝ ℝ, volume] b) ⋆[lsmul ℝ ℝ, volume] f) x =
      (a ⋆[lsmul ℝ ℝ, volume] (b ⋆[lsmul ℝ ℝ, volume] f)) x := by
  refine convolution_assoc (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ) (lsmul ℝ ℝ)
    (fun x y z => by simp [mul_assoc]) hac.aestronglyMeasurable hbc.aestronglyMeasurable
    hf.aestronglyMeasurable ?_ ?_ ?_
  · exact Eventually.of_forall fun y =>
      ha.convolutionExists_left (lsmul ℝ ℝ) hac hbc.locallyIntegrable y
  · exact Eventually.of_forall fun y =>
      hb.norm.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hbc.norm
        hf.norm.locallyIntegrable y
  · have hcont : Continuous ((fun x => ‖b x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        fun x => ‖f x‖) :=
      hb.norm.continuous_convolution_left _ hbc.norm hf.norm.locallyIntegrable
    exact ha.norm.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hac.norm
      hcont.locallyIntegrable x

/-- `a ⋆ (b ⋆ f) = b ⋆ (a ⋆ f)` for continuous compactly supported kernels and `f ∈ L¹`. -/
theorem conv_swap_kernels {a b f : EuclideanSpace ℝ (Fin d) → ℝ} (ha : HasCompactSupport a)
    (hac : Continuous a) (hb : HasCompactSupport b) (hbc : Continuous b)
    (hf : Integrable f volume) (x : EuclideanSpace ℝ (Fin d)) :
    (a ⋆[lsmul ℝ ℝ, volume] (b ⋆[lsmul ℝ ℝ, volume] f)) x =
      (b ⋆[lsmul ℝ ℝ, volume] (a ⋆[lsmul ℝ ℝ, volume] f)) x := by
  rw [← conv_assoc_kernels ha hac hb hbc hf, ← conv_assoc_kernels hb hbc ha hac hf,
    conv_comm_kernels (a := a) (b := b)]

/-! ### 4. Weyl's lemma on a ball -/

/-- Mathlib bump functions of radius `s/(n+2)` (inner radius half of it). -/
noncomputable def smallBump (s : ℝ) (hs : 0 < s) (n : ℕ) :
    ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) where
  rIn := s / (2 * (n + 2))
  rOut := s / (n + 2)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have h2 : (0 : ℝ) < n + 2 := by positivity
    rw [div_lt_div_iff₀ (by positivity) h2]; nlinarith

/-- **Weyl's lemma on a ball.** If `u` is integrable on `ball x₀ r` and weakly harmonic there,
then `u` agrees a.e. on `ball x₀ (r/2)` with a smooth function, harmonic on `ball x₀ (r/2)`. -/
theorem exists_smooth_harmonic_rep_ball_of_weak {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r) (hu : IntegrableOn u (ball x₀ r))
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball x₀ r →
      ∫ y in ball x₀ r, u y * Δ φ y = 0) :
    ∃ U : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ U ∧ (∀ x ∈ ball x₀ (r / 2), Δ U x = 0) ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ (r / 2))), U x = u x := by
  set f := (ball x₀ r).indicator u with hfdef
  have hf : Integrable f volume := (integrable_indicator_iff measurableSet_ball).mpr hu
  have hfl : LocallyIntegrable f volume := hf.locallyIntegrable
  have hW : IsWeaklyHarmonicIn (ball x₀ r) f := by
    intro φ hφ hsupp
    have : (fun y => f y * Δ φ y) = (ball x₀ r).indicator (fun y => u y * Δ φ y) := by
      funext y; rw [hfdef, indicator_mul_left]
    rw [this, integral_indicator measurableSet_ball]
    exact hweak φ hφ hsupp
  set s := r / 4 with hsdef
  have hs : 0 < s := by positivity
  set c := ∫ y : EuclideanSpace ℝ (Fin d), radK s y with hcdef
  have hc : 0 < c := integral_radK_pos hs
  set K : EuclideanSpace ℝ (Fin d) → ℝ := fun y => radK s y / c with hKdef
  have hKs : ContDiff ℝ (⊤ : ℕ∞) K := (contDiff_radK s).div_const c
  have hKc : HasCompactSupport K :=
    HasCompactSupport.intro (isCompact_closedBall 0 s) fun y hy => by
      rw [mem_closedBall, dist_zero_right, not_le] at hy
      simp [hKdef, radK_eq_zero hs hy.le]
  have hKsupp : tsupport K ⊆ closedBall 0 s := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hy'
    rw [mem_closedBall, dist_zero_right, not_le] at hy'
    exact hy (by simp [hKdef, radK_eq_zero hs hy'.le])
  set U := K ⋆[lsmul ℝ ℝ, volume] f with hUdef
  have hUs : ContDiff ℝ ∞ U := hKc.contDiff_convolution_left (lsmul ℝ ℝ) hKs hfl
  have hUc : Continuous U := hUs.continuous
  refine ⟨U, hUs, fun x hx => ?_, ?_⟩
  · refine laplacian_conv_eq_zero_of_weak hKs hKsupp hfl hW fun z hz => ?_
    rw [mem_ball] at hx ⊢; rw [mem_closedBall] at hz
    linarith [dist_triangle z x x₀]
  -- the bumps
  set φ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := smallBump s hs with hφdef
  have hφout : ∀ n, (φ n).rOut = s / (n + 2) := fun n => rfl
  have hφin : ∀ n, (φ n).rIn = s / (2 * (n + 2)) := fun n => rfl
  have hφlim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := by
    simp_rw [hφout]
    have : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
    simpa using this.const_div_atTop s
  have hφratio : ∀ᶠ n in atTop, (φ n).rOut ≤ 2 * (φ n).rIn := Eventually.of_forall fun n => by
    rw [hφout, hφin]
    have h2 : (0 : ℝ) < n + 2 := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ h2 (by positivity)]; nlinarith
  have hφle : ∀ n, (φ n).rOut < s := fun n => by
    rw [hφout]
    have h2 : (1 : ℝ) < n + 2 := by have := n.cast_nonneg (α := ℝ); linarith
    exact div_lt_self hs h2
  set P : ℕ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun n => (φ n).normed volume ⋆[lsmul ℝ ℝ, volume] f with hPdef
  -- `P n = φ n ⋆ U` on `ball x₀ (r/2)`
  have hkey : ∀ n, ∀ x ∈ ball x₀ (r / 2),
      P n x = ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] U) x := by
    intro n x hx
    have hφs : ContDiff ℝ (⊤ : ℕ∞) ((φ n).normed volume) := (φ n).contDiff_normed
    have hφsupp : tsupport ((φ n).normed volume) ⊆ closedBall 0 (φ n).rOut :=
      ((φ n).tsupport_normed_eq).le
    have hPc : ContDiff ℝ 2 (P n) :=
      (φ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (contDiff_two_of_top' hφs) hfl
    have hharm := harmonicOnNhd_conv_of_weak hφs hφsupp hfl hW
    have hballV : closedBall x s ⊆ ball x₀ (r - (φ n).rOut) := by
      intro z hz
      rw [mem_ball] at hx ⊢; rw [mem_closedBall] at hz
      have := hφle n
      linarith [dist_triangle z x x₀]
    have hmv := integral_radK_mul_sub_eq_zero isOpen_ball hPc.contDiffOn hharm hs hballV
    have hint1 : Integrable (fun y => radK s y * P n (x - y)) volume :=
      ((contDiff_radK (n := 0) s).continuous.mul
        (hPc.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        ((hasCompactSupport_radK hs).mul_right)
    have hint2 : Integrable (fun y => radK s y * P n x) volume :=
      ((contDiff_radK (d := d) (n := 0) s).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radK (d := d) hs)).mul_const _
    have hmv' : ∫ y : EuclideanSpace ℝ (Fin d), radK s y * P n (x - y) = c * P n x := by
      have : ∫ y : EuclideanSpace ℝ (Fin d), radK s y * (P n (x - y) - P n x) =
          (∫ y : EuclideanSpace ℝ (Fin d), radK s y * P n (x - y)) -
            ∫ y : EuclideanSpace ℝ (Fin d), radK s y * P n x := by
        rw [← integral_sub hint1 hint2]; congr 1; funext y; ring
      rw [this, integral_mul_const] at hmv
      linarith
    have hKP : (K ⋆[lsmul ℝ ℝ, volume] P n) x = P n x := by
      rw [convolution_def]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hKdef]
      have : (fun t => radK s t / c * P n (x - t)) = fun t => c⁻¹ * (radK s t * P n (x - t)) := by
        funext t; field_simp
      rw [this, integral_const_mul, hmv']
      field_simp
    rw [← hKP, hPdef]
    exact conv_swap_kernels hKc hKs.continuous (φ n).hasCompactSupport_normed
      (φ n).continuous_normed hf x
  -- limits
  have hlimU : ∀ x, Tendsto (fun n => ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] U) x) atTop
      (𝓝 (U x)) := fun x => ContDiffBump.convolution_tendsto_right_of_continuous hφlim hUc x
  have hlimf := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφlim hφratio hfl
  rw [ae_restrict_iff' measurableSet_ball]
  filter_upwards [hlimf] with x hx hxb
  have hxr : x ∈ ball x₀ r := ball_subset_ball (by linarith) hxb
  have hEq : (fun n => P n x) = fun n => ((φ n).normed volume ⋆[lsmul ℝ ℝ, volume] U) x :=
    funext fun n => hkey n x hxb
  have h1 : Tendsto (fun n => P n x) atTop (𝓝 (f x)) := hx
  rw [hEq] at h1
  have := tendsto_nhds_unique (hlimU x) h1
  rw [this, hfdef, indicator_of_mem hxr]

end MathlibExt.Analysis.PDE.WeylLemmaBall
