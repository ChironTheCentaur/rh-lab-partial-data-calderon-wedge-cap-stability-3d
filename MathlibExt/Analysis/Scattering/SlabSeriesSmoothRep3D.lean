/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# A smooth harmonic representative of a weakly harmonic `H¹₀(Q_L)` function near a face
(AH89, rung 2, piece b2, link 2)

`slab_harmonic_front_series_rep` (AH65) writes any `w ∈ H¹₀(Q_L)` that is weakly harmonic on the
front slab `{R₀ < x 0}` as the explicit series
`W(x) = ∑ A n₁ n₂ sinh(μ (L/2 - x 0)) s_{n₂}(x 2) s_{n₁}(x 1)` a.e. near the face `x 0 = L/2`,
with `|A n₁ n₂| ≤ C_A exp(-(3/4) μ δ)`, `δ = L/2 - R₀`. This file proves that the series is a
smooth harmonic function there, with explicit bounds on every derivative, and gives a globally
smooth function `U` equal to it near the face. No Weyl lemma and no reflection lemma are used.

* `slabSeries L A`: the iterated series, exactly the expression in
  `slab_harmonic_front_series_rep` (so the a.e. identity transfers by `rfl`).
* `slabExt L δ A = ∑_{n₁,n₂} χ(x 0) · (mode)`, with `χ = slabCutoff L δ` a fixed smooth bump equal
  to `1` on `|x 0 - L/2| ≤ δ/2` and `0` on `|x 0 - L/2| ≥ 5δ/8`.
* `contDiff_slabExt`: `U` is `C^∞` on all of `ℝ³` (termwise bounds + `contDiff_tsum`).
* `slabExt_eq_slabSeries`: `U = W` on `|x 0 - L/2| ≤ δ/2`.
* `laplacian_slabExt_eq_zero`: `Δ U = 0` on `|x 0 - L/2| < δ/2` (each mode is harmonic because
  `μ² = (π(n₁+1)/L)² + (π(n₂+1)/L)²`).
* `norm_iteratedFDeriv_slabExt_le`: `‖D^k U x‖ ≤ C_A · slabSupConst L δ k` on that slab, with
  `slabSupConst L δ k = (2/L) ∑_{n₁,n₂} (1 + 3μ)^k exp(-μ δ / 4)` (summable: `summable_slabWeight`).
* `slabExt_face`: `U = 0` on the face `x 0 = L/2`.
* `fderiv_slabExt_face`: `∂₀ U = slabFaceNormal L A (x 1) (x 2)` on the face, where
  `slabFaceNormal L A y₁ y₂ = ∑ (-μ A) s_{n₂}(y₂) s_{n₁}(y₁)`.
* `contDiffOn_slabSeries`, `laplacian_slabSeries_eq_zero`: the same for `W` itself on the open slab.
* `slab_harmonic_front_series_rep_explicit` (L2.0): the AH65 representation with the explicit
  coefficient constant `C_A = slabCoeffConst L R₀ · ‖h1ValLp L w‖` (the private AH65 decay lemma
  and its Fubini helpers are copied verbatim, since private declarations do not cross modules).
* `exists_smooth_harmonic_slab_rep`: the package for a weakly harmonic `w`:
  `w.1 · 0 = U` a.e. on `S₁ = Q_L ∩ {(R₀ + L/2)/2 < x 0}`, with all of the above.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D

open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace ENNReal
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D

/-! ## Generic derivative bounds -/

/-- Leibniz with geometric bounds. -/
theorem norm_iteratedFDeriv_mul_le_geom {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : E) (k : ℕ)
    {F G α β : ℝ}
    (hF : ∀ i ≤ k, ‖iteratedFDeriv ℝ i f x‖ ≤ F * α ^ i)
    (hG : ∀ i ≤ k, ‖iteratedFDeriv ℝ i g x‖ ≤ G * β ^ i) :
    ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ F * G * (α + β) ^ k := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (n := k) (by exact_mod_cast le_top)).trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 := hF i hik
  have h2 := hG (k - i) (Nat.sub_le _ _)
  have hc : (0 : ℝ) ≤ (k.choose i : ℝ) := by positivity
  calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
      ≤ (k.choose i : ℝ) * (F * α ^ i) * (G * β ^ (k - i)) := by
        have hn1 := norm_nonneg (iteratedFDeriv ℝ i f x)
        have hn2 := norm_nonneg (iteratedFDeriv ℝ (k - i) g x)
        exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hc) h2 hn2
          (mul_nonneg hc (hn1.trans h1))
    _ = F * G * (α ^ i * β ^ (k - i) * (k.choose i : ℝ)) := by ring

/-- A coordinate composite has iterated derivatives bounded by the 1D ones. -/
theorem norm_iteratedFDeriv_comp_coord_le {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (j : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y : EuclideanSpace ℝ (Fin 3) => f (y j)) x‖ ≤
      |iteratedDeriv i f (x j)| := by
  set p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hp : ‖p‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    rw [one_mul]
    exact by simpa [p] using PiLp.norm_apply_le y j
  have : (fun y : EuclideanSpace ℝ (Fin 3) => f (y j)) = f ∘ p := rfl
  rw [this, p.iteratedFDeriv_comp_right hf x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ‖iteratedFDeriv ℝ i f (p x)‖ * ‖p‖ ^ i ≤ ‖iteratedFDeriv ℝ i f (p x)‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) hp
    _ = _ := by rw [mul_one]; rfl

/-- `|∂ⁱ sin(a t + b)| ≤ |a|^i`. -/
theorem abs_iteratedDeriv_sin_affine_le (a b : ℝ) (i : ℕ) (t : ℝ) :
    |iteratedDeriv i (fun s => Real.sin (a * (s + b))) t| ≤ |a| ^ i := by
  have h1 : iteratedDeriv i (fun s => Real.sin (a * (s + b))) t =
      iteratedDeriv i (fun s => Real.sin (a * s)) (t + b) := by
    rw [iteratedDeriv_comp_add_const (f := fun s => Real.sin (a * s))]
  rw [h1, iteratedDeriv_comp_const_mul Real.contDiff_sin]
  rw [abs_mul, abs_pow]
  have : |iteratedDeriv i Real.sin (a * (t + b))| ≤ 1 := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [Real.iteratedDeriv_even_sin]; simp [abs_mul, Real.abs_sin_le_one]
    · rw [Real.iteratedDeriv_odd_sin]; simp [abs_mul, Real.abs_cos_le_one]
  calc |a| ^ i * |iteratedDeriv i Real.sin (a * (t + b))| ≤ |a| ^ i * 1 := by gcongr
    _ = _ := mul_one _

/-- `|∂ⁱ sinh(μ (c - t))| ≤ |μ|^i exp (|μ| |t - c|)`. -/
theorem abs_iteratedDeriv_sinh_affine_le (μ c : ℝ) (i : ℕ) (t : ℝ) :
    |iteratedDeriv i (fun s => Real.sinh (μ * (c - s))) t| ≤
      |μ| ^ i * Real.exp (|μ| * |t - c|) := by
  have hfun : (fun s => Real.sinh (μ * (c - s))) = fun s => Real.sinh ((-μ) * (s + (-c))) := by
    funext s; ring_nf
  have h1 : iteratedDeriv i (fun s => Real.sinh ((-μ) * (s + (-c)))) t =
      iteratedDeriv i (fun s => Real.sinh ((-μ) * s)) (t + (-c)) := by
    rw [iteratedDeriv_comp_add_const (f := fun s => Real.sinh ((-μ) * s))]
  rw [hfun, h1, iteratedDeriv_comp_const_mul Real.contDiff_sinh, abs_mul, abs_pow, abs_neg]
  set y := -μ * (t + -c)
  have hy : |y| = |μ| * |t - c| := by
    simp only [y, abs_mul, abs_neg, ← sub_eq_add_neg]
  have hcosh : Real.cosh y ≤ Real.exp |y| := by
    rw [Real.cosh_eq]
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_le_exp.mpr (by linarith : -y ≤ y)]
    · rw [abs_of_nonpos h]; linarith [Real.exp_le_exp.mpr (by linarith : y ≤ -y)]
  have : |iteratedDeriv i Real.sinh y| ≤ Real.exp |y| := by
    obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' i
    · rw [Real.iteratedDeriv_even_sinh]
      have : |Real.sinh y| ≤ Real.exp |y| := by
        rw [Real.abs_sinh, Real.sinh_eq]; linarith [Real.exp_pos (-|y|), Real.exp_pos |y|]
      simpa [abs_mul] using this
    · rw [Real.iteratedDeriv_odd_sinh, abs_of_pos (Real.cosh_pos y)]
      exact hcosh
  rw [← hy]; gcongr


/-- The inner/outer radii `4/5`, `1` unit bump on `ℝ`. -/
noncomputable def slabUnitBump : ContDiffBump (0 : ℝ) := ⟨4 / 5, 1, by norm_num, by norm_num⟩

/-- Smooth cutoff in the normal variable: `1` on `|t - L/2| ≤ δ/2`, `0` on `|t - L/2| ≥ 5δ/8`. -/
noncomputable def slabCutoff (L δ t : ℝ) : ℝ := slabUnitBump (8 / (5 * δ) * (t - L / 2))

theorem contDiff_slabCutoff (L δ : ℝ) : ContDiff ℝ ∞ (slabCutoff L δ) :=
  slabUnitBump.contDiff.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem slabCutoff_eq_one {L δ t : ℝ} (hδ : 0 < δ) (ht : |t - L / 2| ≤ δ / 2) :
    slabCutoff L δ t = 1 := by
  unfold slabCutoff
  refine slabUnitBump.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 8 / (5 * δ))]
  change 8 / (5 * δ) * |t - L / 2| ≤ 4 / 5
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem slabCutoff_eq_zero {L δ t : ℝ} (hδ : 0 < δ) (ht : 5 * δ / 8 ≤ |t - L / 2|) :
    slabCutoff L δ t = 0 := by
  unfold slabCutoff
  by_contra h
  have hm : 8 / (5 * δ) * (t - L / 2) ∈ Function.support slabUnitBump := h
  rw [slabUnitBump.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : (0:ℝ) < 8 / (5 * δ))] at hm
  change 8 / (5 * δ) * |t - L / 2| < 1 at hm
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)] at hm
  linarith

theorem exists_bound_iteratedDeriv_slabCutoff (L : ℝ) {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ k, ∀ t, |iteratedDeriv i (slabCutoff L δ) t| ≤ M := by
  have hcs : HasCompactSupport (slabCutoff L δ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (L / 2) (5 * δ / 8)) fun t ht => ?_
    rw [Metric.mem_closedBall, Real.dist_eq, not_le] at ht
    exact slabCutoff_eq_zero hδ ht.le
  have hb : ∀ i : ℕ, ∃ C, ∀ t, ‖iteratedDeriv i (slabCutoff L δ) t‖ ≤ C := fun i => by
    have hc : Continuous (iteratedDeriv i (slabCutoff L δ)) :=
      (contDiff_slabCutoff L δ).continuous_iteratedDeriv i (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := ((contDiff_slabCutoff L δ).continuous_iteratedFDeriv
      (m := i) (by exact_mod_cast le_top)).bounded_above_of_compact_support (hcs.iteratedFDeriv i)
    exact ⟨C, fun t => by rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]; exact hC t⟩
  choose C hC using hb
  refine ⟨1 + ∑ i ∈ Finset.range (k + 1), |C i|, by
    linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.range (k+1)) => abs_nonneg (C i))],
    fun i hi t => ?_⟩
  have h1 : |C i| ≤ ∑ i ∈ Finset.range (k + 1), |C i| :=
    Finset.single_le_sum (f := fun i => |C i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have := hC i t
  rw [Real.norm_eq_abs] at this
  linarith [le_abs_self (C i)]

theorem abs_iteratedDeriv_sineMode1D_le {L : ℝ} (hL : 0 < L) (k i : ℕ) (t : ℝ) :
    |iteratedDeriv i (sineMode1D L k) t| ≤
      Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L) ^ i := by
  have hfun : sineMode1D L k = fun t => Real.sqrt (2 / L) *
      (fun s => Real.sin (Real.pi * ((k : ℝ) + 1) / L * (s + L / 2))) t := rfl
  rw [hfun, iteratedDeriv_const_mul_field, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have h := abs_iteratedDeriv_sin_affine_le (Real.pi * ((k : ℝ) + 1) / L) (L / 2) i t
  rw [abs_of_pos (by positivity : (0:ℝ) < Real.pi * ((k : ℝ) + 1) / L)] at h
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

/-- The cut-off normal profile `χ(t) sinh(μ (L/2 - t))`. -/
noncomputable def slabProfile (L δ μ : ℝ) (t : ℝ) : ℝ :=
  slabCutoff L δ t * Real.sinh (μ * (L / 2 - t))

theorem contDiff_slabProfile (L δ μ : ℝ) : ContDiff ℝ ∞ (slabProfile L δ μ) :=
  (contDiff_slabCutoff L δ).mul
    (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem abs_iteratedDeriv_slabProfile_le {L δ μ M : ℝ} (hδ : 0 < δ) (hμ : 0 ≤ μ) {k : ℕ}
    (hM : ∀ i ≤ k, ∀ t, |iteratedDeriv i (slabCutoff L δ) t| ≤ M) (t : ℝ) :
    |iteratedDeriv k (slabProfile L δ μ) t| ≤
      M * Real.exp (μ * (5 * δ / 8)) * (1 + μ) ^ k := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _) t)
  rcases le_or_gt |t - L / 2| (5 * δ / 8) with ht | ht
  · have hsc : ContDiff ℝ ∞ (fun s => Real.sinh (μ * (L / 2 - s))) :=
      Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))
    have h := norm_iteratedFDeriv_mul_le_geom (contDiff_slabCutoff L δ) hsc t k
      (F := M) (α := 1) (G := Real.exp (μ * (5 * δ / 8))) (β := μ)
      (fun i hi => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, one_pow, mul_one]
        exact hM i hi t)
      (fun i _ => by
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
        refine (abs_iteratedDeriv_sinh_affine_le μ (L / 2) i t).trans ?_
        rw [abs_of_nonneg hμ, mul_comm]
        gcongr)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs, add_comm 1 μ] at h
    rw [add_comm 1 μ]
    exact h
  · have hev : slabProfile L δ μ =ᶠ[nhds t] fun _ => 0 := by
      have hopen : IsOpen {s : ℝ | 5 * δ / 8 < |s - L / 2|} :=
        isOpen_lt continuous_const (continuous_abs.comp (continuous_id.sub continuous_const))
      filter_upwards [hopen.mem_nhds ht] with s hs
      simp [slabProfile, slabCutoff_eq_zero hδ (le_of_lt hs)]
    have h0 : iteratedDeriv k (slabProfile L δ μ) t = 0 := by
      have := (hev.iteratedFDeriv ℝ k).eq_of_nhds
      rw [iteratedDeriv, this]; simp
    rw [h0, abs_zero]; positivity


theorem le_slabModeEig_left {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    Real.pi * ((n₁ : ℝ) + 1) / L ≤ slabModeEig L n₁ n₂ := by
  unfold slabModeEig
  calc Real.pi * ((n₁ : ℝ) + 1) / L = Real.sqrt ((Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

theorem le_slabModeEig_right {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    Real.pi * ((n₂ : ℝ) + 1) / L ≤ slabModeEig L n₁ n₂ := by
  unfold slabModeEig
  calc Real.pi * ((n₂ : ℝ) + 1) / L = Real.sqrt ((Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- The summable weight `(1 + 3μ)^k exp(-β μ)` over the transverse modes. -/
theorem summable_slabWeight {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) (k : ℕ) :
    Summable (fun p : ℕ × ℕ =>
      (1 + 3 * slabModeEig L p.1 p.2) ^ k * Real.exp (-(β * slabModeEig L p.1 p.2))) := by
  set α : ℝ := β * Real.pi / (2 * L * Real.sqrt 2)
  have hα : 0 < α := by positivity
  set K : ℝ := (k.factorial : ℝ) * (6 / β) ^ k * Real.exp (β / 6)
  have hgeo : Summable (fun p : ℕ × ℕ =>
      K * (Real.exp (-α * ((p.1 : ℝ) + 1)) * Real.exp (-α * ((p.2 : ℝ) + 1)))) :=
    ((summable_exp_neg_nat_succ hα).mul_of_nonneg (summable_exp_neg_nat_succ hα)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (pow_nonneg (by
    linarith [slabModeEig_pos hL p.1 p.2]) _) (Real.exp_pos _).le) (fun p => ?_) hgeo
  set μ := slabModeEig L p.1 p.2
  have hμ : 0 < μ := slabModeEig_pos hL p.1 p.2
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hx : 0 ≤ β * (1 + 3 * μ) / 6 := by positivity
  have hpow := Real.pow_div_factorial_le_exp _ hx k
  rw [div_le_iff₀ hfac] at hpow
  have hpow' : (1 + 3 * μ) ^ k ≤
      (k.factorial : ℝ) * (6 / β) ^ k * Real.exp (β / 6 + β * μ / 2) := by
    have h6 : (1 + 3 * μ) ^ k = (6 / β) ^ k * (β * (1 + 3 * μ) / 6) ^ k := by
      rw [← mul_pow]; congr 1; field_simp
    rw [h6]
    have he : β * (1 + 3 * μ) / 6 = β / 6 + β * μ / 2 := by ring
    rw [he] at hpow ⊢
    calc (6 / β) ^ k * (β / 6 + β * μ / 2) ^ k ≤ (6 / β) ^ k *
          (Real.exp (β / 6 + β * μ / 2) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = _ := by ring
  have hsum := slabModeEig_ge_sum hL p.1 p.2
  have hexp : Real.exp (-(β * μ / 2)) ≤
      Real.exp (-α * ((p.1 : ℝ) + 1)) * Real.exp (-α * ((p.2 : ℝ) + 1)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hid : α * ((p.1 : ℝ) + 1) + α * ((p.2 : ℝ) + 1) =
        β / 2 * ((Real.pi * ((p.1 : ℝ) + 1) / L + Real.pi * ((p.2 : ℝ) + 1) / L) /
          Real.sqrt 2) := by
      simp only [α]; field_simp
    have : β / 2 * ((Real.pi * ((p.1 : ℝ) + 1) / L + Real.pi * ((p.2 : ℝ) + 1) / L) /
          Real.sqrt 2) ≤ β / 2 * μ := mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith
  calc (1 + 3 * μ) ^ k * Real.exp (-(β * μ))
      ≤ ((k.factorial : ℝ) * (6 / β) ^ k * Real.exp (β / 6 + β * μ / 2)) *
          Real.exp (-(β * μ)) := mul_le_mul_of_nonneg_right hpow' (Real.exp_pos _).le
    _ = K * Real.exp (-(β * μ / 2)) := by
        have : Real.exp (β / 6 + β * μ / 2) * Real.exp (-(β * μ)) =
            Real.exp (β / 6) * Real.exp (-(β * μ / 2)) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        simp only [K]; rw [mul_assoc, this]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- One cut-off mode of the front-slab series. -/
noncomputable def slabTerm (L δ : ℝ) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) (x : R3) : ℝ :=
  (A p.1 p.2 * slabProfile L δ (slabModeEig L p.1 p.2) (x 0)) * sineMode1D L p.2 (x 2) *
    sineMode1D L p.1 (x 1)

theorem contDiff_coord {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (j : Fin 3) :
    ContDiff ℝ ∞ (fun y : R3 => f (y j)) :=
  hf.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff

theorem contDiff_slabTerm (L δ : ℝ) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) :
    ContDiff ℝ ∞ (slabTerm L δ A p) :=
  ((contDiff_coord (contDiff_const.mul (contDiff_slabProfile L δ _)) 0).mul
    (contDiff_coord (contDiff_sineMode1D L p.2) 2)).mul
      (contDiff_coord (contDiff_sineMode1D L p.1) 1)

theorem norm_iteratedFDeriv_slabTerm_le {L δ M : ℝ} (hL : 0 < L) (hδ : 0 < δ) {k : ℕ}
    (hM : ∀ i ≤ k, ∀ t, |iteratedDeriv i (slabCutoff L δ) t| ≤ M) (A : ℕ → ℕ → ℝ)
    (p : ℕ × ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ k (slabTerm L δ A p) x‖ ≤
      |A p.1 p.2| * M * Real.exp (slabModeEig L p.1 p.2 * (5 * δ / 8)) * (2 / L) *
        (1 + 3 * slabModeEig L p.1 p.2) ^ k := by
  set μ := slabModeEig L p.1 p.2
  have hμ : 0 < μ := slabModeEig_pos hL p.1 p.2
  set a₁ := Real.pi * ((p.1 : ℝ) + 1) / L
  set a₂ := Real.pi * ((p.2 : ℝ) + 1) / L
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity
  have hA0 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i
      (fun y : R3 => A p.1 p.2 * slabProfile L δ μ (y 0)) x‖ ≤
      (|A p.1 p.2| * M * Real.exp (μ * (5 * δ / 8))) * (1 + μ) ^ i := fun i hi => by
    refine (norm_iteratedFDeriv_comp_coord_le (contDiff_const.mul (contDiff_slabProfile L δ μ))
      0 x i).trans ?_
    rw [iteratedDeriv_const_mul_field, abs_mul, mul_assoc (|A p.1 p.2|), mul_assoc (|A p.1 p.2|)]
    exact mul_le_mul_of_nonneg_left
      (abs_iteratedDeriv_slabProfile_le hδ hμ.le (fun j hj => hM j (hj.trans hi)) _)
      (abs_nonneg _)
  have hS : ∀ (n : ℕ) (j : Fin 3) (i : ℕ), ‖iteratedFDeriv ℝ i
      (fun y : R3 => sineMode1D L n (y j)) x‖ ≤
      Real.sqrt (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) ^ i := fun n j i =>
    (norm_iteratedFDeriv_comp_coord_le (contDiff_sineMode1D L n) j x i).trans
      (abs_iteratedDeriv_sineMode1D_le hL n i _)
  have h12 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y : R3 =>
      A p.1 p.2 * slabProfile L δ μ (y 0) * sineMode1D L p.2 (y 2)) x‖ ≤
      (|A p.1 p.2| * M * Real.exp (μ * (5 * δ / 8)) * Real.sqrt (2 / L)) * (1 + μ + a₂) ^ i :=
    fun i hi => norm_iteratedFDeriv_mul_le_geom
      (contDiff_coord (contDiff_const.mul (contDiff_slabProfile L δ μ)) 0)
      (contDiff_coord (contDiff_sineMode1D L p.2) 2) x i
      (fun j hj => hA0 j (hj.trans hi)) (fun j _ => hS p.2 2 j)
  have h := norm_iteratedFDeriv_mul_le_geom
      ((contDiff_coord (contDiff_const.mul (contDiff_slabProfile L δ μ)) 0).mul
        (contDiff_coord (contDiff_sineMode1D L p.2) 2))
      (contDiff_coord (contDiff_sineMode1D L p.1) 1) x k h12 (fun j _ => hS p.1 1 j)
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hle : 1 + μ + a₂ + a₁ ≤ 1 + 3 * μ := by
    linarith [le_slabModeEig_left hL p.1 p.2, le_slabModeEig_right hL p.1 p.2]
  refine h.trans ?_
  calc |A p.1 p.2| * M * Real.exp (μ * (5 * δ / 8)) * Real.sqrt (2 / L) * Real.sqrt (2 / L) *
        (1 + μ + a₂ + a₁) ^ k
      ≤ |A p.1 p.2| * M * Real.exp (μ * (5 * δ / 8)) * Real.sqrt (2 / L) * Real.sqrt (2 / L) *
        (1 + 3 * μ) ^ k := by
        have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
        gcongr
    _ = _ := by rw [mul_assoc _ (Real.sqrt (2 / L)) (Real.sqrt (2 / L)), hsq]


/-- The second derivative along a line. -/
theorem iteratedFDeriv_two_eq_iteratedDeriv_line {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (x v : R3) :
    iteratedFDeriv ℝ 2 f x ![v, v] = iteratedDeriv 2 (fun t : ℝ => f (x + t • v)) 0 := by
  set g : ℝ →L[ℝ] R3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hfun : (fun t : ℝ => f (x + t • v)) = (fun z => f (x + z)) ∘ g := by
    funext t; simp [g]
  have hc : ContDiff ℝ ∞ (fun z => f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [hfun, iteratedDeriv, g.iteratedFDeriv_comp_right hc 0 (by norm_cast),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  have hv : (fun _ : Fin 2 => g 1) = ![v, v] := by
    funext i; fin_cases i <;> simp [g]
  simp only [map_zero, add_zero]
  rw [show (fun i : Fin 2 => g ((fun _ : Fin 2 => (1 : ℝ)) i)) = ![v, v] from hv]

theorem laplacian_eq_sum_line {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f) (x : R3) :
    Δ f x = ∑ i : Fin 3, iteratedDeriv 2
      (fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin 3) ℝ i)) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin 3) ℝ)]
  exact Finset.sum_congr rfl fun i _ => iteratedFDeriv_two_eq_iteratedDeriv_line hf x _

theorem iteratedDeriv_two_sinh_affine (μ c y : ℝ) :
    iteratedDeriv 2 (fun s => Real.sinh (μ * (c - s))) y = μ ^ 2 * Real.sinh (μ * (c - y)) := by
  have hfun : (fun s => Real.sinh (μ * (c - s))) = fun s => Real.sinh ((-μ) * (s + (-c))) := by
    funext s; ring_nf
  rw [hfun, iteratedDeriv_comp_add_const (f := fun s => Real.sinh ((-μ) * s)),
    iteratedDeriv_comp_const_mul Real.contDiff_sinh,
    show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_sinh]
  ring_nf

theorem iteratedDeriv_two_sin_affine (a b y : ℝ) :
    iteratedDeriv 2 (fun s => Real.sin (a * (s + b))) y = -(a ^ 2 * Real.sin (a * (y + b))) := by
  rw [iteratedDeriv_comp_add_const (f := fun s => Real.sin (a * s)),
    iteratedDeriv_comp_const_mul Real.contDiff_sin,
    show (2 : ℕ) = 2 * 1 from rfl, Real.iteratedDeriv_even_sin]
  simp

/-- One (uncut) mode of the front-slab series. -/
noncomputable def slabMode (L : ℝ) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) (x : R3) : ℝ :=
  (A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))) * sineMode1D L p.2 (x 2) *
    sineMode1D L p.1 (x 1)

theorem contDiff_slabMode (L : ℝ) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) :
    ContDiff ℝ ∞ (slabMode L A p) :=
  ((contDiff_coord (contDiff_const.mul
      (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))) 0).mul
    (contDiff_coord (contDiff_sineMode1D L p.2) 2)).mul
      (contDiff_coord (contDiff_sineMode1D L p.1) 1)

theorem laplacian_slabMode {L : ℝ} (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) (x : R3) :
    Δ (slabMode L A p) x = 0 := by
  rw [laplacian_eq_sum_line (contDiff_slabMode L A p), Fin.sum_univ_three]
  set μ := slabModeEig L p.1 p.2
  set a₁ := Real.pi * ((p.1 : ℝ) + 1) / L
  set a₂ := Real.pi * ((p.2 : ℝ) + 1) / L
  set σ : ℝ → ℝ := fun s => Real.sinh (μ * (L / 2 - s))
  set S₁ : ℝ → ℝ := fun s => Real.sin (a₁ * (s + L / 2))
  set S₂ : ℝ → ℝ := fun s => Real.sin (a₂ * (s + L / 2))
  have hs₁ : ∀ t, sineMode1D L p.1 t = Real.sqrt (2 / L) * S₁ t := fun _ => rfl
  have hs₂ : ∀ t, sineMode1D L p.2 t = Real.sqrt (2 / L) * S₂ t := fun _ => rfl
  have e0 : (fun t : ℝ => slabMode L A p (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 0)) =
      fun t => (A p.1 p.2 * sineMode1D L p.2 (x 2) * sineMode1D L p.1 (x 1)) * σ (t + x 0) := by
    funext t; simp [slabMode, σ, μ]; ring_nf
  have e1 : (fun t : ℝ => slabMode L A p (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 1)) =
      fun t => (A p.1 p.2 * σ (x 0) * sineMode1D L p.2 (x 2) * Real.sqrt (2 / L)) *
        S₁ (t + x 1) := by
    funext t; simp [slabMode, σ, μ, hs₁, S₁]; ring_nf
  have e2 : (fun t : ℝ => slabMode L A p (x + t • EuclideanSpace.basisFun (Fin 3) ℝ 2)) =
      fun t => (A p.1 p.2 * σ (x 0) * sineMode1D L p.1 (x 1) * Real.sqrt (2 / L)) *
        S₂ (t + x 2) := by
    funext t; simp [slabMode, σ, μ, hs₂, S₂]; ring_nf
  rw [e0, e1, e2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_add_const (f := σ), iteratedDeriv_comp_add_const (f := S₁),
    iteratedDeriv_comp_add_const (f := S₂)]
  simp only [zero_add]
  rw [iteratedDeriv_two_sinh_affine, iteratedDeriv_two_sin_affine, iteratedDeriv_two_sin_affine]
  have hμ : μ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := slabModeEig_sq p.1 p.2
  rw [hμ, hs₁, hs₂]
  simp only [σ, S₁, S₂]
  ring


/-- The iterated front-slab series, exactly as in `slab_harmonic_front_series_rep`. -/
noncomputable def slabSeries (L : ℝ) (A : ℕ → ℕ → ℝ) (x : R3) : ℝ :=
  ∑' n₁ : ℕ, (∑' n₂ : ℕ, A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
    sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1)

/-- The smooth global extension `U = ∑ χ(x 0) · (mode)`. -/
noncomputable def slabExt (L δ : ℝ) (A : ℕ → ℕ → ℝ) (x : R3) : ℝ :=
  ∑' p : ℕ × ℕ, slabTerm L δ A p x

/-- Explicit sup constant: `(2/L) ∑ (1 + 3μ)^k exp(-μ δ / 4)`. -/
noncomputable def slabSupConst (L δ : ℝ) (k : ℕ) : ℝ :=
  2 / L * ∑' p : ℕ × ℕ, (1 + 3 * slabModeEig L p.1 p.2) ^ k *
    Real.exp (-(δ / 4 * slabModeEig L p.1 p.2))

theorem nonneg_of_decay {L δ C_A : ℝ} {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ)) :
    0 ≤ C_A := by
  have h := (abs_nonneg _).trans (hA 0 0)
  exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)

theorem norm_iteratedFDeriv_slabTerm_le_decay {L δ M C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {k : ℕ} (hM : ∀ i ≤ k, ∀ t, |iteratedDeriv i (slabCutoff L δ) t| ≤ M) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    (p : ℕ × ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ k (slabTerm L δ A p) x‖ ≤
      C_A * M * (2 / L) * ((1 + 3 * slabModeEig L p.1 p.2) ^ k *
        Real.exp (-(δ / 8 * slabModeEig L p.1 p.2))) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (Nat.zero_le _) 0)
  have hC : 0 ≤ C_A := nonneg_of_decay hA
  set μ := slabModeEig L p.1 p.2
  have hμ : 0 < μ := slabModeEig_pos hL p.1 p.2
  have he : Real.exp (-(3 / 4) * μ * δ) * Real.exp (μ * (5 * δ / 8)) =
      Real.exp (-(δ / 8 * μ)) := by rw [← Real.exp_add]; ring_nf
  refine (norm_iteratedFDeriv_slabTerm_le hL hδ hM A p x).trans ?_
  have hp : 0 ≤ (1 + 3 * μ) ^ k := pow_nonneg (by linarith) _
  calc |A p.1 p.2| * M * Real.exp (μ * (5 * δ / 8)) * (2 / L) * (1 + 3 * μ) ^ k
      ≤ (C_A * Real.exp (-(3 / 4) * μ * δ)) * M * Real.exp (μ * (5 * δ / 8)) * (2 / L) *
          (1 + 3 * μ) ^ k := by gcongr; exact hA p.1 p.2
    _ = C_A * M * (2 / L) * ((1 + 3 * μ) ^ k * (Real.exp (-(3 / 4) * μ * δ) *
          Real.exp (μ * (5 * δ / 8)))) := by ring
    _ = _ := by rw [he]

theorem slabTerm_series_bounds {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ)) :
    ∃ v : ℕ → ℕ × ℕ → ℝ, (∀ k : ℕ, (k : ℕ∞) ≤ ⊤ → Summable (v k)) ∧
      ∀ (k : ℕ) (p : ℕ × ℕ) (x : R3), (k : ℕ∞) ≤ ⊤ →
        ‖iteratedFDeriv ℝ k (slabTerm L δ A p) x‖ ≤ v k p := by
  choose M _ hM using fun k => exists_bound_iteratedDeriv_slabCutoff L hδ k
  exact ⟨fun k p => C_A * M k * (2 / L) * ((1 + 3 * slabModeEig L p.1 p.2) ^ k *
        Real.exp (-(δ / 8 * slabModeEig L p.1 p.2))),
    fun k _ => (summable_slabWeight hL (by positivity : 0 < δ / 8) k).mul_left _,
    fun k p x _ => norm_iteratedFDeriv_slabTerm_le_decay hL hδ (hM k) hA p x⟩

/-- **L2c.** The cut-off series is a globally smooth function. -/
theorem contDiff_slabExt {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ)) :
    ContDiff ℝ ∞ (slabExt L δ A) := by
  obtain ⟨v, hv, hfv⟩ := slabTerm_series_bounds hL hδ hA
  have h3 : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (slabTerm L δ A p) := contDiff_slabTerm L δ A
  exact contDiff_tsum h3 hv hfv

theorem slabTerm_eventuallyEq_slabMode {L δ : ℝ} (hδ : 0 < δ) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ)
    {x : R3} (hx : |x 0 - L / 2| < δ / 2) :
    slabTerm L δ A p =ᶠ[nhds x] slabMode L A p := by
  have hopen : IsOpen {y : R3 | |y 0 - L / 2| < δ / 2} :=
    isOpen_lt (continuous_abs.comp
      (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous).sub continuous_const))
      continuous_const
  filter_upwards [hopen.mem_nhds hx] with y hy
  simp only [slabTerm, slabMode, slabProfile, slabCutoff_eq_one hδ (le_of_lt hy), one_mul]

theorem slabTerm_eq_slabMode {L δ : ℝ} (hδ : 0 < δ) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ)
    {x : R3} (hx : |x 0 - L / 2| ≤ δ / 2) : slabTerm L δ A p x = slabMode L A p x := by
  simp only [slabTerm, slabMode, slabProfile, slabCutoff_eq_one hδ hx, one_mul]

theorem norm_iteratedFDeriv_slabMode_le {L : ℝ} (hL : 0 < L) (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ)
    (k : ℕ) (x : R3) :
    ‖iteratedFDeriv ℝ k (slabMode L A p) x‖ ≤
      |A p.1 p.2| * Real.exp (slabModeEig L p.1 p.2 * |x 0 - L / 2|) * (2 / L) *
        (1 + 3 * slabModeEig L p.1 p.2) ^ k := by
  set μ := slabModeEig L p.1 p.2
  have hμ : 0 < μ := slabModeEig_pos hL p.1 p.2
  set a₁ := Real.pi * ((p.1 : ℝ) + 1) / L
  set a₂ := Real.pi * ((p.2 : ℝ) + 1) / L
  have ha₁ : 0 ≤ a₁ := by positivity
  have ha₂ : 0 ≤ a₂ := by positivity
  have hσ : ContDiff ℝ ∞ (fun t => A p.1 p.2 * Real.sinh (μ * (L / 2 - t))) :=
    contDiff_const.mul
      (Real.contDiff_sinh.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))
  have hA0 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i
      (fun y : R3 => A p.1 p.2 * Real.sinh (μ * (L / 2 - y 0))) x‖ ≤
      (|A p.1 p.2| * Real.exp (μ * |x 0 - L / 2|)) * μ ^ i := fun i _ => by
    refine (norm_iteratedFDeriv_comp_coord_le hσ 0 x i).trans ?_
    rw [iteratedDeriv_const_mul_field, abs_mul]
    have h := abs_iteratedDeriv_sinh_affine_le μ (L / 2) i (x 0)
    rw [abs_of_pos hμ] at h
    calc |A p.1 p.2| * |iteratedDeriv i (fun s => Real.sinh (μ * (L / 2 - s))) (x 0)|
        ≤ |A p.1 p.2| * (μ ^ i * Real.exp (μ * |x 0 - L / 2|)) :=
          mul_le_mul_of_nonneg_left h (abs_nonneg _)
      _ = _ := by ring
  have hS : ∀ (n : ℕ) (j : Fin 3) (i : ℕ), ‖iteratedFDeriv ℝ i
      (fun y : R3 => sineMode1D L n (y j)) x‖ ≤
      Real.sqrt (2 / L) * (Real.pi * ((n : ℝ) + 1) / L) ^ i := fun n j i =>
    (norm_iteratedFDeriv_comp_coord_le (contDiff_sineMode1D L n) j x i).trans
      (abs_iteratedDeriv_sineMode1D_le hL n i _)
  have h12 : ∀ i ≤ k, ‖iteratedFDeriv ℝ i (fun y : R3 =>
      A p.1 p.2 * Real.sinh (μ * (L / 2 - y 0)) * sineMode1D L p.2 (y 2)) x‖ ≤
      (|A p.1 p.2| * Real.exp (μ * |x 0 - L / 2|) * Real.sqrt (2 / L)) * (μ + a₂) ^ i :=
    fun i hi => norm_iteratedFDeriv_mul_le_geom (contDiff_coord hσ 0)
      (contDiff_coord (contDiff_sineMode1D L p.2) 2) x i
      (fun j hj => hA0 j (hj.trans hi)) (fun j _ => hS p.2 2 j)
  have h := norm_iteratedFDeriv_mul_le_geom
      ((contDiff_coord hσ 0).mul (contDiff_coord (contDiff_sineMode1D L p.2) 2))
      (contDiff_coord (contDiff_sineMode1D L p.1) 1) x k h12 (fun j _ => hS p.1 1 j)
  have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L := Real.mul_self_sqrt (by positivity)
  have hle : μ + a₂ + a₁ ≤ 1 + 3 * μ := by
    linarith [le_slabModeEig_left hL p.1 p.2, le_slabModeEig_right hL p.1 p.2]
  refine h.trans ?_
  calc |A p.1 p.2| * Real.exp (μ * |x 0 - L / 2|) * Real.sqrt (2 / L) * Real.sqrt (2 / L) *
        (μ + a₂ + a₁) ^ k
      ≤ |A p.1 p.2| * Real.exp (μ * |x 0 - L / 2|) * Real.sqrt (2 / L) * Real.sqrt (2 / L) *
        (1 + 3 * μ) ^ k := by gcongr
    _ = _ := by rw [mul_assoc _ (Real.sqrt (2 / L)) (Real.sqrt (2 / L)), hsq]

theorem norm_iteratedFDeriv_slabMode_le_decay {L δ C_A : ℝ} (hL : 0 < L) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    (p : ℕ × ℕ) (k : ℕ) {x : R3} (hx : |x 0 - L / 2| ≤ δ / 2) :
    ‖iteratedFDeriv ℝ k (slabMode L A p) x‖ ≤
      C_A * (2 / L) * ((1 + 3 * slabModeEig L p.1 p.2) ^ k *
        Real.exp (-(δ / 4 * slabModeEig L p.1 p.2))) := by
  have hC : 0 ≤ C_A := nonneg_of_decay hA
  set μ := slabModeEig L p.1 p.2
  have hμ : 0 < μ := slabModeEig_pos hL p.1 p.2
  refine (norm_iteratedFDeriv_slabMode_le hL A p k x).trans ?_
  have hp : 0 ≤ (1 + 3 * μ) ^ k := pow_nonneg (by linarith) _
  have hexp : Real.exp (-(3 / 4) * μ * δ) * Real.exp (μ * |x 0 - L / 2|) ≤
      Real.exp (-(δ / 4 * μ)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  calc |A p.1 p.2| * Real.exp (μ * |x 0 - L / 2|) * (2 / L) * (1 + 3 * μ) ^ k
      ≤ (C_A * Real.exp (-(3 / 4) * μ * δ)) * Real.exp (μ * |x 0 - L / 2|) * (2 / L) *
          (1 + 3 * μ) ^ k := by gcongr; exact hA p.1 p.2
    _ = C_A * (2 / L) * ((1 + 3 * μ) ^ k * (Real.exp (-(3 / 4) * μ * δ) *
          Real.exp (μ * |x 0 - L / 2|))) := by ring
    _ ≤ _ := by gcongr

/-- Derivatives of `U` inside the slab are the sums of the mode derivatives. -/
theorem iteratedFDeriv_slabExt_eq {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    (k : ℕ) {x : R3} (hx : |x 0 - L / 2| < δ / 2) :
    iteratedFDeriv ℝ k (slabExt L δ A) x = ∑' p : ℕ × ℕ, iteratedFDeriv ℝ k (slabMode L A p) x := by
  obtain ⟨v, hv, hfv⟩ := slabTerm_series_bounds hL hδ hA
  have h3 : ∀ p, ContDiff ℝ (⊤ : ℕ∞) (slabTerm L δ A p) := contDiff_slabTerm L δ A
  unfold slabExt
  rw [iteratedFDeriv_tsum_apply h3 hv hfv le_top x]
  exact tsum_congr fun p =>
    ((slabTerm_eventuallyEq_slabMode hδ A p hx).iteratedFDeriv ℝ k).eq_of_nhds

theorem summable_norm_iteratedFDeriv_slabMode {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    (k : ℕ) {x : R3} (hx : |x 0 - L / 2| ≤ δ / 2) :
    Summable (fun p : ℕ × ℕ => ‖iteratedFDeriv ℝ k (slabMode L A p) x‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun p => norm_iteratedFDeriv_slabMode_le_decay hL hA p k hx)
    ((summable_slabWeight hL (by positivity : 0 < δ / 4) k).mul_left _)

/-- **L2b.** Explicit sup bound for every derivative of `U` inside the slab. -/
theorem norm_iteratedFDeriv_slabExt_le {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    (k : ℕ) {x : R3} (hx : |x 0 - L / 2| < δ / 2) :
    ‖iteratedFDeriv ℝ k (slabExt L δ A) x‖ ≤ C_A * slabSupConst L δ k := by
  rw [iteratedFDeriv_slabExt_eq hL hδ hA k hx]
  have hs := summable_norm_iteratedFDeriv_slabMode hL hδ hA k (le_of_lt hx)
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  refine (Summable.tsum_le_tsum (fun p => norm_iteratedFDeriv_slabMode_le_decay hL hA p k
    (le_of_lt hx)) hs ((summable_slabWeight hL (by positivity : 0 < δ / 4) k).mul_left _)).trans ?_
  rw [tsum_mul_left, slabSupConst, mul_assoc]

/-- **L2a (harmonic).** `U` is harmonic inside the slab. -/
theorem laplacian_slabExt_eq_zero {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    {x : R3} (hx : |x 0 - L / 2| < δ / 2) :
    Δ (slabExt L δ A) x = 0 := by
  set e := EuclideanSpace.basisFun (Fin 3) ℝ
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e]
  simp only
  have hs := summable_norm_iteratedFDeriv_slabMode hL hδ hA 2 (le_of_lt hx)
  have hS : Summable (fun p : ℕ × ℕ => iteratedFDeriv ℝ 2 (slabMode L A p) x) :=
    Summable.of_norm hs
  have hterm : ∀ i : Fin 3, iteratedFDeriv ℝ 2 (slabExt L δ A) x ![e i, e i] =
      ∑' p : ℕ × ℕ, iteratedFDeriv ℝ 2 (slabMode L A p) x ![e i, e i] := fun i => by
    rw [iteratedFDeriv_slabExt_eq hL hδ hA 2 hx]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℝ ![e i, e i]).map_tsum hS
  simp_rw [hterm]
  have hSi : ∀ i ∈ (Finset.univ : Finset (Fin 3)), Summable
      (fun p : ℕ × ℕ => iteratedFDeriv ℝ 2 (slabMode L A p) x ![e i, e i]) := fun i _ =>
    Summable.of_norm_bounded hs fun p => by
      refine ((iteratedFDeriv ℝ 2 (slabMode L A p) x).le_opNorm _).trans (le_of_eq ?_)
      simp [Fin.prod_univ_two, e]
  have hsw := Summable.tsum_finsetSum hSi
  rw [← hsw]
  refine (tsum_congr fun p => ?_).trans tsum_zero
  have := laplacian_slabMode (L := L) A p x
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ e] at this
  exact this

/-- `U = W` on the closed slab `|x 0 - L/2| ≤ δ/2`. -/
theorem slabExt_eq_slabSeries {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    {x : R3} (hx : |x 0 - L / 2| ≤ δ / 2) :
    slabExt L δ A x = slabSeries L A x := by
  have hs : Summable (fun p : ℕ × ℕ => slabMode L A p x) := by
    refine Summable.of_norm_bounded ((summable_slabWeight hL (by positivity : 0 < δ / 4) 0).mul_left
      (C_A * (2 / L))) fun p => ?_
    have := norm_iteratedFDeriv_slabMode_le_decay hL hA p 0 hx
    rwa [norm_iteratedFDeriv_zero] at this
  rw [slabExt, tsum_congr fun p => slabTerm_eq_slabMode hδ A p hx, hs.tsum_prod, slabSeries]
  refine tsum_congr fun n₁ => ?_
  rw [← tsum_mul_right]
  rfl

/-- `U` vanishes on the face `x 0 = L/2`. -/
theorem slabExt_face {L δ : ℝ} (A : ℕ → ℕ → ℝ) {x : R3} (hx : x 0 = L / 2) :
    slabExt L δ A x = 0 := by
  simp [slabExt, slabTerm, slabProfile, hx]


/-! ## The normal derivative on the face -/

/-- The `k`-th derivative along a line. -/
theorem iteratedFDeriv_const_eq_iteratedDeriv_line {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (x v : R3) :
    iteratedFDeriv ℝ k f x (fun _ => v) = iteratedDeriv k (fun t : ℝ => f (x + t • v)) 0 := by
  set g : ℝ →L[ℝ] R3 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  have hfun : (fun t : ℝ => f (x + t • v)) = (fun z => f (x + z)) ∘ g := by
    funext t; simp [g]
  have hc : ContDiff ℝ ∞ (fun z => f (x + z)) := hf.comp (contDiff_const.add contDiff_id)
  rw [hfun, iteratedDeriv, g.iteratedFDeriv_comp_right hc 0 (by norm_cast; exact le_top),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [g]

/-- The face normal derivative `∂₀ W (L/2, y₁, y₂) = ∑ (-μ A) s_{n₂}(y₂) s_{n₁}(y₁)` of the
front-slab series. -/
noncomputable def slabFaceNormal (L : ℝ) (A : ℕ → ℕ → ℝ) (y₁ y₂ : ℝ) : ℝ :=
  ∑' n₁ : ℕ, (∑' n₂ : ℕ, (-slabModeEig L n₁ n₂ * A n₁ n₂) * sineMode1D L n₂ y₂) *
    sineMode1D L n₁ y₁

theorem fderiv_slabMode_face {L : ℝ} (A : ℕ → ℕ → ℝ) (p : ℕ × ℕ) {x : R3} (hx : x 0 = L / 2) :
    iteratedFDeriv ℝ 1 (slabMode L A p) x (fun _ => EuclideanSpace.single 0 1) =
      (-slabModeEig L p.1 p.2 * A p.1 p.2) * sineMode1D L p.2 (x 2) * sineMode1D L p.1 (x 1) := by
  rw [iteratedFDeriv_const_eq_iteratedDeriv_line (contDiff_slabMode L A p)]
  set μ := slabModeEig L p.1 p.2
  have e0 : (fun t : ℝ => slabMode L A p (x + t • EuclideanSpace.single 0 1)) =
      fun t => (A p.1 p.2 * sineMode1D L p.2 (x 2) * sineMode1D L p.1 (x 1)) *
        (fun s => Real.sinh ((-μ) * s)) (t + (x 0 - L / 2)) := by
    funext t
    have hc : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by simp
    have hc1 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
    have hc2 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
    simp only [slabMode]
    rw [hc, hc1, hc2, show μ * (L / 2 - (x 0 + t)) = (-μ) * (t + (x 0 - L / 2)) by ring]
    ring
  rw [e0, iteratedDeriv_const_mul_field, iteratedDeriv_comp_add_const
    (f := fun s => Real.sinh ((-μ) * s)), iteratedDeriv_comp_const_mul Real.contDiff_sinh,
    iteratedDeriv_one, Real.deriv_sinh, hx]
  simp
  ring

/-- **Normal derivative of `U` on the face.** -/
theorem fderiv_slabExt_face {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    {x : R3} (hx : x 0 = L / 2) :
    fderiv ℝ (slabExt L δ A) x (EuclideanSpace.single 0 1) = slabFaceNormal L A (x 1) (x 2) := by
  have hx' : |x 0 - L / 2| < δ / 2 := by rw [hx, sub_self, abs_zero]; positivity
  have h1 : fderiv ℝ (slabExt L δ A) x (EuclideanSpace.single 0 1) =
      iteratedFDeriv ℝ 1 (slabExt L δ A) x (fun _ => EuclideanSpace.single 0 1) := by
    rw [iteratedFDeriv_one_apply]
  have hs := summable_norm_iteratedFDeriv_slabMode hL hδ hA 1 (le_of_lt hx')
  have hS : Summable (fun p : ℕ × ℕ => iteratedFDeriv ℝ 1 (slabMode L A p) x) :=
    Summable.of_norm hs
  have hmap : (∑' p : ℕ × ℕ, iteratedFDeriv ℝ 1 (slabMode L A p) x)
      (fun _ => EuclideanSpace.single 0 1) =
      ∑' p : ℕ × ℕ, iteratedFDeriv ℝ 1 (slabMode L A p) x (fun _ => EuclideanSpace.single 0 1) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R3) ℝ
      (fun _ => EuclideanSpace.single 0 1)).map_tsum hS
  rw [h1, iteratedFDeriv_slabExt_eq hL hδ hA 1 hx', hmap]
  have hSv : Summable (fun p : ℕ × ℕ =>
      (-slabModeEig L p.1 p.2 * A p.1 p.2) * sineMode1D L p.2 (x 2) * sineMode1D L p.1 (x 1)) := by
    refine Summable.of_norm_bounded hs fun p => ?_
    rw [← fderiv_slabMode_face A p hx]
    refine ((iteratedFDeriv ℝ 1 (slabMode L A p) x).le_opNorm _).trans (le_of_eq ?_)
    simp
  rw [tsum_congr fun p => fderiv_slabMode_face A p hx, hSv.tsum_prod, slabFaceNormal]
  refine tsum_congr fun n₁ => ?_
  rw [← tsum_mul_right]

/-! ## The series itself on the open slab -/

theorem eqOn_slabExt_slabSeries {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ)) :
    Set.EqOn (slabExt L δ A) (slabSeries L A) {x : R3 | |x 0 - L / 2| < δ / 2} :=
  fun _ hx => slabExt_eq_slabSeries hL hδ hA (le_of_lt hx)

theorem isOpen_slab (L δ : ℝ) : IsOpen {x : R3 | |x 0 - L / 2| < δ / 2} :=
  isOpen_lt (continuous_abs.comp
    (((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).continuous).sub continuous_const))
    continuous_const

/-- **L2a.** The series `W` is `C^∞` on the open slab `|x 0 - L/2| < δ/2`. -/
theorem contDiffOn_slabSeries {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ)) :
    ContDiffOn ℝ ∞ (slabSeries L A) {x : R3 | |x 0 - L / 2| < δ / 2} :=
  (contDiff_slabExt hL hδ hA).contDiffOn.congr fun _ hx =>
    (eqOn_slabExt_slabSeries hL hδ hA hx).symm

/-- **L2a (harmonic).** `Δ W = 0` on the open slab. -/
theorem laplacian_slabSeries_eq_zero {L δ C_A : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ))
    {x : R3} (hx : |x 0 - L / 2| < δ / 2) : Δ (slabSeries L A) x = 0 := by
  have hev : slabSeries L A =ᶠ[𝓝 x] slabExt L δ A := by
    filter_upwards [(isOpen_slab L δ).mem_nhds hx] with y hy
    exact (eqOn_slabExt_slabSeries hL hδ hA hy).symm
  rw [(laplacian_congr_nhds hev).eq_of_nhds]
  exact laplacian_slabExt_eq_zero hL hδ hA hx

/-! ## Explicit coefficient bound (private AH65 lemmas copied verbatim) -/

/-- Measurable equivalence `(ℝ × (ℝ × ℝ)) ≃ᵐ R3` preserving 3D Lebesgue measure. -/
private noncomputable def eSlab3 : (ℝ × ℝ × ℝ) ≃ᵐ R3 where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv x := by ext j; fin_cases j <;> rfl
  measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j => by fin_cases j <;> fun_prop)
  measurable_invFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)

private lemma measurePreserving_eSlab3 : MeasurePreserving eSlab3 volume volume := by
  have h1 := measurePreserving_boxCoordEquiv b3
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow.symm) volume volume :=
    (volume_preserving_finTwoArrow (α := ℝ)).symm
  let eq3 : (ℝ × ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow.symm)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have heq : (eSlab3 : (ℝ × ℝ × ℝ) → R3) = fun p => boxCoordEquiv b3 (eq3 p) := by
    funext ⟨a, b, c⟩; ext j
    have hinner := boxCoordEquiv_inner b3 (eq3 (a, b, c)) j
    rw [show ⟪b3 j, boxCoordEquiv b3 (eq3 (a, b, c))⟫ =
      boxCoordEquiv b3 (eq3 (a, b, c)) j by simp [b3, EuclideanSpace.inner_single_left]] at hinner
    rw [hinner]
    fin_cases j <;> rfl
  have hmp_eq3 : MeasurePreserving eq3 volume volume :=
    ((MeasurePreserving.id volume).prod h2).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hcomp := h1.comp hmp_eq3
  simpa [Function.comp_def, ← heq] using hcomp

private lemma prod_restrict_eSlab3 (K : Set ℝ) :
    (volume.restrict K).prod (volume.restrict (K ×ˢ K)) =
      (volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K)) := by
  rw [Measure.prod_restrict]
  rfl

private lemma preimage_eSlab3_boxSetND (L : ℝ) :
    eSlab3 ⁻¹' boxSetND b3 L =
      Set.Ioc (-L / 2) (L / 2) ×ˢ (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_preimage, Set.mem_prod, boxSetND, Set.mem_ofPred_eq, Set.mem_Ioc]
  have h0 : ⟪b3 0, eSlab3 (a, b, c)⟫ = a := by
    rw [show ⟪b3 0, eSlab3 (a, b, c)⟫ = (eSlab3 (a, b, c) : R3) 0 by
      simp [b3, EuclideanSpace.inner_single_left]]
    rfl
  have h1 : ⟪b3 1, eSlab3 (a, b, c)⟫ = b := by
    rw [show ⟪b3 1, eSlab3 (a, b, c)⟫ = (eSlab3 (a, b, c) : R3) 1 by
      simp [b3, EuclideanSpace.inner_single_left]]
    rfl
  have h2 : ⟪b3 2, eSlab3 (a, b, c)⟫ = c := by
    rw [show ⟪b3 2, eSlab3 (a, b, c)⟫ = (eSlab3 (a, b, c) : R3) 2 by
      simp [b3, EuclideanSpace.inner_single_left]]
    rfl
  constructor
  · intro h; exact ⟨h0 ▸ h 0, h1 ▸ h 1, h2 ▸ h 2⟩
  · rintro ⟨ha, hb, hc⟩ j
    fin_cases j
    · change -L / 2 < ⟪b3 0, eSlab3 (a, b, c)⟫ ∧ ⟪b3 0, eSlab3 (a, b, c)⟫ ≤ L / 2
      rwa [h0]
    · change -L / 2 < ⟪b3 1, eSlab3 (a, b, c)⟫ ∧ ⟪b3 1, eSlab3 (a, b, c)⟫ ≤ L / 2
      rwa [h1]
    · change -L / 2 < ⟪b3 2, eSlab3 (a, b, c)⟫ ∧ ⟪b3 2, eSlab3 (a, b, c)⟫ ≤ L / 2
      rwa [h2]


private lemma transverseProj_integrableOn {L : ℝ} {u : R3 → ℝ} (hu : MemLp u 2 (μBox3 L))
    (n₁ n₂ : ℕ) :
    IntegrableOn (transverseProj L u n₁ n₂) (Set.Ioc (-L / 2) (L / 2)) volume := by
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  have hprod_int : Integrable (fun p : ℝ × ℝ × ℝ =>
      u (eSlab3 p) * sineMode1D L n₁ p.2.1 * sineMode1D L n₂ p.2.2)
      ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
    rw [prod_restrict_eSlab3 K]
    have hc : Continuous (fun x : R3 => sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) :=
      ((contDiff_sineMode1D L n₁).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
      ((contDiff_sineMode1D L n₂).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hcomp : IntegrableOn (fun x => u x * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2))
        (boxSetND b3 L) volume :=
      (hu.integrable_mul (memLp_two_μBox3_of_continuous L hc)).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have hpre := (measurePreserving_eSlab3.integrableOn_comp_preimage
      eSlab3.measurableEmbedding).mpr hcomp
    rw [preimage_eSlab3_boxSetND L] at hpre
    exact hpre.congr_fun (fun ⟨_, _, _⟩ _ => rfl)
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  exact hprod_int.integral_prod_left

private lemma slab_mode_exp_decay {L R₀ : ℝ} (hL : 0 < L) (hR₀_lo : -L / 2 ≤ R₀)
    (hR₀_hi : R₀ < L / 2) {w : H1Box3 L} {A : ℕ → ℕ → ℝ}
    (hA_spec : ∀ n₁ n₂ : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (L / 2))),
      transverseProj L (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) n₁ n₂ t =
        A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t))) :
    let δ : ℝ := L / 2 - R₀
    let y₀ : ℝ := (3 / 4) * (Real.pi / L) * δ
    let κ₀ : ℝ := (1 - Real.exp (-2 * y₀)) / 2
    let C_A : ℝ := (2 / L) * (L / (Real.sqrt (δ / 4) * κ₀)) * ‖h1ValLp L w‖
    0 ≤ C_A ∧ ∀ n₁ n₂ : ℕ,
      |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ) := by
  intro δ y₀ κ₀ C_A
  let w0 : R3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hy₀_pos : 0 < y₀ := by dsimp only [y₀]; positivity
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀]
    have : Real.exp (-2 * y₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hCA_nn : 0 ≤ C_A := by dsimp only [C_A]; positivity
  have hw0_lp : MemLp w0 2 (μBox3 L) := by
    refine (Lp.memLp (h1ValLp L w)).ae_eq ?_
    filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
    change (valProjCLM.compLp w.1) x = _; rw [hx]; rfl
  have hw0_int : IntegrableOn w0 (boxSetND b3 L) volume := hw0_lp.integrable one_le_two
  have hw0_sq_int : IntegrableOn (fun x => (w0 x) ^ 2) (boxSetND b3 L) volume :=
    hw0_lp.integrable_sq
  have hw0_sq : ∫ x in boxSetND b3 L, (w0 x) ^ 2 = ‖h1ValLp L w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
    change (w0 x) ^ 2 = inner ℝ ((valProjCLM.compLp w.1) x) ((valProjCLM.compLp w.1) x)
    rw [hx]; simp [valProjCLM, w0, sq]
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  have hK2_vol : (volume (K ×ˢ K)).toReal = L ^ 2 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      show L / 2 - -L / 2 = L by ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]
    ring
  have hslice_sq : ∀ᵐ t ∂(volume.restrict K),
      IntegrableOn (fun y : ℝ × ℝ => (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2)
        (K ×ˢ K) volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ × ℝ => (w0 (eSlab3 p)) ^ 2)
        ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
      rw [prod_restrict_eSlab3 K]
      have := (measurePreserving_eSlab3.integrableOn_comp_preimage
        eSlab3.measurableEmbedding).mpr hw0_sq_int
      rwa [preimage_eSlab3_boxSetND L] at this
    exact hcomp.prod_right_ae
  have hslice_w0 : ∀ᵐ t ∂(volume.restrict K),
      IntegrableOn (fun y : ℝ × ℝ => w0 (WithLp.toLp 2 ![t, y.1, y.2]))
        (K ×ˢ K) volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ × ℝ => w0 (eSlab3 p))
        ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
      rw [prod_restrict_eSlab3 K]
      have := (measurePreserving_eSlab3.integrableOn_comp_preimage
        eSlab3.measurableEmbedding).mpr hw0_int
      rwa [preimage_eSlab3_boxSetND L] at this
    exact hcomp.prod_right_ae
  have hint_rhs : IntegrableOn
      (fun t => (2 / L) ^ 2 * L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2)
      K volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ × ℝ => (w0 (eSlab3 p)) ^ 2)
        ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
      rw [prod_restrict_eSlab3 K]
      have := (measurePreserving_eSlab3.integrableOn_comp_preimage
        eSlab3.measurableEmbedding).mpr hw0_sq_int
      rwa [preimage_eSlab3_boxSetND L] at this
    exact hcomp.integral_prod_left.const_mul _
  refine ⟨hCA_nn, fun n₁ n₂ => ?_⟩
  set μ := slabModeEig L n₁ n₂
  have hμ_ge : Real.pi / L ≤ μ := by
    have h1 : (Real.pi / L) ^ 2 ≤ μ ^ 2 := by
      rw [slabModeEig_sq]
      have hge1 : (1 : ℝ) ≤ (n₁ : ℝ) + 1 := by linarith
      have : (Real.pi / L) ^ 2 ≤ (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 := by
        gcongr; nlinarith [Real.pi_pos]
      linarith [sq_nonneg (Real.pi * ((n₂ : ℝ) + 1) / L)]
    nlinarith [slabModeEig_pos hL n₁ n₂, show (0 : ℝ) < Real.pi / L by positivity]
  have hpt_sq : ∀ᵐ t ∂(volume.restrict K),
      (transverseProj L w0 n₁ n₂ t) ^ 2 ≤
        (2 / L) ^ 2 * L ^ 2 *
          ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by
    filter_upwards [hslice_sq, hslice_w0] with t hst hsw
    have hfin2 : IsFiniteMeasure (volume.restrict (K ×ˢ K)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hw_mem2 : MemLp (fun y : ℝ × ℝ => |w0 (WithLp.toLp 2 ![t, y.1, y.2])|) 2
        (volume.restrict (K ×ˢ K)) := by
      have hm : MemLp (fun y : ℝ × ℝ => ‖w0 (WithLp.toLp 2 ![t, y.1, y.2])‖) 2
          (volume.restrict (K ×ˢ K)) := by
        rw [memLp_two_iff_integrable_sq hsw.aestronglyMeasurable.norm]
        have hst' : Integrable (fun y : ℝ × ℝ => (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2)
            (volume.restrict (K ×ˢ K)) := hst
        simpa [Real.norm_eq_abs, sq_abs] using hst'
      simpa [Real.norm_eq_abs] using hm
    have habs_le : |transverseProj L w0 n₁ n₂ t| ≤
        (2 / L) * ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
      unfold transverseProj
      calc |∫ y in K ×ˢ K, w0 (WithLp.toLp 2 ![t, y.1, y.2]) *
              sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2|
          ≤ ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2]) *
              sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2| := abs_integral_le_integral_abs
        _ ≤ ∫ y in K ×ˢ K, (2 / L) * |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
            have hpt_y : ∀ y : ℝ × ℝ,
                |w0 (WithLp.toLp 2 ![t, y.1, y.2]) * sineMode1D L n₁ y.1 *
                  sineMode1D L n₂ y.2| ≤ (2 / L) * |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
              intro y
              rw [abs_mul, abs_mul]
              have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
                Real.mul_self_sqrt (by positivity)
              calc |w0 (WithLp.toLp 2 ![t, y.1, y.2])| * |sineMode1D L n₁ y.1| *
                    |sineMode1D L n₂ y.2|
                  ≤ |w0 (WithLp.toLp 2 ![t, y.1, y.2])| * Real.sqrt (2 / L) *
                      Real.sqrt (2 / L) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (abs_sineMode1D_le n₁ y.1)
                      (abs_nonneg _)) (abs_sineMode1D_le n₂ y.2) (abs_nonneg _) (by positivity)
                _ = (2 / L) * |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
                    rw [mul_assoc, hsq, mul_comm]
            have hmeas_y : AEStronglyMeasurable
                (fun y : ℝ × ℝ => w0 (WithLp.toLp 2 ![t, y.1, y.2]) *
                  sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2) (volume.restrict (K ×ˢ K)) :=
              (hsw.aestronglyMeasurable.mul ((contDiff_sineMode1D L n₁).continuous.comp
                continuous_fst).aestronglyMeasurable).mul
                ((contDiff_sineMode1D L n₂).continuous.comp continuous_snd).aestronglyMeasurable
            refine integral_mono_ae
              (((hw_mem2.integrable one_le_two).const_mul (2 / L)).mono' hmeas_y.norm
                (Eventually.of_forall fun y => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
                  exact hpt_y y))
              ((hw_mem2.integrable one_le_two).const_mul (2 / L))
              (Eventually.of_forall hpt_y)
        _ = (2 / L) * ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])| :=
            integral_const_mul _ _
    -- Cauchy–Schwarz on `L²(K ×ˢ K)` via `abs_real_inner_le_norm`!
    let uLp : Lp ℝ 2 (volume.restrict (K ×ˢ K)) := hw_mem2.toLp _
    let vLp : Lp ℝ 2 (volume.restrict (K ×ˢ K)) :=
      (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (K ×ˢ K))).toLp _
    have hcs_raw : |inner ℝ uLp vLp| ≤ ‖uLp‖ * ‖vLp‖ := abs_real_inner_le_norm uLp vLp
    have hu_in : inner ℝ uLp vLp = ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_mem2.coeFn_toLp,
        (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (K ×ˢ K))).coeFn_toLp] with y h1 h2
      change inner ℝ (uLp y) (vLp y) = _
      rw [h1, h2]; simp
    have hu_n2 : ‖uLp‖ ^ 2 = ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_mem2.coeFn_toLp] with y h1
      change inner ℝ (uLp y) (uLp y) = _
      rw [h1]; simp [sq]
    have hv_n2 : ‖vLp‖ ^ 2 = L ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hae : (fun y : ℝ × ℝ => inner ℝ (vLp y) (vLp y)) =ᵐ[volume.restrict (K ×ˢ K)]
          fun _ => (1 : ℝ) := by
        filter_upwards
          [(memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (K ×ˢ K))).coeFn_toLp] with y h2
        rw [h2]; simp
      rw [integral_congr_ae hae, integral_const, Measure.real, Measure.restrict_apply_univ,
        hK2_vol, smul_eq_mul, mul_one]
    have hcs_sq : (∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])|) ^ 2 ≤
        L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by
      rw [hu_in] at hcs_raw
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs_raw 2
      rw [sq_abs, mul_pow, hu_n2, hv_n2] at hsq
      linarith
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [sq_abs, mul_pow] at hsq1
    calc (transverseProj L w0 n₁ n₂ t) ^ 2
        ≤ (2 / L) ^ 2 * (∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])|) ^ 2 := hsq1
      _ ≤ (2 / L) ^ 2 * (L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_sq (by positivity)
      _ = (2 / L) ^ 2 * L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by ring
  have hsub_K : Set.Ioo R₀ (R₀ + δ / 4) ⊆ K := fun t ht =>
    ⟨lt_of_le_of_lt hR₀_lo ht.1, by dsimp only [δ] at ht; linarith [ht.2]⟩
  have hint_lhs : IntegrableOn (fun t => (transverseProj L w0 n₁ n₂ t) ^ 2)
      (Set.Ioo R₀ (R₀ + δ / 4)) volume := by
    refine (hint_rhs.mono_set hsub_K).mono'
      (((transverseProj_integrableOn hw0_lp n₁ n₂).mono_set hsub_K).aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub_K le_rfl) hpt_sq] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact ht
  have hc_L2_bd : ∫ t in Set.Ioo R₀ (R₀ + δ / 4), (transverseProj L w0 n₁ n₂ t) ^ 2 ≤
      ((2 / L) * L * ‖h1ValLp L w‖) ^ 2 := by
    calc ∫ t in Set.Ioo R₀ (R₀ + δ / 4), (transverseProj L w0 n₁ n₂ t) ^ 2
        ≤ ∫ t in Set.Ioo R₀ (R₀ + δ / 4),
            (2 / L) ^ 2 * L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 :=
          integral_mono_ae hint_lhs (hint_rhs.mono_set hsub_K)
            (ae_mono (Measure.restrict_mono hsub_K le_rfl) hpt_sq)
      _ ≤ ∫ t in K, (2 / L) ^ 2 * L ^ 2 *
            ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 :=
          setIntegral_mono_set hint_rhs (Eventually.of_forall fun _ =>
            mul_nonneg (by positivity)
              (setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc)
                fun _ _ => sq_nonneg _))
            (Eventually.of_forall hsub_K)
      _ = (2 / L) ^ 2 * L ^ 2 * ∫ x in boxSetND b3 L, (w0 x) ^ 2 := by
          rw [integral_const_mul, ← integral_boxSetND_fubini_x0 hw0_sq_int]
      _ = ((2 / L) * L * ‖h1ValLp L w‖) ^ 2 := by rw [hw0_sq]; ring
  have hsub_I : Set.Ioo R₀ (R₀ + δ / 4) ⊆ Set.Ioo R₀ (L / 2) := fun t ht =>
    ⟨ht.1, by dsimp only [δ] at ht; linarith [ht.2]⟩
  have hlb_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (R₀ + δ / 4))),
      (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤ (transverseProj L w0 n₁ n₂ t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_I le_rfl) (hA_spec n₁ n₂)] with t ht hct
    rw [hct]
    have harg_ge : (3 / 4) * μ * δ ≤ μ * (L / 2 - t) := by
      have h1 : (3 / 4) * δ ≤ L / 2 - t := by dsimp only [δ] at ht ⊢; linarith [ht.2]
      nlinarith [slabModeEig_pos hL n₁ n₂]
    have hy_ge : y₀ ≤ μ * (L / 2 - t) := by
      have : y₀ ≤ (3 / 4) * μ * δ := by dsimp only [y₀]; nlinarith [hμ_ge, hδ]
      linarith
    have hsinh_ge : κ₀ * Real.exp ((3 / 4) * μ * δ) ≤ Real.sinh (μ * (L / 2 - t)) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-2 * (μ * (L / 2 - t))) ≤ Real.exp (-2 * y₀) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : κ₀ * Real.exp (μ * (L / 2 - t)) ≤
          (Real.exp (μ * (L / 2 - t)) - Real.exp (-(μ * (L / 2 - t)))) / 2 := by
        dsimp only [κ₀]
        have hfact : Real.exp (-(μ * (L / 2 - t))) =
            Real.exp (-2 * (μ * (L / 2 - t))) * Real.exp (μ * (L / 2 - t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hfact]
        nlinarith [Real.exp_pos (μ * (L / 2 - t))]
      have h3 : Real.exp ((3 / 4) * μ * δ) ≤ Real.exp (μ * (L / 2 - t)) :=
        Real.exp_le_exp.mpr harg_ge
      exact (mul_le_mul_of_nonneg_left h3 hκ₀_pos.le).trans h2
    have hsq_s := pow_le_pow_left₀ (by positivity) hsinh_ge 2
    calc (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2
        = (A n₁ n₂) ^ 2 * (κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 := by ring
      _ ≤ (A n₁ n₂) ^ 2 * (Real.sinh (μ * (L / 2 - t))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_s (sq_nonneg _)
      _ = (A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t))) ^ 2 := by
          dsimp only [μ]; ring
  have hfin_sub : IsFiniteMeasure (volume.restrict (Set.Ioo R₀ (R₀ + δ / 4))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hlb_int : (δ / 4) * (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤
      ∫ t in Set.Ioo R₀ (R₀ + δ / 4), (transverseProj L w0 n₁ n₂ t) ^ 2 := by
    have hconst := integral_mono_ae (integrable_const _) hint_lhs hlb_pt
    rw [integral_const, Measure.real, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo,
      show R₀ + δ / 4 - R₀ = δ / 4 by ring, ENNReal.toReal_ofReal (by positivity)] at hconst
    exact hconst
  have hcomb := hlb_int.trans hc_L2_bd
  have hsq_A : (|A n₁ n₂| * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤ C_A ^ 2 := by
    have hpos_f : 0 < (δ / 4) * κ₀ ^ 2 := by positivity
    have hmul : ((δ / 4) * κ₀ ^ 2) * (|A n₁ n₂| * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤
        ((δ / 4) * κ₀ ^ 2) * C_A ^ 2 := by
      have hl : ((δ / 4) * κ₀ ^ 2) * (|A n₁ n₂| * Real.exp ((3 / 4) * μ * δ)) ^ 2 =
          (δ / 4) * (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      have hr' : ((δ / 4) * κ₀ ^ 2) * C_A ^ 2 = ((2 / L) * L * ‖h1ValLp L w‖) ^ 2 := by
        dsimp only [C_A]
        have hsqd : (Real.sqrt (δ / 4)) ^ 2 = δ / 4 := Real.sq_sqrt (by positivity)
        have hne_s : Real.sqrt (δ / 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne_s, hκ₀_pos.ne']
        rw [hsqd]; ring
      linarith
    nlinarith
  have hlin_A : |A n₁ n₂| * Real.exp ((3 / 4) * μ * δ) ≤ C_A := by
    nlinarith [abs_nonneg (A n₁ n₂), Real.exp_pos ((3 / 4) * μ * δ)]
  calc |A n₁ n₂|
      = |A n₁ n₂| * Real.exp ((3 / 4) * μ * δ) * Real.exp (-(3 / 4) * μ * δ) := by
        rw [mul_assoc, ← Real.exp_add, show (3 / 4) * μ * δ + -(3 / 4) * μ * δ = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ C_A * Real.exp (-(3 / 4) * μ * δ) :=
        mul_le_mul_of_nonneg_right hlin_A (Real.exp_pos _).le

/-- The explicit constant of `slab_mode_exp_decay`:
`C_A = slabCoeffConst L R₀ · ‖h1ValLp L w‖`, `slabCoeffConst L R₀ = (2/L) · L / (√(δ/4) κ₀)`,
`κ₀ = (1 - exp(-2 · (3/4)(π/L) δ))/2`, `δ = L/2 - R₀`. -/
noncomputable def slabCoeffConst (L R₀ : ℝ) : ℝ :=
  (2 / L) * (L / (Real.sqrt ((L / 2 - R₀) / 4) *
    ((1 - Real.exp (-2 * ((3 / 4) * (Real.pi / L) * (L / 2 - R₀)))) / 2)))

/-- **L2.0.** `slab_harmonic_front_series_rep` with the coefficient bound made explicit:
`|A n₁ n₂| ≤ slabCoeffConst L R₀ · ‖h1ValLp L w‖ · exp(-(3/4) μ (L/2 - R₀))`, where
`‖h1ValLp L w‖` is the `L²(Q_L)` norm of the value component of `w`. -/
theorem slab_harmonic_front_series_rep_explicit {L R₀ : ℝ} (hL : 0 < L) (hR₀_lo : -L / 2 ≤ R₀)
    (hR₀_hi : R₀ < L / 2) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    ∃ A : ℕ → ℕ → ℝ, 0 ≤ slabCoeffConst L R₀ * ‖h1ValLp L w‖ ∧
      (∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤ slabCoeffConst L R₀ * ‖h1ValLp L w‖ *
        Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * (L / 2 - R₀))) ∧
      (∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | (R₀ + L / 2) / 2 < x 0})),
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = ∑' n₁ : ℕ, (∑' n₂ : ℕ,
            A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
              sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1)) := by
  obtain ⟨A, _, _, _, hmode, hrep, _⟩ := slab_harmonic_front_series_rep hL hR₀_lo hR₀_hi hw hharm
  obtain ⟨hC, hdec⟩ := slab_mode_exp_decay hL hR₀_lo hR₀_hi
    (fun n₁ n₂ => (hmode n₁ n₂).mono fun _ ht => ht.1)
  exact ⟨A, hC, hdec, hrep⟩

/-! ## The package for a weakly harmonic `w ∈ H¹₀(Q_L)` -/

/-- **Link 2 output.** A weakly harmonic `w ∈ H¹₀(Q_L)` on the front slab `{R₀ < x 0}` agrees a.e.
on `S₁ = Q_L ∩ {(R₀ + L/2)/2 < x 0}` with a globally smooth `U = slabExt L δ A`
(`δ = L/2 - R₀`, `C_A = slabCoeffConst L R₀ · ‖h1ValLp L w‖`) that is harmonic on
`|x 0 - L/2| < δ/2`, vanishes on the face `x 0 = L/2`, and
has `‖D^k U‖ ≤ C_A · slabSupConst L δ k` there; the last clause is the series form of the a.e.
equality, for `SlabFacePairing3D.h1AnisoBilin_patch_eq_face_integral` with the same `A`. -/
theorem exists_smooth_harmonic_slab_rep {L R₀ : ℝ} (hL : 0 < L) (hR₀_lo : -L / 2 ≤ R₀)
    (hR₀_hi : R₀ < L / 2) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    ∃ (A : ℕ → ℕ → ℝ) (C_A : ℝ), C_A = slabCoeffConst L R₀ * ‖h1ValLp L w‖ ∧ 0 ≤ C_A ∧
      (∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤
        C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * (L / 2 - R₀))) ∧
      ContDiff ℝ ∞ (slabExt L (L / 2 - R₀) A) ∧
      (∀ x : R3, |x 0 - L / 2| < (L / 2 - R₀) / 2 → Δ (slabExt L (L / 2 - R₀) A) x = 0) ∧
      (∀ (k : ℕ) (x : R3), |x 0 - L / 2| < (L / 2 - R₀) / 2 →
        ‖iteratedFDeriv ℝ k (slabExt L (L / 2 - R₀) A) x‖ ≤
          C_A * slabSupConst L (L / 2 - R₀) k) ∧
      (∀ x : R3, x 0 = L / 2 → slabExt L (L / 2 - R₀) A x = 0) ∧
      (∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | (R₀ + L / 2) / 2 < x 0})),
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = slabExt L (L / 2 - R₀) A x) ∧
      (∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | (R₀ + L / 2) / 2 < x 0})),
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = ∑' n₁ : ℕ, (∑' n₂ : ℕ,
            A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
              sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1)) := by
  obtain ⟨A, hC, hA, hrep⟩ :=
    slab_harmonic_front_series_rep_explicit hL hR₀_lo hR₀_hi hw hharm
  have hδ : 0 < L / 2 - R₀ := by linarith
  refine ⟨A, _, rfl, hC, hA, contDiff_slabExt hL hδ hA,
    fun x hx => laplacian_slabExt_eq_zero hL hδ hA hx,
    fun k x hx => norm_iteratedFDeriv_slabExt_le hL hδ hA k hx,
    fun x hx => slabExt_face A hx, ?_, hrep⟩
  have hS₁_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | (R₀ + L / 2) / 2 < x 0}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  filter_upwards [hrep, ae_restrict_mem hS₁_meas] with x hx hxS
  rw [hx]
  have h0 := hxS.1 0
  rw [show ⟪b3 0, x⟫ = x 0 by simp [b3, EuclideanSpace.inner_single_left]] at h0
  have hlt : (R₀ + L / 2) / 2 < x 0 := hxS.2
  have hx0 : |x 0 - L / 2| ≤ (L / 2 - R₀) / 2 := by
    rw [abs_sub_comm, abs_of_nonneg (by linarith [h0.2])]; linarith
  exact (slabExt_eq_slabSeries hL hδ hA hx0).symm

end MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D
