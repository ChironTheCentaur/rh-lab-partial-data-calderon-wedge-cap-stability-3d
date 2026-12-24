/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
public import MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D

/-!
# End-to-End Rough `C^{1,α}` 3D Calderón Uniqueness & Log-Stability from Weak `H¹` DtN Data (AH55)

Proves genuine rough 3D Calderón uniqueness and explicit closed-form logarithmic stability for
`C^{1,α}` conductivities (`1 / 2 < α ≤ 1`, strictly rougher than `C²`) **directly** from the
non-vacuous Hilbert-space weak conormal Dirichlet-to-Neumann pairing `HasEqualWeakH1AnisoDtN` /
`weakIsoDtNPairingC` on `H¹(Q_L)` — with **zero** second derivatives on `γ₁, γ₂`, **zero**
`hdata` scattering-transform assumption, **zero** `hstab_moll` black-box stability hypothesis, and
**zero** `ContDiff ℝ 2 u` assumption on Dirichlet solutions.

## Architecture
1. **Section 1 (Even-Mollifier `O(h^{1+α})` Approximation & `C^{1,α}` Liouville Bounds):**
   - `polyMollifier1D_neg`, `polyMollifier3D_neg`, and `abs_mollify3D_sub_le_C1_alpha` proving
     second-order `|γ_h(x) - γ(x)| ≤ (2^α / 2) L₁ (√3 h)^{1+α}` from evenness of the polynomial
     mollifier plus the 1D mean value theorem.
   - `mollify3D_eq_one_outside`, `tsupport_mollify3D_sub_one_subset`, `abs_fderiv_mollify3D_le_C1`,
     and `norm_liouvillePotentialReal_mollify3D_le_C1_alpha` (`‖q_h‖_∞ = O(h^{α-1})`).
2. **Section 2 (Weighted `ℓ²(ℤ³)` Rough CGO Contraction & Weak `H¹₀` Residual Convergence):**
   - `box_ibp_C1_3D`, `box_ibp_C1_vec_3D`, `torusMulBoundedCLM`.
   - Solves the exact divergence-form rough CGO fixed-point equation on `l2Zd 3` with weight
     `ω_n = √(s² + ‖κ_n‖²)` at mollification scale `h = s⁻¹` using the uniform multipliers
     `h1Zeta_div_norm_faddeevSignedEig3D_le` and `h1Zeta_div_form_faddeevSignedEig3D_le`, proving
     contraction norm `O(s^{-α}) ≤ 1 / 2` and solution norm `‖w*‖_{ℓ²} = O(s^{1-α})`.
   - Proves `rough_cgo_fin_quasimode_exists_3D`: finite-Fourier truncations `u_F = γ_h^{-1/2} v_F`
     converge to their exact weak `γ`-harmonic `H¹(Q_L)` Dirichlet lifts via `H10Box3_closed_prop`,
     with `F`-independent `L²` / `H¹` remainder and trace bounds.
3. **Section 3 (Weak `H¹` DtN-to-Distributional-Fourier Perturbation):**
   - `distLiouvilleFourier3D` (requiring only `ContDiff ℝ 1 γ`), exact IBP match on `C²` mollified
     conductivities, `O((1 + ‖ζ‖) h^α)` approximation, and `rough_weak_dtn_to_dist_fourier_3D` with
     `O((1 + ‖ζ‖²) s^{1 - 2α})` remainder (`1 - 2α < 0` for all `α > 1/2`).
4. **Section 4 (`C¹` Plancherel Energy Identity, Rough `C^{1,α}` Uniqueness & Log-Stability):**
   - `dist_liouville_plancherel_energy_identity_C1`, `rough_c1_alpha_calderon_uniqueness_3D_H1`,
     `rough_c1_alpha_calderon_log_stability_3D_H1`, and `rough_calderon_end_to_end_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D

open MeasureTheory Filter Topology Real Matrix Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal Matrix ComplexConjugate FourierTransform
open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitAnisotropicCalderonStability3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3

/-! ## Section 1: Even-Mollifier `O(h^{1+α})` Approximation & `C^{1,α}` Liouville Bounds -/

section EvenMollifierAndC1AlphaBounds

/-- Evenness of the 1D polynomial mollifier `polyMollifier1D`. -/
theorem polyMollifier1D_neg (t : ℝ) : polyMollifier1D (-t) = polyMollifier1D t := by
  unfold polyMollifier1D
  simp only [abs_neg, neg_sq]

/-- Evenness of the 3D tensor polynomial mollifier `polyMollifier3D h`. -/
theorem polyMollifier3D_neg (h : ℝ) (y : R3) : polyMollifier3D h (-y) = polyMollifier3D h y := by
  unfold polyMollifier3D
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  have hneg : (-y) j = -(y j) := rfl
  rw [hneg, neg_div, polyMollifier1D_neg]

/-- **Second-Order Even-Mollifier Approximation for `C^{1,α}` Functions:**
For any `C¹` function `γ : ℝ³ → ℝ` with `α`-Hölder gradient (`‖Dγ(x) - Dγ(y)‖ ≤ L₁ ‖x - y‖^α`),
evenness of `polyMollifier3D h` cancels the first-order Taylor term and gives
`|mollify3D h γ x - γ x| ≤ (2 ^ α / 2) * L₁ * (√3 * h) ^ (1 + α)`. -/
theorem abs_mollify3D_sub_le_C1_alpha {h α L₁ C_γ : ℝ}
    (hh : 0 < h) (hα : 0 < α) (hL₁ : 0 ≤ L₁) (_hCγ : 0 ≤ C_γ) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ)
    (hgrad_hol : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) (x : R3) :
    |mollify3D h γ x - γ x| ≤ (2 ^ α / 2) * L₁ * (Real.sqrt 3 * h) ^ (1 + α) := by
  have hphi := integrable_polyMollifier3D hh
  have h1 := integral_polyMollifier3D_eq_one hh
  have hmeas_sub : AEStronglyMeasurable (fun y : R3 => γ (x - y)) volume :=
    (hγ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hmeas_add : AEStronglyMeasurable (fun y : R3 => γ (x + y)) volume :=
    (hγ.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable
  have hint_sub : Integrable (fun y : R3 => polyMollifier3D h y * γ (x - y)) volume := by
    refine (hphi.mul_const C_γ).mono' (hphi.aestronglyMeasurable.mul hmeas_sub)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
    exact mul_le_mul_of_nonneg_left (hγ_bd (x - y)) (polyMollifier3D_nonneg hh y)
  have hint_add : Integrable (fun y : R3 => polyMollifier3D h y * γ (x + y)) volume := by
    refine (hphi.mul_const C_γ).mono' (hphi.aestronglyMeasurable.mul hmeas_add)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
    exact mul_le_mul_of_nonneg_left (hγ_bd (x + y)) (polyMollifier3D_nonneg hh y)
  have hsymm : mollify3D h γ x = ∫ y : R3, polyMollifier3D h y * γ (x + y) := by
    unfold mollify3D
    rw [← integral_neg_eq_self (fun y : R3 => polyMollifier3D h y * γ (x - y)) volume]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [polyMollifier3D_neg, sub_neg_eq_add]
  have havg : mollify3D h γ x - γ x =
      ∫ y : R3, polyMollifier3D h y * ((γ (x + y) + γ (x - y) - 2 * γ x) / 2) := by
    have hγx : γ x = ∫ y : R3, polyMollifier3D h y * γ x := by
      rw [integral_mul_const, h1, one_mul]
    have h2m : 2 * (mollify3D h γ x - γ x) =
        ((∫ y : R3, polyMollifier3D h y * γ (x + y)) +
          (∫ y : R3, polyMollifier3D h y * γ (x - y))) -
          ∫ y : R3, polyMollifier3D h y * (2 * γ x) := by
      rw [← hsymm, show (∫ y : R3, polyMollifier3D h y * γ (x - y)) = mollify3D h γ x from rfl,
        integral_mul_const, h1]; ring
    have hint_comb : Integrable (fun y : R3 =>
        polyMollifier3D h y * γ (x + y) + polyMollifier3D h y * γ (x - y)) volume :=
      hint_add.add hint_sub
    rw [← integral_add hint_add hint_sub,
      ← integral_sub hint_comb (hphi.mul_const (2 * γ x))] at h2m
    have hdiv : mollify3D h γ x - γ x =
        (1 / 2 : ℝ) * ∫ y : R3,
          ((polyMollifier3D h y * γ (x + y) + polyMollifier3D h y * γ (x - y)) -
            polyMollifier3D h y * (2 * γ x)) := by linarith
    rw [hdiv, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  have hpt : ∀ y : R3,
      |(γ (x + y) + γ (x - y) - 2 * γ x) / 2| ≤ (2 ^ α / 2) * L₁ * ‖y‖ ^ (1 + α) := fun y => by
    let g : ℝ → ℝ := fun t => γ (x + t • y) + γ (x - t • y)
    let g' : ℝ → ℝ := fun t => fderiv ℝ γ (x + t • y) y - fderiv ℝ γ (x - t • y) y
    have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t => by
      have hp : HasDerivAt (fun s : ℝ => x + s • y) y t := by
        simpa using ((hasDerivAt_id t).smul_const y).const_add x
      have hm : HasDerivAt (fun s : ℝ => x - s • y) (-y) t := by
        have h1 : HasDerivAt (fun s : ℝ => x + s • (-y)) (-y) t := by
          simpa using ((hasDerivAt_id t).smul_const (-y)).const_add x
        refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [smul_neg, sub_eq_add_neg]
      have h1 := ((hγ.differentiable one_ne_zero (x + t • y)).hasFDerivAt).comp_hasDerivAt t hp
      have h2 := ((hγ.differentiable one_ne_zero (x - t • y)).hasFDerivAt).comp_hasDerivAt t hm
      refine (h1.add h2).congr_deriv ?_
      dsimp only [g']
      rw [map_neg, ← sub_eq_add_neg]
    have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
      fun t _ => (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one hg_cont
      (fun t _ => hderiv t)
    have hdiff : γ (x + y) + γ (x - y) - 2 * γ x = g' c := by
      have h1 : g 1 = γ (x + y) + γ (x - y) := by simp [g]
      have h0 : g 0 = 2 * γ x := by simp [g]; ring
      rw [h1, h0] at hslope; linarith
    have hgc_le : |g' c| ≤ L₁ * (2 * ‖y‖) ^ α * ‖y‖ := by
      have hsub_ev : g' c = (fderiv ℝ γ (x + c • y) - fderiv ℝ γ (x - c • y)) y := rfl
      rw [hsub_ev]
      have h1 : |(fderiv ℝ γ (x + c • y) - fderiv ℝ γ (x - c • y)) y| ≤
          ‖fderiv ℝ γ (x + c • y) - fderiv ℝ γ (x - c • y)‖ * ‖y‖ := by
        rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ y
      have h2 := hgrad_hol (x + c • y) (x - c • y)
      have hdist : ‖(x + c • y) - (x - c • y)‖ ≤ 2 * ‖y‖ := by
        have heq : (x + c • y) - (x - c • y) = (2 * c) • y := by module
        rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos zero_lt_two hc.1)]
        have hc1 : 2 * c ≤ 2 := by linarith [hc.2]
        exact mul_le_mul_of_nonneg_right hc1 (norm_nonneg y)
      have h3 : L₁ * ‖(x + c • y) - (x - c • y)‖ ^ α ≤ L₁ * (2 * ‖y‖) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hdist hα.le) hL₁
      exact h1.trans (mul_le_mul_of_nonneg_right (h2.trans h3) (norm_nonneg y))
    rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_pos zero_lt_two, hdiff]
    have hpow : (2 * ‖y‖) ^ α * ‖y‖ = 2 ^ α * ‖y‖ ^ (1 + α) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg y)]
      by_cases hy0 : ‖y‖ = 0
      · rw [hy0, Real.zero_rpow hα.ne', Real.zero_rpow (by linarith : 1 + α ≠ 0)]; ring
      · have hypos : 0 < ‖y‖ := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
        rw [Real.rpow_add hypos, Real.rpow_one]; ring
    calc |g' c| / 2 ≤ (L₁ * (2 * ‖y‖) ^ α * ‖y‖) / 2 :=
          div_le_div_of_nonneg_right hgc_le zero_le_two
      _ = (2 ^ α / 2) * L₁ * ‖y‖ ^ (1 + α) := by rw [mul_assoc, hpow]; ring
  have hint_diff : Integrable
      (fun y : R3 => polyMollifier3D h y * ((γ (x + y) + γ (x - y) - 2 * γ x) / 2)) volume := by
    have heq : (fun y : R3 => polyMollifier3D h y * ((γ (x + y) + γ (x - y) - 2 * γ x) / 2)) =
        fun y => (1 / 2 : ℝ) * ((polyMollifier3D h y * γ (x + y) +
          polyMollifier3D h y * γ (x - y)) - polyMollifier3D h y * (2 * γ x)) := by
      funext y; ring
    rw [heq]
    exact ((hint_add.add hint_sub).sub (hphi.mul_const (2 * γ x))).const_mul (1 / 2)
  rw [havg]
  calc |∫ y : R3, polyMollifier3D h y * ((γ (x + y) + γ (x - y) - 2 * γ x) / 2)|
      ≤ ∫ y : R3, |polyMollifier3D h y * ((γ (x + y) + γ (x - y) - 2 * γ x) / 2)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : R3, polyMollifier3D h y * ((2 ^ α / 2) * L₁ * (Real.sqrt 3 * h) ^ (1 + α)) := by
        refine integral_mono hint_diff.norm (hphi.mul_const _) fun y => ?_
        rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh y)]
        by_cases hgt : Real.sqrt 3 * h < ‖y‖
        · rw [polyMollifier3D_eq_zero_of_norm_gt hh hgt, zero_mul, zero_mul]
        · push Not at hgt
          have hrp : ‖y‖ ^ (1 + α) ≤ (Real.sqrt 3 * h) ^ (1 + α) :=
            Real.rpow_le_rpow (norm_nonneg y) hgt (by linarith)
          exact mul_le_mul_of_nonneg_left
            ((hpt y).trans (mul_le_mul_of_nonneg_left hrp (by positivity)))
            (polyMollifier3D_nonneg hh y)
    _ = (2 ^ α / 2) * L₁ * (Real.sqrt 3 * h) ^ (1 + α) := by
        rw [integral_mul_const, h1, one_mul]

/-- Support expansion for `mollify3D h γ`: if `γ = 1` outside `closedBall 0 R`, then
`mollify3D h γ x = 1` whenever `R + √3 * h < ‖x‖`. -/
theorem mollify3D_eq_one_outside {X : Set R3} {R h : ℝ} (hh : 0 < h)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {γ : R3 → ℝ}
    (hsupp : tsupport (fun z => γ z - 1) ⊆ X) {x : R3} (hx : R + Real.sqrt 3 * h < ‖x‖) :
    mollify3D h γ x = 1 := by
  unfold mollify3D
  have hcongr : (fun y : R3 => polyMollifier3D h y * γ (x - y)) =
      fun y : R3 => polyMollifier3D h y := by
    funext y
    by_cases hgt : Real.sqrt 3 * h < ‖y‖
    · rw [polyMollifier3D_eq_zero_of_norm_gt hh hgt, zero_mul]
    · push Not at hgt
      have hxy : R < ‖x - y‖ := by
        have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
          calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
            _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
        linarith
      have hnot : x - y ∉ tsupport (fun z => γ z - 1) := fun hm => by
        have hb := hXsub (hsupp hm)
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        linarith
      have h0 : γ (x - y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) hnot
      have h1 : γ (x - y) = 1 := by linarith
      rw [h1, mul_one]
  rw [hcongr, integral_polyMollifier3D_eq_one hh]

/-- Topological support bound for `mollify3D h γ - 1`. -/
theorem tsupport_mollify3D_sub_one_subset {X : Set R3} {R h : ℝ} (hh : 0 < h)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) {γ : R3 → ℝ}
    (hsupp : tsupport (fun z => γ z - 1) ⊆ X) :
    tsupport (fun z => mollify3D h γ z - 1) ⊆ Metric.closedBall (0 : R3) (R + Real.sqrt 3 * h) := by
  refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hgt
  push Not at hgt
  exact hx (sub_eq_zero.mpr (mollify3D_eq_one_outside hh hXsub hsupp hgt))

/-- Uniform `h`-independent `C¹` gradient bound on `mollify3D h γ` along coordinate axes `b3 j`. -/
theorem abs_fderiv_mollify3D_le_C1 {h C_γ M₁ : ℝ} (hh : 0 < h) (hCγ : 0 ≤ C_γ) (hM₁ : 0 ≤ M₁)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁) (j : Fin 3) (x : R3) :
    |fderiv ℝ (mollify3D h γ) x (b3 j)| ≤ M₁ := by
  rw [fderiv_mollify3D_comm_C1 hh hCγ hM₁ hγ hγ_bd hgrad_bd j x]
  have hf_cont : Continuous (fun z : R3 => fderiv ℝ γ z (b3 j)) :=
    (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hγ.continuous_fderiv one_ne_zero)
  have hf_bnd : ∀ z : R3, -M₁ ≤ fderiv ℝ γ z (b3 j) ∧ fderiv ℝ γ z (b3 j) ≤ M₁ := fun z => by
    have habs : |fderiv ℝ γ z (b3 j)| ≤ M₁ := by
      calc |fderiv ℝ γ z (b3 j)| = ‖fderiv ℝ γ z (b3 j)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ z‖ * ‖b3 j‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ γ z‖ := by rw [b3.orthonormal.1 j, mul_one]
        _ ≤ M₁ := hgrad_bd z
    exact abs_le.mp habs
  exact abs_le.mpr (mollify3D_bounds hh hf_cont.aestronglyMeasurable hf_bnd x)

/-- Uniform `h`-independent directional derivative bound on `mollify3D h γ` along ANY unit vector
`v : R3` (`‖v‖ = 1`): `|fderiv ℝ (mollify3D h γ) x v| ≤ √3 * M₁`. -/
theorem abs_fderiv_mollify3D_unit_le_C1 {h C_γ M₁ : ℝ} (hh : 0 < h) (hCγ : 0 ≤ C_γ) (hM₁ : 0 ≤ M₁)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_bd : ∀ z : R3, |γ z| ≤ C_γ)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁) {v : R3} (hv : ‖v‖ = 1) (x : R3) :
    |fderiv ℝ (mollify3D h γ) x v| ≤ Real.sqrt 3 * M₁ := by
  have hexp : v = ∑ j : Fin 3, ⟪b3 j, v⟫ • b3 j := by
    have h := (b3.sum_repr' v).symm
    simpa [b3.repr_apply_apply] using h
  have hval : fderiv ℝ (mollify3D h γ) x v =
      ∑ j : Fin 3, ⟪b3 j, v⟫ * fderiv ℝ (mollify3D h γ) x (b3 j) := by
    conv_lhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  rw [hval]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun j : Fin 3 => |⟪b3 j, v⟫|) (fun j : Fin 3 => |fderiv ℝ (mollify3D h γ) x (b3 j)|)
  have h1 : |∑ j : Fin 3, ⟪b3 j, v⟫ * fderiv ℝ (mollify3D h γ) x (b3 j)| ≤
      ∑ j : Fin 3, |⟪b3 j, v⟫| * |fderiv ℝ (mollify3D h γ) x (b3 j)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
  have hv_sq : ∑ j : Fin 3, |⟪b3 j, v⟫| ^ 2 = 1 := by
    have h := b3.repr.norm_map v
    rw [hv] at h
    have hsq : ‖b3.repr v‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [b3.repr_apply_apply, Real.norm_eq_abs] using hsq
  have hm_sq : ∑ j : Fin 3, |fderiv ℝ (mollify3D h γ) x (b3 j)| ^ 2 ≤ 3 * M₁ ^ 2 := by
    calc ∑ j : Fin 3, |fderiv ℝ (mollify3D h γ) x (b3 j)| ^ 2
        ≤ ∑ _j : Fin 3, M₁ ^ 2 := Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (abs_nonneg _)
            (abs_fderiv_mollify3D_le_C1 hh hCγ hM₁ hγ hγ_bd hgrad_bd j x) 2
      _ = 3 * M₁ ^ 2 := by simp
  calc |∑ j : Fin 3, ⟪b3 j, v⟫ * fderiv ℝ (mollify3D h γ) x (b3 j)|
      ≤ Real.sqrt (∑ j : Fin 3, |⟪b3 j, v⟫| ^ 2) *
          Real.sqrt (∑ j : Fin 3, |fderiv ℝ (mollify3D h γ) x (b3 j)| ^ 2) := h1.trans hcs
    _ = Real.sqrt (∑ j : Fin 3, |fderiv ℝ (mollify3D h γ) x (b3 j)| ^ 2) := by
        rw [hv_sq, Real.sqrt_one, one_mul]
    _ ≤ Real.sqrt (3 * M₁ ^ 2) := Real.sqrt_le_sqrt hm_sq
    _ = Real.sqrt 3 * M₁ := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM₁]

/-- **Sharp `C^{1,α}` Liouville Potential Bound on `mollify3D h γ` (`O(h^{α - 1})`):**
For any `C^{1,α}` conductivity `γ` (`0 < α ≤ 1`, `c_min ≤ γ ≤ C_max`) and `0 < h ≤ 1`:
`‖liouvillePotentialReal (mollify3D h γ) x‖ ≤ C_q * h ^ (α - 1)`. -/
theorem norm_liouvillePotentialReal_mollify3D_le_C1_alpha {h α L₁ c_min C_max M₁ : ℝ}
    (hh : 0 < h) (hh1 : h ≤ 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hL₁ : 0 ≤ L₁) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ z : R3, c_min ≤ γ z ∧ γ z ≤ C_max)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁)
    (hgrad_hol : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) (x : R3) :
    ‖liouvillePotentialReal (mollify3D h γ) x‖ ≤
      ((105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)) *
        h ^ (α - 1) := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_abs : ∀ z : R3, |γ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  have hsp := unrestricted_C1_alpha_grad_split hh hα hL₁ hC_pos.le hM₁ hγ hγ_abs hgrad_bd hgrad_hol
  have hm_bnd : ∀ z : R3, c_min ≤ mollify3D h γ z ∧ mollify3D h γ z ≤ C_max :=
    fun z => mollify3D_bounds hh hγ.continuous.aestronglyMeasurable hbnd z
  have hm_pos : ∀ z : R3, 0 < mollify3D h γ z := fun z => lt_of_lt_of_le hc_min (hm_bnd z).1
  rw [liouvillePotentialReal_eq_sum_derivs hsp.1 hm_pos x, Complex.norm_real, Real.norm_eq_abs]
  have h1_le : (1 : ℝ) ≤ h ^ (α - 1) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hh hh1 (by linarith)
  have hterm : ∀ j : Fin 3,
      |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) / (2 * mollify3D h γ x) -
          (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| ≤
        ((35 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + M₁ ^ 2 / (4 * c_min ^ 2)) *
          h ^ (α - 1) := fun j => by
    have hg_ge : c_min ≤ mollify3D h γ x := (hm_bnd x).1
    have hd1 := abs_fderiv_mollify3D_le_C1 hh hC_pos.le hM₁ hγ hγ_abs hgrad_bd j x
    have hd2 := hsp.2.2 j x
    have ht1 : |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
        (2 * mollify3D h γ x)| ≤
        (35 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α * h ^ (α - 1) := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hm_pos x))]
      calc |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j)| / (2 * mollify3D h γ x)
          ≤ ((35 / 16 : ℝ) * L₁ * (Real.sqrt 3) ^ α * h ^ (α - 1)) / (2 * c_min) :=
            div_le_div₀ (by positivity) hd2 (by positivity) (by linarith)
        _ = (35 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α * h ^ (α - 1) := by ring
    have ht2 : |(fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| ≤
        (M₁ ^ 2 / (4 * c_min ^ 2)) * h ^ (α - 1) := by
      rw [abs_div, abs_of_nonneg (sq_nonneg _),
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (sq_pos_of_pos (hm_pos x)))]
      have hd1_sq : (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 ≤ M₁ ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
      have hden_le : 4 * c_min ^ 2 ≤ 4 * mollify3D h γ x ^ 2 := by
        have := pow_le_pow_left₀ hc_min.le hg_ge 2; linarith
      calc (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)
          ≤ M₁ ^ 2 / (4 * c_min ^ 2) := div_le_div₀ (by positivity) hd1_sq (by positivity) hden_le
        _ ≤ (M₁ ^ 2 / (4 * c_min ^ 2)) * h ^ (α - 1) :=
            le_mul_of_one_le_right (by positivity) h1_le
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  calc |∑ j : Fin 3, (fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
          (2 * mollify3D h γ x) -
          (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2))|
      ≤ ∑ j : Fin 3, |fderiv ℝ (fun u => fderiv ℝ (mollify3D h γ) u (b3 j)) x (b3 j) /
          (2 * mollify3D h γ x) -
          (fderiv ℝ (mollify3D h γ) x (b3 j)) ^ 2 / (4 * mollify3D h γ x ^ 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin 3, (((35 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α +
          M₁ ^ 2 / (4 * c_min ^ 2)) * h ^ (α - 1)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = ((105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)) *
          h ^ (α - 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

end EvenMollifierAndC1AlphaBounds

/-! ## Section 2: `C¹` Box IBP, Weighted `ℓ²(ℤ³)` Rough CGO Contraction & Weak `H¹₀` Convergence -/

section WeightedRoughCGO3D

/-- Complex 1D integration by parts on `boxSetND b3 L` for `C¹` functions `u, v : R3 → ℂ`
when `v` vanishes on `∂(boxSetND b3 L)`. -/
theorem box_ibp_C1_3D {L : ℝ} (hL : 0 < L) (j : Fin 3) {u v : R3 → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hv_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      v (boxPoint b3 k (L / 2) y) = 0 ∧ v (boxPoint b3 k (-L / 2) y) = 0) :
    ∫ x in boxSetND b3 L, u x * dirDeriv b3 j v x =
      -∫ x in boxSetND b3 L, dirDeriv b3 j u x * v x := by
  have hdu_c : Continuous (dirDeriv b3 j u) :=
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu.continuous_fderiv one_ne_zero)
  have hdv_c : Continuous (dirDeriv b3 j v) :=
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hv.continuous_fderiv one_ne_zero)
  have hcont : Continuous (fun x : R3 => u x * dirDeriv b3 j v x + dirDeriv b3 j u x * v x) :=
    (hu.continuous.mul hdv_c).add (hdu_c.mul hv.continuous)
  have hzero : ∫ x in boxSetND b3 L, (u x * dirDeriv b3 j v x + dirDeriv b3 j u x * v x) = 0 := by
    rw [integral_boxSetND_eq_iterated b3 hL j hcont]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    let F : ℝ → ℂ := fun t => u (boxPoint b3 j t y) * v (boxPoint b3 j t y)
    let F' : ℝ → ℂ := fun t =>
      u (boxPoint b3 j t y) * dirDeriv b3 j v (boxPoint b3 j t y) +
        dirDeriv b3 j u (boxPoint b3 j t y) * v (boxPoint b3 j t y)
    have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2), HasDerivAt F (F' t) t := fun t _ => by
      have hu_d : HasDerivAt (fun s : ℝ => u (boxPoint b3 j s y))
          (dirDeriv b3 j u (boxPoint b3 j t y)) t :=
        (hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_boxPoint b3 j y t)
      have hv_d : HasDerivAt (fun s : ℝ => v (boxPoint b3 j s y))
          (dirDeriv b3 j v (boxPoint b3 j t y)) t :=
        (hv.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_boxPoint b3 j y t)
      exact (hu_d.mul hv_d).congr_deriv (by dsimp only [F']; ring)
    have hF'_cont : Continuous F' := by
      have hbp : Continuous (fun t : ℝ => boxPoint b3 j t y) := by
        have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
          funext fun t => boxPoint_eq_add_smul b3 j t y
        rw [hfun]; fun_prop
      exact hcont.comp hbp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hF'_cont.intervalIntegrable _ _)
    obtain ⟨hp, hn⟩ := hv_bdry j y hy
    simpa [F, F', hp, hn] using hftc
  have hi1 : IntegrableOn (fun x => u x * dirDeriv b3 j v x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (hu.continuous.mul hdv_c)
  have hi2 : IntegrableOn (fun x => dirDeriv b3 j u x * v x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (hdu_c.mul hv.continuous)
  rw [integral_add hi1 hi2] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- Directional integration by parts on `boxSetND b3 L` along an arbitrary vector `w : R3`
for `C¹` complex functions `u, v` with `v|_{∂Q_L} = 0`. -/
theorem box_ibp_C1_vec_3D {L : ℝ} (hL : 0 < L) (w : R3) {u v : R3 → ℂ}
    (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hv_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      v (boxPoint b3 k (L / 2) y) = 0 ∧ v (boxPoint b3 k (-L / 2) y) = 0) :
    ∫ x in boxSetND b3 L, u x * fderiv ℝ v x w =
      -∫ x in boxSetND b3 L, fderiv ℝ u x w * v x := by
  have hexp : w = ∑ j : Fin 3, ⟪b3 j, w⟫ • b3 j := by
    have h := (b3.sum_repr' w).symm
    simpa [b3.repr_apply_apply] using h
  have hdu_c : ∀ j : Fin 3, Continuous (dirDeriv b3 j u) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hu.continuous_fderiv one_ne_zero)
  have hdv_c : ∀ j : Fin 3, Continuous (dirDeriv b3 j v) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp (hv.continuous_fderiv one_ne_zero)
  have hl : (fun x : R3 => u x * fderiv ℝ v x w) =
      fun x => ∑ j : Fin 3, (⟪b3 j, w⟫ : ℂ) * (u x * dirDeriv b3 j v x) := by
    funext x
    conv_lhs => rw [hexp]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul]; unfold dirDeriv; ring
  have hr : (fun x : R3 => fderiv ℝ u x w * v x) =
      fun x => ∑ j : Fin 3, (⟪b3 j, w⟫ : ℂ) * (dirDeriv b3 j u x * v x) := by
    funext x
    conv_lhs => rw [hexp]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul]; unfold dirDeriv; ring
  have hi_l : ∀ j : Fin 3, IntegrableOn (fun x : R3 =>
      (⟪b3 j, w⟫ : ℂ) * (u x * dirDeriv b3 j v x)) (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b3 L (continuous_const.mul (hu.continuous.mul (hdv_c j)))
  have hi_r : ∀ j : Fin 3, IntegrableOn (fun x : R3 =>
      (⟪b3 j, w⟫ : ℂ) * (dirDeriv b3 j u x * v x)) (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b3 L (continuous_const.mul ((hdu_c j).mul hv.continuous))
  rw [hl, hr, integral_finsetSum _ (fun j _ => hi_l j), integral_finsetSum _ (fun j _ => hi_r j),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_const_mul, box_ibp_C1_3D hL j hu hv hv_bdry]; ring

lemma memLp_torusMulBounded (g : UnitAddTorus (Fin 3) → ℂ)
    (hg_meas : AEStronglyMeasurable g (torusMeasureND 3)) {C : ℝ}
    (hg_bd : ∀ τ, ‖g τ‖ ≤ C) (f : L2TorusND 3) :
    MemLp (fun τ => g τ * (f : UnitAddTorus (Fin 3) → ℂ) τ) 2 (torusMeasureND 3) := by
  refine ((Lp.memLp f).norm.const_mul C).mono' (hg_meas.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun τ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hg_bd τ) (norm_nonneg _)

/-- Bounded pointwise multiplication operator on `L2TorusND 3`. -/
noncomputable def torusMulBoundedCLM (g : UnitAddTorus (Fin 3) → ℂ)
    (hg_meas : AEStronglyMeasurable g (torusMeasureND 3)) {C : ℝ} (hC : 0 ≤ C)
    (hg_bd : ∀ τ, ‖g τ‖ ≤ C) : L2TorusND 3 →L[ℂ] L2TorusND 3 :=
  LinearMap.mkContinuous
    { toFun := fun f => (memLp_torusMulBounded g hg_meas hg_bd f).toLp _
      map_add' := fun f₁ f₂ => by
        apply Lp.ext
        filter_upwards [(memLp_torusMulBounded g hg_meas hg_bd (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_torusMulBounded g hg_meas hg_bd f₁).toLp _)
            ((memLp_torusMulBounded g hg_meas hg_bd f₂).toLp _),
          (memLp_torusMulBounded g hg_meas hg_bd f₁).coeFn_toLp,
          (memLp_torusMulBounded g hg_meas hg_bd f₂).coeFn_toLp, Lp.coeFn_add f₁ f₂] with
          τ h1 h2 h3 h4 h5
        simp only [Pi.add_apply] at h2 h5 ⊢
        rw [h1, h2, h3, h4, h5, mul_add]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(memLp_torusMulBounded g hg_meas hg_bd (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_torusMulBounded g hg_meas hg_bd f).toLp _),
          (memLp_torusMulBounded g hg_meas hg_bd f).coeFn_toLp, Lp.coeFn_smul c f] with
          τ h1 h2 h3 h4
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h2 h4 ⊢
        rw [h1, h2, h3, h4]; ring }
    C
    fun f => by
      have h1 : ‖(memLp_torusMulBounded g hg_meas hg_bd f).toLp _‖ ≤ ‖(C : ℂ) • f‖ := by
        rw [Lp.norm_def, Lp.norm_def]
        have he : eLpNorm ((memLp_torusMulBounded g hg_meas hg_bd f).toLp _) 2
            (torusMeasureND 3) ≤ eLpNorm ((C : ℂ) • f) 2 (torusMeasureND 3) := by
          refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
          filter_upwards [(memLp_torusMulBounded g hg_meas hg_bd f).coeFn_toLp,
            Lp.coeFn_smul (C : ℂ) f] with τ h1 h2
          simp only [Pi.smul_apply, smul_eq_mul] at h2
          rw [h1, h2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
          exact mul_le_mul_of_nonneg_right (hg_bd τ) (norm_nonneg _)
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top ((C : ℂ) • f)) he
      have hsmul : ‖(C : ℂ) • f‖ = C * ‖f‖ := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hC]
      exact h1.trans_eq hsmul

theorem norm_torusMulBoundedCLM_le (g : UnitAddTorus (Fin 3) → ℂ)
    (hg_meas : AEStronglyMeasurable g (torusMeasureND 3)) {C : ℝ} (hC : 0 ≤ C)
    (hg_bd : ∀ τ, ‖g τ‖ ≤ C) :
    ‖torusMulBoundedCLM g hg_meas hC hg_bd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

theorem torusMulBoundedCLM_coeFn (g : UnitAddTorus (Fin 3) → ℂ)
    (hg_meas : AEStronglyMeasurable g (torusMeasureND 3)) {C : ℝ} (hC : 0 ≤ C)
    (hg_bd : ∀ τ, ‖g τ‖ ≤ C) (f : L2TorusND 3) :
    (torusMulBoundedCLM g hg_meas hC hg_bd f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => g τ * (f : UnitAddTorus (Fin 3) → ℂ) τ := by
  unfold torusMulBoundedCLM
  dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact (memLp_torusMulBounded g hg_meas hg_bd f).coeFn_toLp

/-- Complex conjugate of a `ComplexVec 3`: `⟨ζ.re, -ζ.im⟩`. -/
def conjCVec3D (ζ : ComplexVec 3) : ComplexVec 3 :=
  ⟨ζ.re, -ζ.im⟩

lemma evalRND_conjCVec3D (ζ : ComplexVec 3) (x : R3) :
    evalRND (conjCVec3D ζ) x = conj (evalRND ζ x) := by
  unfold evalRND conjCVec3D
  rw [inner_neg_left]
  apply Complex.ext <;> simp

/-- `H¹_s` frequency weight `ω_n = √(s² + ‖κ_n‖²)` on the enclosing `2 L`-box. -/
noncomputable def roughWeight3D (ξ : R3) (s L : ℝ) (n : Fin 3 → ℤ) : ℝ :=
  Real.sqrt (s ^ 2 + ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2)

lemma roughWeight3D_pos (ξ : R3) {s : ℝ} (hs : 0 < s) (L : ℝ) (n : Fin 3 → ℤ) :
    0 < roughWeight3D ξ s L n :=
  Real.sqrt_pos.mpr (by positivity)

lemma s_le_roughWeight3D (ξ : R3) {s : ℝ} (hs : 0 < s) (L : ℝ) (n : Fin 3 → ℤ) :
    s ≤ roughWeight3D ξ s L n := by
  unfold roughWeight3D
  conv_lhs => rw [← Real.sqrt_sq hs.le]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖shiftedFreqVec3D ξ (2 * L) n‖])

lemma abs_shiftedFreq_le_roughWeight3D (ξ : R3) (s L : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    |shiftedFreqND hd3 (2 * L) n j| ≤ roughWeight3D ξ s L n := by
  unfold roughWeight3D
  have h1 : (shiftedFreqND hd3 (2 * L) n j) ^ 2 ≤ ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 := by
    rw [norm_sq_shiftedFreqVec3D]
    exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  have h2 : |shiftedFreqND hd3 (2 * L) n j| ^ 2 ≤ s ^ 2 + ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 := by
    rw [sq_abs]; linarith [sq_nonneg s]
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (abs_nonneg _)] at h3

/-- Uniform `O(1)` bound `‖λ_n(σ)‖ / ω_n² ≤ 8` whenever `s > 0` and `β ≤ 2 * s`. -/
theorem norm_faddeevSignedEig3D_div_weight_sq_le (ξ : R3) {s L σ : ℝ}
    (hs : 0 < s) (hσ : σ ^ 2 = 1) (hβ_le : cgoBetaND ξ s ≤ 2 * s) (n : Fin 3 → ℤ) :
    ‖faddeevSignedEig3D ξ s (2 * L) σ n‖ / (roughWeight3D ξ s L n) ^ 2 ≤ 8 := by
  set R := ‖shiftedFreqVec3D ξ (2 * L) n‖
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hω_sq : (roughWeight3D ξ s L n) ^ 2 = s ^ 2 + R ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hre : |(faddeevSignedEig3D ξ s (2 * L) σ n).re| ≤ R ^ 2 + 2 * β * R := by
    rw [faddeevSignedEig3D_re]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_of_nonneg (sq_nonneg R)]) ?_)
    rw [abs_mul, abs_of_pos zero_lt_two]
    have hcs : |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ (2 * L) n⟫| ≤ β * R := by
      calc |⟪(cgoSignedVec3D ξ s σ).re, shiftedFreqVec3D ξ (2 * L) n⟫|
          ≤ ‖(cgoSignedVec3D ξ s σ).re‖ * R := abs_real_inner_le_norm _ _
        _ = β * R := by rw [norm_re_cgoSignedVec3D ξ hs σ hσ]
    linarith
  have him : |(faddeevSignedEig3D ξ s (2 * L) σ n).im| ≤ 2 * β * R := by
    have hσa : |σ| = 1 := by
      have h2 : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
      nlinarith [abs_nonneg σ]
    have h1 : |(faddeevSignedEig3D ξ s (2 * L) σ n).im| =
        2 * β * |shiftedFreqND hd3 (2 * L) n (idx2 hd3)| := by
      rw [faddeevSignedEig3D_im]
      unfold shiftedFreqND
      simp only [↓reduceIte]
      have heq : 4 * Real.pi * σ * β / (2 * L) * ((n (idx2 hd3) : ℝ) + 1 / 2) =
          σ * (2 * β * (2 * Real.pi / (2 * L) * ((n (idx2 hd3) : ℝ) + 1 / 2))) := by ring
      rw [heq, abs_mul, hσa, one_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * β)]
    rw [h1]
    have hle : |shiftedFreqND hd3 (2 * L) n (idx2 hd3)| ≤ R := by
      have hsq : |shiftedFreqND hd3 (2 * L) n (idx2 hd3)| ^ 2 ≤ R ^ 2 := by
        rw [sq_abs, norm_sq_shiftedFreqVec3D]
        exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ (idx2 hd3))
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hnorm : ‖faddeevSignedEig3D ξ s (2 * L) σ n‖ ≤ R ^ 2 + 4 * β * R := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (faddeevSignedEig3D ξ s (2 * L) σ n)
    linarith
  have hbd : R ^ 2 + 4 * β * R ≤ 8 * (s ^ 2 + R ^ 2) := by
    have h4βR : 4 * β * R ≤ 8 * s * R := by nlinarith [norm_nonneg (shiftedFreqVec3D ξ (2 * L) n)]
    have ham : 8 * s * R ≤ 8 * s ^ 2 + 2 * R ^ 2 := by nlinarith [sq_nonneg (2 * s - R)]
    nlinarith [sq_nonneg R]
  rw [hω_sq, div_le_iff₀ (by positivity : 0 < s ^ 2 + R ^ 2)]
  exact hnorm.trans hbd

/-- Explicit contraction constant for the weighted `l2Zd 3` rough CGO operator `T` at scale
`h = s⁻¹` for `C^{1,α}` conductivities (`1/2 < α ≤ 1`). -/
noncomputable def roughCgoContrConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_Dq := max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2)
  let C_Ddiv := max (12 * L) 7
  let C_q := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  let C_η := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  let C_a := Real.sqrt 3 * M₁ / (2 * c_min)
  C_Dq * C_q + 3 * (C_Ddiv + C_Dq * C_a) * C_η * (1 + 2 * Real.sqrt 2 + C_a)

/-- Explicit source amplitude constant so `‖w*‖_{ℓ²} ≤ 2 * roughCgoSrcConst3D * s ^ (1 - α)`. -/
noncomputable def roughCgoSrcConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_Dq := max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2)
  let C_Ddiv := max (12 * L) 7
  let C_q := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  let C_η := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  let C_a := Real.sqrt 3 * M₁ / (2 * c_min)
  C_Dq * C_q + 3 * (C_Ddiv + C_Dq * C_a) * C_η * (2 * Real.sqrt 2 + C_a)

lemma roughCgoContrConst3D_nonneg {L c_min M₁ L₁ α : ℝ} (hc : 0 < c_min) (hM₁ : 0 ≤ M₁)
    (hL₁ : 0 ≤ L₁) : 0 ≤ roughCgoContrConst3D L c_min M₁ L₁ α := by
  unfold roughCgoContrConst3D
  have h1 : 0 ≤ max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2) :=
    le_trans (Real.sqrt_nonneg 2) (le_max_right _ _)
  have h2 : 0 ≤ max (12 * L) 7 := le_trans (by norm_num : (0 : ℝ) ≤ 7) (le_max_right _ _)
  have h3 : 0 ≤ (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2) :=
    by positivity
  have h4 : 0 ≤ (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α) := by positivity
  have h5 : 0 ≤ Real.sqrt 3 * M₁ / (2 * c_min) := by positivity
  positivity

lemma roughCgoSrcConst3D_nonneg {L c_min M₁ L₁ α : ℝ} (hc : 0 < c_min) (hM₁ : 0 ≤ M₁)
    (hL₁ : 0 ≤ L₁) : 0 ≤ roughCgoSrcConst3D L c_min M₁ L₁ α := by
  unfold roughCgoSrcConst3D
  have h1 : 0 ≤ max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2) :=
    le_trans (Real.sqrt_nonneg 2) (le_max_right _ _)
  have h2 : 0 ≤ max (12 * L) 7 := le_trans (by norm_num : (0 : ℝ) ≤ 7) (le_max_right _ _)
  have h3 : 0 ≤ (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2) :=
    by positivity
  have h4 : 0 ≤ (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α) := by positivity
  have h5 : 0 ≤ Real.sqrt 3 * M₁ / (2 * c_min) := by positivity
  positivity

/-- Coordinatewise bound `‖evalRND (cgoSignedVec3D ξ s σ) (b j)‖ ≤ √2 * β`. -/
lemma norm_evalRND_cgoSignedVec3D_le (ξ : R3) {s : ℝ} (hs : 0 < s) (σ : ℝ) (hσ : σ ^ 2 = 1)
    (v : R3) (hv : ‖v‖ = 1) :
    ‖evalRND (cgoSignedVec3D ξ s σ) v‖ ≤ Real.sqrt 2 * cgoBetaND ξ s := by
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hσa : |σ| = 1 := by
    have h2 : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hre : |⟪(cgoSignedVec3D ξ s σ).re, v⟫| ≤ β := by
    calc |⟪(cgoSignedVec3D ξ s σ).re, v⟫|
        ≤ ‖(cgoSignedVec3D ξ s σ).re‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = β := by rw [norm_re_cgoSignedVec3D ξ hs σ hσ, hv, mul_one]
  have him : |⟪(cgoSignedVec3D ξ s σ).im, v⟫| ≤ β := by
    have hni : ‖(cgoSignedVec3D ξ s σ).im‖ = β := by
      change ‖(σ * β) • cgoFrameND hd3 ξ (idx2 hd3)‖ = _
      rw [norm_smul, Real.norm_eq_abs, (cgoFrameND hd3 ξ).orthonormal.1 _, mul_one, abs_mul,
        hσa, one_mul, abs_of_pos hβ]
    calc |⟪(cgoSignedVec3D ξ s σ).im, v⟫|
        ≤ ‖(cgoSignedVec3D ξ s σ).im‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = β := by rw [hni, hv, mul_one]
  have hsq : ‖evalRND (cgoSignedVec3D ξ s σ) v‖ ^ 2 ≤ (Real.sqrt 2 * β) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt (by norm_num)]
    unfold evalRND
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, Complex.add_im, Complex.mul_im, zero_mul, one_mul,
      sub_zero, add_zero, zero_add]
    have h1 : ⟪(cgoSignedVec3D ξ s σ).re, v⟫ ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
    have h2 : ⟪(cgoSignedVec3D ξ s σ).im, v⟫ ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
    nlinarith
  have h1 := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

/-- Directional derivative along a real basis vector commutes with complex conjugation. -/
lemma dirDeriv_conj_eq (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3) {f : R3 → ℂ}
    (hf : ContDiff ℝ 1 f) (x : R3) :
    dirDeriv b j (fun z => conj (f z)) x = conj (dirDeriv b j f x) := by
  unfold dirDeriv
  have hc : HasFDerivAt (fun z => conj (f z))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ f x)) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      (hf.differentiable one_ne_zero x).hasFDerivAt
  rw [hc.fderiv, ContinuousLinearMap.comp_apply]
  rfl

/-- Orthonormal basis invariance of bilinear directional-derivative dot products. -/
lemma sum_clm_mul_orthonormal (b₁ b₂ : OrthonormalBasis (Fin 3) ℝ R3) (T₁ T₂ : R3 →L[ℝ] ℂ) :
    ∑ j : Fin 3, T₁ (b₁ j) * T₂ (b₁ j) = ∑ k : Fin 3, T₁ (b₂ k) * T₂ (b₂ k) := by
  have hexp : ∀ j : Fin 3, b₁ j = ∑ k : Fin 3, ⟪b₂ k, b₁ j⟫ • b₂ k := fun j => by
    have h := (b₂.sum_repr' (b₁ j)).symm
    simpa [b₂.repr_apply_apply] using h
  have h1 : ∀ j : Fin 3,
      T₁ (b₁ j) * T₂ (b₁ j) =
        ∑ k : Fin 3, ∑ l : Fin 3,
          ((⟪b₂ k, b₁ j⟫ * ⟪b₂ l, b₁ j⟫ : ℝ) : ℂ) * (T₁ (b₂ k) * T₂ (b₂ l)) := fun j => by
    conv_lhs => rw [hexp j]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, Complex.real_smul, Complex.real_smul]
    push_cast; ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  have horth : ∀ l : Fin 3,
      (∑ j : Fin 3, ⟪b₂ k, b₁ j⟫ * ⟪b₂ l, b₁ j⟫) = if l = k then 1 else 0 := fun l => by
    have hi : ⟪b₁.repr (b₂ k), b₁.repr (b₂ l)⟫ = ⟪b₂ k, b₂ l⟫ :=
      b₁.repr.inner_map_map (b₂ k) (b₂ l)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hi
    simp only [dotProduct, star_trivial, b₁.repr_apply_apply] at hi
    have hcomm : ∑ j : Fin 3, ⟪b₂ k, b₁ j⟫ * ⟪b₂ l, b₁ j⟫ =
        ∑ j : Fin 3, ⟪b₁ j, b₂ l⟫ * ⟪b₁ j, b₂ k⟫ :=
      Finset.sum_congr rfl fun j _ => by
        rw [real_inner_comm (b₂ k), real_inner_comm (b₂ l), mul_comm]
    rw [hcomm, hi, (orthonormal_iff_ite.mp b₂.orthonormal) k l]
    by_cases hlk : l = k
    · subst hlk; simp
    · have hkl : k ≠ l := Ne.symm hlk; simp [hlk, hkl]
  have hterm : ∀ l : Fin 3,
      (∑ j : Fin 3, ((⟪b₂ k, b₁ j⟫ * ⟪b₂ l, b₁ j⟫ : ℝ) : ℂ) * (T₁ (b₂ k) * T₂ (b₂ l))) =
        if l = k then T₁ (b₂ k) * T₂ (b₂ k) else 0 := fun l => by
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, horth l]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Boundedness of continuous functions pulled back via `torusToBoxND b L`. -/
private lemma exists_bound_torusToBoxND (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    {g : R3 → ℂ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ τ : UnitAddTorus (Fin 3), ‖g (torusToBoxND b L τ)‖ ≤ B := by
  have hsub : Set.range (torusToBoxND b L) ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * L) := by
    rintro _ ⟨τ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖torusToBoxND b L τ‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b.repr (torusToBoxND b L τ) j‖ ^ 2 ≤ L ^ 2 := fun j => by
        have hcoord : b.repr (torusToBoxND b L τ) j =
            L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j := by
          unfold torusToBoxND; rw [LinearIsometryEquiv.apply_symm_apply]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
        have hI := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).2 j
        have habs : |(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j| ≤
            1 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hsq1 : ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) τ).1 j) ^ 2
            ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg L)).trans_eq (mul_one _)
      calc ∑ j : Fin 3, ‖b.repr (torusToBoxND b L τ) j‖ ^ 2
          ≤ ∑ _j : Fin 3, L ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * L ^ 2 := by simp
        _ = (Real.sqrt 3 * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) (Real.sqrt 3 * L)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun τ => (hB _ (hsub ⟨τ, rfl⟩)).trans (le_max_left _ _)⟩

/-- `MemLp 2` of any bounded continuous function (optionally restricted to `boxSetND b3 L`)
pulled back to `torusMeasureND 3`. -/
private lemma memLp_torus_indicator_box (ξ : R3) {L : ℝ} (hL : 0 < L) {f : R3 → ℂ}
    (hf : Continuous f) :
    MemLp (fun τ => (boxSetND b3 L).indicator
        (fun z => conj (halfPhaseND hd3 (cgoFrameND hd3 ξ) (2 * L) z) * f z)
        (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)) 2 (torusMeasureND 3) := by
  set b := cgoFrameND hd3 ξ
  have h2L : 0 < 2 * L := by positivity
  obtain ⟨B, hBnn, hB⟩ := exists_bound_torusToBoxND b h2L hf
  have hmeas : AEStronglyMeasurable (fun τ => (boxSetND b3 L).indicator
      (fun z => conj (halfPhaseND hd3 b (2 * L) z) * f z) (torusToBoxND b (2 * L) τ))
      (torusMeasureND 3) := by
    have hinner : Measurable (fun z : R3 => conj (halfPhaseND hd3 b (2 * L) z) * f z) :=
      (Complex.continuous_conj.measurable.comp (measurable_halfPhaseND hd3 b (2 * L))).mul
        hf.measurable
    exact ((hinner.indicator (measurableSet_boxSetND b3 L)).comp
      (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable
  refine MemLp.of_bound hmeas B (Eventually.of_forall fun τ => ?_)
  by_cases hm : torusToBoxND b (2 * L) τ ∈ boxSetND b3 L
  · rw [Set.indicator_of_mem hm, norm_mul, RCLike.norm_conj, norm_halfPhaseND, one_mul]
    exact hB τ
  · rw [Set.indicator_of_notMem hm, norm_zero]; exact hBnn

/-- `L2TorusND 3` inner product identity for a box-indicator function paired with a
`conj(halfPhase) * g` function. -/
private lemma inner_l2Torus_box_indicator (ξ : R3) {L : ℝ} (hL : 0 < L) {f g : R3 → ℂ}
    (hf : Continuous f) (hg : Continuous g) (gLp : L2TorusND 3)
    (hg_ae : (gLp : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => conj (halfPhaseND hd3 (cgoFrameND hd3 ξ) (2 * L)
        (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)) *
        g (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)) :
    inner ℂ ((memLp_torus_indicator_box ξ hL hf).toLp _) gLp =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b3 L, conj (f x) * g x := by
  set b := cgoFrameND hd3 ξ
  have h2L : 0 < 2 * L := by positivity
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun τ => inner ℂ (((memLp_torus_indicator_box ξ hL hf).toLp _) τ) (gLp τ)) =ᵐ[
      torusMeasureND 3]
      fun τ => (boxSetND b3 L).indicator (fun z => conj (f z) * g z)
        (torusToBoxND b (2 * L) τ) := by
    filter_upwards [(memLp_torus_indicator_box ξ hL hf).coeFn_toLp, hg_ae] with τ h1 h2
    rw [h1, h2, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) τ
    set hp := halfPhaseND hd3 b (2 * L) x
    by_cases hm : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      have hmul : hp * conj hp = 1 := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_halfPhaseND]; norm_num
      linear_combination (conj (f x) * g x) * hmul
    · simp [hm]
  rw [integral_congr_ae hae]
  have hmeas_ind : AEStronglyMeasurable
      ((boxSetND b3 L).indicator (fun z : R3 => conj (f z) * g z))
      (volume.restrict (boxSetND b (2 * L))) :=
    (((Complex.continuous_conj.comp hf).mul hg).measurable.indicator
      (measurableSet_boxSetND b3 L)).aestronglyMeasurable
  rw [integral_torusToBoxND b h2L hmeas_ind, integral_indicator (measurableSet_boxSetND b3 L),
    Measure.restrict_restrict (measurableSet_boxSetND b3 L),
    Set.inter_eq_left.mpr (boxSetND_b3_subset_rotated_2L ξ hL), Complex.real_smul,
    Complex.ofReal_inv]

/-- Exact Fourier-coefficient derivative identity for `C¹` functions vanishing on `∂(boxSetND b3 L)`
embedded into `L2TorusND 3` on the rotated enclosing box `boxSetND (cgoFrameND hd3 ξ) (2 * L)`:
`repr (1_{Q_L} conj(hp) ∂_{b j} φ) n = (I * κ_{n, j}) * repr (1_{Q_L} conj(hp) φ) n`. -/
private lemma repr_box_indicator_dirDeriv_eq (ξ : R3) {L : ℝ} (hL : 0 < L)
    {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0)
    (j : Fin 3) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_box ξ hL (by
          exact (ContinuousLinearMap.apply ℝ ℂ (cgoFrameND hd3 ξ j)).continuous.comp
            (hφ.continuous_fderiv one_ne_zero) :
            Continuous (dirDeriv (cgoFrameND hd3 ξ) j φ))).toLp _) n =
      (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ)) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          ((memLp_torus_indicator_box ξ hL hφ.continuous).toLp _) n := by
  set b := cgoFrameND hd3 ξ
  have h2L : 0 < 2 * L := by positivity
  have hdφ_c : Continuous (dirDeriv b j φ) :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  have hrep : ∀ (h : R3 → ℂ) (hh : Continuous h),
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          ((memLp_torus_indicator_box ξ hL hh).toLp _) n =
        (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
          ∫ x in boxSetND b3 L, conj (shiftedModeND hd3 b (2 * L) n x) * h x := fun h hh => by
    rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis, MeasureTheory.L2.inner_def]
    have hae : (fun τ => inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) τ)
        (((memLp_torus_indicator_box ξ hL hh).toLp _) τ)) =ᵐ[torusMeasureND 3]
        fun τ => (boxSetND b3 L).indicator
          (fun z => conj (shiftedModeND hd3 b (2 * L) n z) * h z) (torusToBoxND b (2 * L) τ) := by
      filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n,
        (memLp_torus_indicator_box ξ hL hh).coeFn_toLp] with τ hm h1
      rw [hm, h1, RCLike.inner_apply']
      set x := torusToBoxND b (2 * L) τ
      by_cases hxm : x ∈ boxSetND b3 L
      · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxm,
          shiftedModeND_torusToBoxND b h2L n τ, map_mul]
        change conj (UnitAddTorus.mFourier n τ) * (conj (halfPhaseND hd3 b (2 * L) x) * h x) =
          (conj (halfPhaseND hd3 b (2 * L) x) * conj (UnitAddTorus.mFourier n τ)) * h x
        ring
      · simp [hxm]
    change ∫ τ, inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) τ)
        (((memLp_torus_indicator_box ξ hL hh).toLp _) τ) ∂(torusMeasureND 3) = _
    rw [integral_congr_ae hae]
    have hmeas_ind : AEStronglyMeasurable
        ((boxSetND b3 L).indicator (fun z : R3 => conj (shiftedModeND hd3 b (2 * L) n z) * h z))
        (volume.restrict (boxSetND b (2 * L))) :=
      (((Complex.continuous_conj.comp (contDiff_shiftedModeND b (2 * L) n).continuous).mul
        hh).measurable.indicator (measurableSet_boxSetND b3 L)).aestronglyMeasurable
    rw [integral_torusToBoxND b h2L hmeas_ind, integral_indicator (measurableSet_boxSetND b3 L),
      Measure.restrict_restrict (measurableSet_boxSetND b3 L),
      Set.inter_eq_left.mpr (boxSetND_b3_subset_rotated_2L ξ hL), Complex.real_smul,
      Complex.ofReal_inv]
  rw [hrep (dirDeriv b j φ) hdφ_c, hrep φ hφ.continuous]
  have hmode_c1 : ContDiff ℝ 1 (fun z => conj (shiftedModeND hd3 b (2 * L) n z)) :=
    Complex.conjCLE.contDiff.comp ((contDiff_shiftedModeND b (2 * L) n).of_le (by simp))
  have hibp := box_ibp_C1_vec_3D hL (b j) hmode_c1 hφ hφ_bdry
  have hd_mode : ∀ x : R3,
      fderiv ℝ (fun z => conj (shiftedModeND hd3 b (2 * L) n z)) x (b j) =
        -(Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ)) *
          conj (shiftedModeND hd3 b (2 * L) n x) := fun x => by
    change dirDeriv b j (fun z => conj (shiftedModeND hd3 b (2 * L) n z)) x = _
    rw [dirDeriv_conj_eq b j ((contDiff_shiftedModeND b (2 * L) n).of_le (by simp)) x,
      dirDeriv_shiftedModeND b (2 * L) n j x, map_mul, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    ring
  change (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
      ∫ x in boxSetND b3 L, conj (shiftedModeND hd3 b (2 * L) n x) * fderiv ℝ φ x (b j) = _
  rw [hibp]
  have hcongr : ∫ x in boxSetND b3 L,
        fderiv ℝ (fun z => conj (shiftedModeND hd3 b (2 * L) n z)) x (b j) * φ x =
      -(Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ)) *
        ∫ x in boxSetND b3 L, conj (shiftedModeND hd3 b (2 * L) n x) * φ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hd_mode x]; ring
  rw [hcongr]; ring

/-- **Explicit `H¹(Q_L)` Trace Norm Bound for Finite-Fourier Rough CGO Waves (`C^{1,α}`):**
replaces `γ` by `γ_h = mollify3D h γ` with uniform `C¹` gradient bound `M₁` and arbitrary
finite-Fourier remainder bounds `ρ_sq`, `G_sq`. -/
theorem rough_cgo_trace_h1NormSqC_le {L c_min C_max M₁ s ρ_sq G_sq : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hs : 0 < s) (_hρ_nn : 0 ≤ ρ_sq) (_hG_nn : 0 ≤ G_sq)
    (ξ : R3) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hp : ∀ x, 0 < g x)
    (hb : ∀ x, c_min ≤ g x ∧ g x ≤ C_max)
    (hg_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ g x (b3 j)| ≤ M₁)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ρ_sq)
    (hgrad_sum : ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤ G_sq) :
    let v := cgoFinWave3D ξ s (2 * L) σ F c
    let u := fun x => (realCondSqrt g x)⁻¹ * v x
    have hsinv : ContDiff ℝ 2 (fun z => (realCondSqrt g z)⁻¹) := by
      rw [contDiff_iff_contDiffAt]; intro z
      exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hp z)).comp z
        (contDiff_realCondSqrt hg hp).contDiffAt
    h1NormSqC L (embH1C L hL u
      ((hsinv.mul ((contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp))).of_le
        (by norm_num))) ≤
      ((c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + ρ_sq)) +
        (2 / c_min) * (2 * (2 * L) ^ 3 * (4 * (cgoBetaND ξ s) ^ 2 * (1 + ρ_sq) + G_sq))) *
        Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) := by
  intro v u hsinv
  set β := cgoBetaND ξ s
  have h2L : 0 < 2 * L := by positivity
  have hv_sm : ContDiff ℝ 2 v := (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp)
  have hu_sm : ContDiff ℝ 2 u := hsinv.mul hv_sm
  rw [h1NormSqC_embH1C_eq hL (hu_sm.of_le (by norm_num))]
  have hrem : ∫ x in boxSetND b3 L, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤ (2 * L) ^ 3 * ρ_sq := by
    have hc_r : Continuous (fun x => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
      (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2
    have h1 := setIntegral_boxSetND_b3_le_torus ξ hL hc_r (fun _ => sq_nonneg _)
    have h2 : ∫ τ, ‖cgoFinRem3D ξ (2 * L) F c (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)‖ ^ 2
        ∂(torusMeasureND 3) = ∑ n ∈ F, ‖c n‖ ^ 2 :=
      integral_norm_sq_finSum_shiftedMode_torus (cgoFrameND hd3 ξ) h2L F c
    exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left hc_sum (by positivity))
  have hdv := cgo_fin_wave_grad_L2_le_3D ξ hL hs hσ F c hc_sum hgrad_sum
  have hsq2 : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := fun a b => by
    nlinarith [sq_nonneg (a - b)]
  have hv_L2 : ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 ≤
      2 * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (1 + ρ_sq) := by
    have hv_pt : ∀ x ∈ boxSetND b3 L,
        ‖v x‖ ^ 2 ≤ 2 * Real.exp (Real.sqrt 3 * L * β) *
          (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) := fun x hx => by
      dsimp only [v, cgoFinWave3D]
      rw [norm_mul, mul_pow]
      have hw : ‖cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) := by
        have h1 := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
        calc _ ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1ψ : ‖1 + cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤
          2 * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) := by
        have h1 := norm_add_le (1 : ℂ) (cgoFinRem3D ξ (2 * L) F c x)
        rw [norm_one] at h1
        have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hsq2 1 _)
        simpa [one_pow] using h2
      calc _ ≤ Real.exp (Real.sqrt 3 * L * β) * (2 * (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2)) :=
            mul_le_mul hw h1ψ (sq_nonneg _) (Real.exp_nonneg _)
        _ = _ := by ring
    have hbox_vol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
      have h1 := setIntegral_boxSetND_b3_le_torus ξ hL (continuous_const : Continuous fun _ : R3 =>
        (1 : ℝ)) (fun _ => zero_le_one)
      simpa [Measure.real] using h1
    have hi_one : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_of_continuous b3 L
        (continuous_const : Continuous fun _ : R3 => (1 : ℂ))).re
    have hi_rem : IntegrableOn (fun x : R3 => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2)
        (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_of_continuous b3 L
        (Complex.continuous_ofReal.comp
          ((contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2))).re
    have hi_v : IntegrableOn (fun x : R3 => ‖v x‖ ^ 2) (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_of_continuous b3 L
        (Complex.continuous_ofReal.comp (hv_sm.continuous.norm.pow 2))).re
    have hi_rhs : IntegrableOn (fun x : R3 => 2 * Real.exp (Real.sqrt 3 * L * β) *
        (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2)) (boxSetND b3 L) volume :=
      (hi_one.add hi_rem).const_mul _
    calc ∫ x in boxSetND b3 L, ‖v x‖ ^ 2
        ≤ ∫ x in boxSetND b3 L, 2 * Real.exp (Real.sqrt 3 * L * β) *
            (1 + ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
          setIntegral_mono_on hi_v hi_rhs (measurableSet_boxSetND b3 L) hv_pt
      _ = 2 * Real.exp (Real.sqrt 3 * L * β) *
            ((∫ _x in boxSetND b3 L, (1 : ℝ)) +
              ∫ x in boxSetND b3 L, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) := by
          rw [integral_const_mul, integral_add hi_one hi_rem]
      _ ≤ 2 * Real.exp (Real.sqrt 3 * L * β) * ((2 * L) ^ 3 + (2 * L) ^ 3 * ρ_sq) :=
          mul_le_mul_of_nonneg_left (add_le_add hbox_vol hrem) (by positivity)
      _ = 2 * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (1 + ρ_sq) := by ring
  have hu_pt : ∀ x ∈ boxSetND b3 L, ‖u x‖ ^ 2 ≤ c_min⁻¹ * ‖v x‖ ^ 2 := fun x _ => by
    dsimp only [u]; rw [norm_mul, norm_inv, mul_pow, inv_pow]
    have hs2 : c_min ≤ ‖realCondSqrt g x‖ ^ 2 := by
      unfold realCondSqrt
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hp x).le]
      exact (hb x).1
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_min hs2) (sq_nonneg _)
  have hdu_pt : ∀ x ∈ boxSetND b3 L,
      ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 ≤
        (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := fun x hx => by
    have hterm : ∀ j : Fin 3,
        ‖dirDeriv b3 j u x‖ ^ 2 ≤
          (2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 + (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 :=
        fun j => by
      have hdu := dirDeriv_mul b3 j (hsinv.differentiable (by norm_num) x)
        (hv_sm.differentiable (by norm_num) x)
      have hd_sinv : ‖dirDeriv b3 j (fun z => (realCondSqrt g z)⁻¹) x‖ ≤
          M₁ / (2 * (Real.sqrt (g x)) ^ 3) := by
        have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
            (-(2 * (Real.sqrt (g x)) ^ 3)⁻¹) (g x) := by
          have hs1 := Real.hasDerivAt_sqrt (hp x).ne'
          have hi1 := hs1.inv (Real.sqrt_pos.mpr (hp x)).ne'
          convert hi1 using 1
          have hsp : Real.sqrt (g x) ≠ 0 := (Real.sqrt_pos.mpr (hp x)).ne'
          field_simp [hsp]
        have h2 := (Complex.ofRealCLM.hasFDerivAt.comp (g x) h1.hasFDerivAt).comp x
          (hg.differentiable (by norm_num) x).hasFDerivAt
        have hfun : (fun z => (realCondSqrt g z)⁻¹) =
            (Complex.ofRealCLM ∘ (fun t : ℝ => (Real.sqrt t)⁻¹)) ∘ g := by
          funext z; simp [realCondSqrt]
        unfold dirDeriv
        rw [hfun, h2.fderiv]
        have hden_pos : 0 < 2 * (Real.sqrt (g x)) ^ 3 :=
          mul_pos zero_lt_two (pow_pos (Real.sqrt_pos.mpr (hp x)) 3)
        simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos hden_pos]
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_right (hg_grad x hx j) hden_pos.le
      have hsinv_bd : ‖(realCondSqrt g x)⁻¹‖ = (Real.sqrt (g x))⁻¹ := by
        unfold realCondSqrt
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have htri : ‖dirDeriv b3 j u x‖ ≤
          (M₁ / (2 * (Real.sqrt (g x)) ^ 3)) * ‖v x‖ +
            (Real.sqrt (g x))⁻¹ * ‖dirDeriv b3 j v x‖ := by
        rw [hdu]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul]; exact mul_le_mul_of_nonneg_right hd_sinv (norm_nonneg _)
        · rw [norm_mul, hsinv_bd]
      have h2ab : ‖dirDeriv b3 j u x‖ ^ 2 ≤
          2 * ((Real.sqrt (g x))⁻¹ ^ 2 * ‖dirDeriv b3 j v x‖ ^ 2 +
            (M₁ / (2 * (Real.sqrt (g x)) ^ 3)) ^ 2 * ‖v x‖ ^ 2) := by
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq2 _ _)
        rw [mul_pow, mul_pow, add_comm] at hsq
        exact hsq
      have hγ_ge : c_min ≤ g x := (hb x).1
      have hinv_le : (Real.sqrt (g x))⁻¹ ^ 2 ≤ c_min⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (hp x).le]; exact inv_anti₀ hc_min hγ_ge
      have hinv3_le : (M₁ / (2 * (Real.sqrt (g x)) ^ 3)) ^ 2 ≤ M₁ ^ 2 / (4 * c_min ^ 3) := by
        rw [div_pow, mul_pow, show ((Real.sqrt (g x)) ^ 3) ^ 2 = (g x) ^ 3 by
          rw [← pow_mul, show 3 * 2 = 2 * 3 by norm_num, pow_mul, Real.sq_sqrt (hp x).le]]
        have h3 : 4 * c_min ^ 3 ≤ 2 ^ 2 * (g x) ^ 3 := by
          have hp3 : c_min ^ 3 ≤ (g x) ^ 3 := pow_le_pow_left₀ hc_min.le hγ_ge 3
          linarith
        exact div_le_div_of_nonneg_left (sq_nonneg M₁) (by positivity) h3
      calc ‖dirDeriv b3 j u x‖ ^ 2
          ≤ 2 * (c_min⁻¹ * ‖dirDeriv b3 j v x‖ ^ 2 + M₁ ^ 2 / (4 * c_min ^ 3) * ‖v x‖ ^ 2) :=
            h2ab.trans (mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _))
              (mul_le_mul_of_nonneg_right hinv3_le (sq_nonneg _))) (by norm_num))
        _ = (2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 + (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := by
            ring
    calc ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2
        ≤ ∑ j : Fin 3, ((2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 +
            (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2) := Finset.sum_le_sum fun j _ => hterm j
      _ = (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
            (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp; ring
  have hint_real_cont : ∀ {f : R3 → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      IntegrableOn f (boxSetND b3 L) volume := fun hf _ =>
    (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re
  have hint_u : ∫ x in boxSetND b3 L, ‖u x‖ ^ 2 ≤ c_min⁻¹ * ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint_real_cont (hu_sm.continuous.norm.pow 2) fun _ => sq_nonneg _)
      (hint_real_cont (continuous_const.mul (hv_sm.continuous.norm.pow 2)) fun _ => by positivity)
      (measurableSet_boxSetND b3 L) hu_pt
  have hint_du : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 ≤
      (2 / c_min) * (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
        (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 := by
    have hi1 := hint_real_cont (continuous_finsetSum Finset.univ fun j _ =>
      (continuous_dirDeriv b3 j hv_sm).norm.pow 2) fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hi2 := hint_real_cont (hv_sm.continuous.norm.pow 2) fun _ => sq_nonneg _
    have hi1_m : IntegrableOn (fun x => (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2))
        (boxSetND b3 L) volume := hi1.const_mul (2 / c_min)
    have hi2_m : IntegrableOn (fun x => (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2)
        (boxSetND b3 L) volume := hi2.const_mul (3 * M₁ ^ 2 / (2 * c_min ^ 3))
    calc _ ≤ ∫ x in boxSetND b3 L,
            ((2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
              (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2) :=
          setIntegral_mono_on
            (hint_real_cont (continuous_finsetSum Finset.univ fun j _ =>
              (continuous_dirDeriv b3 j hu_sm).norm.pow 2) fun _ =>
                Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (hi1_m.add hi2_m) (measurableSet_boxSetND b3 L) hdu_pt
      _ = _ := by rw [integral_add hi1_m hi2_m, integral_const_mul, integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left hv_L2
    (by positivity : 0 ≤ c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3))
  have h2 := mul_le_mul_of_nonneg_left hdv (by positivity : 0 ≤ 2 / c_min)
  have hcomb : (∫ x in boxSetND b3 L, ‖u x‖ ^ 2) +
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2) ≤
      (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (∫ x in boxSetND b3 L, ‖v x‖ ^ 2) +
        (2 / c_min) * ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 := by
    linarith
  have h3 : (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) *
        (2 * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (1 + ρ_sq)) +
      (2 / c_min) * (2 * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 *
        (4 * β ^ 2 * (1 + ρ_sq) + G_sq)) =
      ((c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + ρ_sq)) +
        (2 / c_min) * (2 * (2 * L) ^ 3 * (4 * β ^ 2 * (1 + ρ_sq) + G_sq))) *
        Real.exp (Real.sqrt 3 * L * β) := by ring
  linarith

/-- **Weak `H¹₀(Q_L)` Elliptic Lift Error from a Weak Residual Bound (Zero Smoothness on `γ`):**
If `u : R3 → ℂ` (`ContDiff ℝ 2 u`) satisfies `‖∫_{Q_L} γ ∇u · ∇e‖ ≤ R_res * ‖embH1 e‖` for EVERY
real `e ∈ C²(ℝ³)` vanishing on `∂Q_L`, then its `H¹(Q_L)` distance to its weak `γ`-harmonic
Dirichlet lift `U_lift` satisfies
`h1GradNormSqC L (U - U_lift) ≤ 2 * (1 + L² / 12) * (R_res / c_min)²`. -/
theorem weak_H1_lift_grad_err_of_residual {L c_min C_max R_res : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hR_nn : 0 ≤ R_res)
    {γ : R3 → ℝ} (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u)
    (hres : ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
      ‖∫ x in boxSetND b3 L, (γ x : ℂ) *
          ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ)‖ ≤
        R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖) :
    let U := embH1C L hL u (hu.of_le (by norm_num))
    let Ulift := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ_cont)
      (isAnisoElliptic_isoMat3 hbnd) U
    h1GradNormSqC L (U.1 - Ulift.1, U.2 - Ulift.2) ≤
      2 * (1 + L ^ 2 / 12) * (R_res / c_min) ^ 2 := by
  intro U Ulift
  have hA_cont := continuous_isoMat3 hγ_cont
  have hE := isAnisoElliptic_isoMat3 hbnd
  have hb3_eq : ∀ j : Fin 3, b3 j = EuclideanSpace.single j (1 : ℝ) := fun j => by
    ext k; simp [b3, EuclideanSpace.basisFun_apply]
  have hcomp_bound : ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
      |h1AnisoBilin L (isoMat3 γ) U.1 (embH1 L hL e (he.of_le (by norm_num)))| ≤
        R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ ∧
      |h1AnisoBilin L (isoMat3 γ) U.2 (embH1 L hL e (he.of_le (by norm_num)))| ≤
        R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
    intro e he hbe
    have hur : ContDiff ℝ 1 (fun x => (u x).re) :=
      (Complex.reCLM.contDiff.comp hu).of_le (by norm_num)
    have hui : ContDiff ℝ 1 (fun x => (u x).im) :=
      (Complex.imCLM.contDiff.comp hu).of_le (by norm_num)
    have h1 := h1AnisoBilin_embH1 hL (isoMat3 γ) hur (he.of_le (by norm_num))
    have h2 := h1AnisoBilin_embH1 hL (isoMat3 γ) hui (he.of_le (by norm_num))
    have hre_d : ∀ j x, gradVec (fun z => (u z).re) x j = (dirDeriv b3 j u x).re := fun j x => by
      unfold gradVec dirDeriv
      have h := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
      change (fderiv ℝ (Complex.reCLM ∘ u) x) (EuclideanSpace.single j 1) = _
      rw [h.fderiv, ← hb3_eq j]; rfl
    have him_d : ∀ j x, gradVec (fun z => (u z).im) x j = (dirDeriv b3 j u x).im := fun j x => by
      unfold gradVec dirDeriv
      have h := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable (by norm_num) x).hasFDerivAt
      change (fderiv ℝ (Complex.imCLM ∘ u) x) (EuclideanSpace.single j 1) = _
      rw [h.fderiv, ← hb3_eq j]; rfl
    have hge_d : ∀ j x, gradVec e x j = fderiv ℝ e x (b3 j) := fun j x => by
      unfold gradVec; rw [hb3_eq j]
    have hsum_eq :
        ((h1AnisoBilin L (isoMat3 γ) U.1 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) +
          Complex.I *
            ((h1AnisoBilin L (isoMat3 γ) U.2 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) =
        ∫ x in boxSetND b3 L, (γ x : ℂ) *
          ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) := by
      change ((h1AnisoBilin L (isoMat3 γ) (embH1 L hL (fun x => (u x).re) hur)
          (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) +
        Complex.I * ((h1AnisoBilin L (isoMat3 γ) (embH1 L hL (fun x => (u x).im) hui)
          (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) = _
      rw [h1, h2]
      unfold anisoWeakBilin anisoWeakEnergy
      have hcr : Continuous (fun x : R3 =>
          dotProduct (gradVec (fun z => (u z).re) x) ((isoMat3 γ x).mulVec (gradVec e x))) := by
        have hdot : (fun x : R3 => dotProduct (gradVec (fun z => (u z).re) x)
            ((isoMat3 γ x).mulVec (gradVec e x))) =
            fun x => γ x * ∑ j : Fin 3, gradVec (fun z => (u z).re) x j * gradVec e x j := by
          funext x
          simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.mul_sum,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdot]
        exact hγ_cont.mul (continuous_finsetSum _ fun j _ =>
          (continuous_gradVec_coord_h1 hur j).mul
            (continuous_gradVec_coord_h1 (he.of_le (by norm_num)) j))
      have hci : Continuous (fun x : R3 =>
          dotProduct (gradVec (fun z => (u z).im) x) ((isoMat3 γ x).mulVec (gradVec e x))) := by
        have hdot : (fun x : R3 => dotProduct (gradVec (fun z => (u z).im) x)
            ((isoMat3 γ x).mulVec (gradVec e x))) =
            fun x => γ x * ∑ j : Fin 3, gradVec (fun z => (u z).im) x j * gradVec e x j := by
          funext x
          simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Finset.mul_sum,
            Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hdot]
        exact hγ_cont.mul (continuous_finsetSum _ fun j _ =>
          (continuous_gradVec_coord_h1 hui j).mul
            (continuous_gradVec_coord_h1 (he.of_le (by norm_num)) j))
      have hi_r : IntegrableOn (fun x : R3 =>
          dotProduct (gradVec (fun z => (u z).re) x) ((isoMat3 γ x).mulVec (gradVec e x)))
          (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hcr)).re
      have hi_i : IntegrableOn (fun x : R3 =>
          dotProduct (gradVec (fun z => (u z).im) x) ((isoMat3 γ x).mulVec (gradVec e x)))
          (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hci)).re
      have hr_eq : ((∫ x in boxSetND b3 L,
            dotProduct (gradVec (fun z => (u z).re) x)
              ((isoMat3 γ x).mulVec (gradVec e x)) : ℝ) : ℂ) =
          ∫ x in boxSetND b3 L,
            ((dotProduct (gradVec (fun z => (u z).re) x)
              ((isoMat3 γ x).mulVec (gradVec e x)) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hi_r).symm
      have hi_eq : ((∫ x in boxSetND b3 L,
            dotProduct (gradVec (fun z => (u z).im) x)
              ((isoMat3 γ x).mulVec (gradVec e x)) : ℝ) : ℂ) =
          ∫ x in boxSetND b3 L,
            ((dotProduct (gradVec (fun z => (u z).im) x)
              ((isoMat3 γ x).mulVec (gradVec e x)) : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hi_i).symm
      have hi_rc : IntegrableOn (fun x : R3 =>
          ((dotProduct (gradVec (fun z => (u z).re) x)
            ((isoMat3 γ x).mulVec (gradVec e x)) : ℝ) : ℂ)) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hcr)
      have hi_ic : IntegrableOn (fun x : R3 =>
          Complex.I * ((dotProduct (gradVec (fun z => (u z).im) x)
            ((isoMat3 γ x).mulVec (gradVec e x)) : ℝ) : ℂ)) (boxSetND b3 L) volume :=
        (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hci)).const_mul _
      rw [hr_eq, hi_eq, ← integral_const_mul, ← integral_add hi_rc hi_ic]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      simp only [isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.smul_apply,
        smul_eq_mul]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hre_d j x, him_d j x, hge_d j x]
      have hz := (Complex.re_add_im (dirDeriv b3 j u x)).symm
      calc ((dirDeriv b3 j u x).re : ℂ) * ((γ x : ℂ) * (fderiv ℝ e x (b3 j) : ℂ)) +
            Complex.I * (((dirDeriv b3 j u x).im : ℂ) * ((γ x : ℂ) * (fderiv ℝ e x (b3 j) : ℂ)))
          = (γ x : ℂ) * (((dirDeriv b3 j u x).re : ℂ) + ((dirDeriv b3 j u x).im : ℂ) * Complex.I) *
              (fderiv ℝ e x (b3 j) : ℂ) := by ring
        _ = (γ x : ℂ) * (dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ)) := by rw [← hz]; ring
    have hbd := hres e he hbe
    rw [← hsum_eq] at hbd
    have hre_bd : |h1AnisoBilin L (isoMat3 γ) U.1 (embH1 L hL e (he.of_le (by norm_num)))| ≤
        R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
      have h1 := Complex.abs_re_le_norm
        (((h1AnisoBilin L (isoMat3 γ) U.1 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) +
          Complex.I *
            ((h1AnisoBilin L (isoMat3 γ) U.2 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at h1
      exact h1.trans hbd
    have him_bd : |h1AnisoBilin L (isoMat3 γ) U.2 (embH1 L hL e (he.of_le (by norm_num)))| ≤
        R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
      have h1 := Complex.abs_im_le_norm
        (((h1AnisoBilin L (isoMat3 γ) U.1 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) +
          Complex.I *
            ((h1AnisoBilin L (isoMat3 γ) U.2 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ))
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at h1
      exact h1.trans hbd
    exact ⟨hre_bd, him_bd⟩
  have hsingle : ∀ (a : H1Box3 L),
      (∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
        |h1AnisoBilin L (isoMat3 γ) a (embH1 L hL e (he.of_le (by norm_num)))| ≤
          R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖) →
      h1GradNormSq L (a - weakAnisoDirichletLift hL hc_min hA_cont hE a) ≤
        (1 + L ^ 2 / 12) * (R_res / c_min) ^ 2 := by
    intro a ha_res
    set alift := weakAnisoDirichletLift hL hc_min hA_cont hE a
    have hdiff_mem : a - alift ∈ H10Box3 L hL := by
      have hsub : a - alift = -(alift - a) := by abel
      rw [hsub]
      exact (H10Box3 L hL).neg_mem (weakAnisoDirichletLift_sub_mem hL hc_min hA_cont hE a)
    have hall : ∀ v ∈ H10Box3 L hL, |h1AnisoBilin L (isoMat3 γ) a v| ≤ R_res * ‖v‖ :=
      H10Box3_closed_prop hL
        (isClosed_le (continuous_h1AnisoBilin_right hc_min hA_cont hE a).abs
          (continuous_const.mul continuous_norm))
        ha_res
    have hgap := (weak_aniso_dirichlet_energy_gap_H1 hL hc_min hA_cont hE
      (g := a) (w := a) (by rw [sub_self]; exact (H10Box3 L hL).zero_mem)).2
    have hell := h1AnisoBilin_ge_elliptic hc_min hA_cont hE (a - alift)
    have hpoinc := h10_norm_sq_le_grad hL hdiff_mem
    have hnorm_le : ‖a - alift‖ ≤
        Real.sqrt (1 + L ^ 2 / 12) * Real.sqrt (h1GradNormSq L (a - alift)) := by
      have h := Real.sqrt_le_sqrt hpoinc
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity)] at h
    have hlin : c_min * h1GradNormSq L (a - alift) ≤
        R_res * Real.sqrt (1 + L ^ 2 / 12) * Real.sqrt (h1GradNormSq L (a - alift)) := by
      calc c_min * h1GradNormSq L (a - alift)
          ≤ h1AnisoBilin L (isoMat3 γ) (a - alift) (a - alift) := hell
        _ = h1AnisoBilin L (isoMat3 γ) a (a - alift) := hgap
        _ ≤ |h1AnisoBilin L (isoMat3 γ) a (a - alift)| := le_abs_self _
        _ ≤ R_res * ‖a - alift‖ := hall (a - alift) hdiff_mem
        _ ≤ R_res * (Real.sqrt (1 + L ^ 2 / 12) * Real.sqrt (h1GradNormSq L (a - alift))) :=
            mul_le_mul_of_nonneg_left hnorm_le hR_nn
        _ = R_res * Real.sqrt (1 + L ^ 2 / 12) * Real.sqrt (h1GradNormSq L (a - alift)) := by ring
    set G := Real.sqrt (h1GradNormSq L (a - alift))
    have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
    have hG_sq : G ^ 2 = h1GradNormSq L (a - alift) :=
      Real.sq_sqrt (by unfold h1GradNormSq; positivity)
    rw [← hG_sq] at hlin ⊢
    have hG_le : G ≤ Real.sqrt (1 + L ^ 2 / 12) * (R_res / c_min) := by
      by_cases hG0 : G = 0
      · rw [hG0]; positivity
      · have hGp : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
        have h1 : c_min * G ≤ R_res * Real.sqrt (1 + L ^ 2 / 12) := by
          have : c_min * G * G ≤ (R_res * Real.sqrt (1 + L ^ 2 / 12)) * G := by
            linarith [show c_min * G ^ 2 = c_min * G * G by ring]
          exact le_of_mul_le_mul_right this hGp
        calc G = (c_min * G) / c_min := by field_simp [hc_min.ne']
          _ ≤ (R_res * Real.sqrt (1 + L ^ 2 / 12)) / c_min :=
              div_le_div_of_nonneg_right h1 hc_min.le
          _ = Real.sqrt (1 + L ^ 2 / 12) * (R_res / c_min) := by ring
    have hsq := pow_le_pow_left₀ hG_nn hG_le 2
    rw [mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + L ^ 2 / 12)] at hsq
    simpa [hG_sq] using hsq
  unfold h1GradNormSqC
  have h1 := hsingle U.1 (fun e he hbe => (hcomp_bound e he hbe).1)
  have h2 := hsingle U.2 (fun e he hbe => (hcomp_bound e he hbe).2)
  change h1GradNormSq L (U.1 - weakAnisoDirichletLift hL hc_min hA_cont hE U.1) +
      h1GradNormSq L (U.2 - weakAnisoDirichletLift hL hc_min hA_cont hE U.2) ≤ _
  linarith

/-- `L2TorusND 3` norm bound from an a.e. pointwise bound (using probability Haar measure). -/
private lemma norm_l2Torus_le_of_ae_bound {f : L2TorusND 3} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ τ ∂torusMeasureND 3, ‖f τ‖ ≤ C) : ‖f‖ ≤ C := by
  have hsq : ‖f‖ ^ 2 ≤ C ^ 2 := by
    have h1 : ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) f
    rw [h1, MeasureTheory.L2.inner_def, ← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
    have hint_f : Integrable (fun τ => RCLike.re (inner ℂ (f τ) (f τ))) (torusMeasureND 3) :=
      (L2.integrable_inner (𝕜 := ℂ) f f).re
    have hmono : ∫ τ, RCLike.re (inner ℂ (f τ) (f τ)) ∂(torusMeasureND 3) ≤
        ∫ _τ, C ^ 2 ∂(torusMeasureND 3) := by
      refine integral_mono_ae hint_f (integrable_const _) ?_
      filter_upwards [hbd] with τ hτ
      have h2 : RCLike.re (inner ℂ (f τ) (f τ)) = ‖f τ‖ ^ 2 :=
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (f τ)).symm
      rw [h2]
      exact pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have hconst : ∫ _τ, C ^ 2 ∂(torusMeasureND 3) = C ^ 2 := by
      rw [integral_const,
        show (torusMeasureND 3).real Set.univ = 1 by simp [Measure.real], one_smul]
    exact hmono.trans_eq hconst
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hC] at hs

/-- Weighted test-vector construction and norm bound for a `C²` boundary-vanishing real test
function `e` paired against a rough CGO wave at scale `s`. -/
private lemma rough_cgo_test_weighted_exists {L C_max C_a s : ℝ} (hL : 0 < L) (hC_pos : 0 < C_max)
    (hCa_nn : 0 ≤ C_a) (hs : 0 < s) (ξ : R3) (σ : ℝ) (hσ : σ ^ 2 = 1)
    {γ_h : R3 → ℝ} (hγh_c2 : ContDiff ℝ 2 γ_h) (hγh_pos : ∀ z, 0 < γ_h z)
    (hγh_hi : ∀ z, γ_h z ≤ C_max)
    (hah_bd : ∀ (j : Fin 3) (x : R3),
      ‖((fderiv ℝ γ_h x (cgoFrameND hd3 ξ j) / (2 * γ_h x) : ℝ) : ℂ)‖ ≤ C_a)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) :
    let b := cgoFrameND hd3 ξ
    let ζ := cgoSignedVec3D ξ s σ
    let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ_h x * (e x : ℂ))
    have hφ : ContDiff ℝ 2 φ :=
      Complex.conjCLE.contDiff.comp
        ((((contDiff_cgoPlaneWaveND ζ).of_le (by simp)).mul
          (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul (Complex.ofRealCLM.contDiff.comp he))
    let Φ_Lp : L2TorusND 3 := (memLp_torus_indicator_box ξ hL hφ.continuous).toLp _
    let Φ_j_Lp : Fin 3 → L2TorusND 3 := fun j =>
      (memLp_torus_indicator_box ξ hL (continuous_dirDeriv b j hφ)).toLp _
    ∃ Φ_ω : l2Zd 3,
      (∀ n, Φ_ω n = (roughWeight3D ξ s L n : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n) ∧
      (∀ (j : Fin 3) (n : Fin 3 → ℤ),
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (Φ_j_Lp j) n =
          (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ)) *
            (UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n) ∧
      ‖Φ_ω‖ ≤ Real.sqrt (((2 * L) ^ 3)⁻¹ * C_max * Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) *
          (s ^ 2 + 6 * (Real.sqrt 2 * cgoBetaND ξ s + C_a) ^ 2 + 2)) *
        ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
  intro b ζ φ hφ Φ_Lp Φ_j_Lp
  set β := cgoBetaND ξ s
  have hβ_pos : 0 < β := cgoBetaND_pos ξ hs
  have h2L : 0 < 2 * L := by positivity
  have hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    have ⟨he1, he2⟩ := hbe k y hy
    exact ⟨by simp [φ, he1], by simp [φ, he2]⟩
  have hrepr_j : ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (Φ_j_Lp j) n =
        (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ)) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n := fun j n =>
    repr_box_indicator_dirDeriv_eq ξ hL (hφ.of_le (by norm_num)) hφ_bdry j n
  -- Prove Memℓp 2 for ω_n * repr Φ_Lp n via exact termwise Pythagorean identity
  set c0 := (UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp
  set cj : Fin 3 → l2Zd 3 := fun j => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (Φ_j_Lp j)
  have hterm_sq : ∀ n : Fin 3 → ℤ,
      ‖(roughWeight3D ξ s L n : ℂ) * c0 n‖ ^ 2 =
        s ^ 2 * ‖c0 n‖ ^ 2 + ∑ j : Fin 3, ‖cj j n‖ ^ 2 := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (roughWeight3D_pos ξ hs L n), mul_pow]
    have hωsq : (roughWeight3D ξ s L n) ^ 2 =
        s ^ 2 + ∑ j : Fin 3, (shiftedFreqND hd3 (2 * L) n j) ^ 2 := by
      unfold roughWeight3D
      rw [Real.sq_sqrt (by positivity), norm_sq_shiftedFreqVec3D]
    have hcj : ∀ j : Fin 3, ‖cj j n‖ ^ 2 =
        (shiftedFreqND hd3 (2 * L) n j) ^ 2 * ‖c0 n‖ ^ 2 := fun j => by
      dsimp only [cj, c0]
      rw [hrepr_j j n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hcj]
    rw [← Finset.sum_mul, hωsq, add_mul]
  have hs0 : Summable fun n : Fin 3 → ℤ => ‖c0 n‖ ^ 2 := by
    simpa using c0.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsj : ∀ j : Fin 3, Summable fun n : Fin 3 → ℤ => ‖cj j n‖ ^ 2 := fun j => by
    simpa using (cj j).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hsum_ω : Summable fun n : Fin 3 → ℤ => ‖(roughWeight3D ξ s L n : ℂ) * c0 n‖ ^ 2 := by
    have hrhs : Summable fun n : Fin 3 → ℤ => s ^ 2 * ‖c0 n‖ ^ 2 + ∑ j : Fin 3, ‖cj j n‖ ^ 2 :=
      (hs0.mul_left (s ^ 2)).add (summable_sum fun j _ => hsj j)
    exact hrhs.congr fun n => (hterm_sq n).symm
  have hmem_ω : Memℓp (fun n : Fin 3 → ℤ => (roughWeight3D ξ s L n : ℂ) * c0 n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using hsum_ω
  let Φ_ω : l2Zd 3 := ⟨fun n => (roughWeight3D ξ s L n : ℂ) * c0 n, hmem_ω⟩
  refine ⟨Φ_ω, fun _ => rfl, hrepr_j, ?_⟩
  -- Compute ‖Φ_ω‖² = s² ‖Φ_Lp‖² + ∑ j ‖Φ_j_Lp j‖²
  have hΦω_sq : ‖Φ_ω‖ ^ 2 = s ^ 2 * ‖Φ_Lp‖ ^ 2 + ∑ j : Fin 3, ‖Φ_j_Lp j‖ ^ 2 := by
    have h1 : ‖Φ_ω‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖(roughWeight3D ξ s L n : ℂ) * c0 n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) Φ_ω
      simpa [Φ_ω] using h
    have h2 : ‖Φ_Lp‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖c0 n‖ ^ 2 := by
      rw [← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map Φ_Lp]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) c0
      simpa [c0] using h
    have h3 : ∀ j : Fin 3, ‖Φ_j_Lp j‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖cj j n‖ ^ 2 := fun j => by
      rw [← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map (Φ_j_Lp j)]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (cj j)
      simpa [cj] using h
    rw [h1, h2]
    simp_rw [h3, hterm_sq]
    rw [(hs0.mul_left (s ^ 2)).tsum_add (summable_sum fun j _ => hsj j), tsum_mul_left,
      Summable.tsum_finsetSum (fun j _ => hsj j)]
  -- Express ‖Φ_Lp‖² and ‖Φ_j_Lp j‖² as (2*L)⁻³ ∫_{Q_L} ‖·‖²
  have hnorm_ind : ∀ (f : R3 → ℂ) (hf : Continuous f),
      ‖(memLp_torus_indicator_box ξ hL hf).toLp _‖ ^ 2 =
        ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 := fun f hf => by
    have h1 : ‖(memLp_torus_indicator_box ξ hL hf).toLp _‖ ^ 2 =
        RCLike.re (inner ℂ ((memLp_torus_indicator_box ξ hL hf).toLp _)
          ((memLp_torus_indicator_box ξ hL hf).toLp _)) :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _
    rw [h1, MeasureTheory.L2.inner_def,
      ← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)]
    have hae : (fun τ => RCLike.re (inner ℂ (((memLp_torus_indicator_box ξ hL hf).toLp _) τ)
        (((memLp_torus_indicator_box ξ hL hf).toLp _) τ))) =ᵐ[torusMeasureND 3]
        fun τ => (boxSetND b3 L).indicator (fun z => ‖f z‖ ^ 2) (torusToBoxND b (2 * L) τ) := by
      filter_upwards [(memLp_torus_indicator_box ξ hL hf).coeFn_toLp] with τ hτ
      have h2 : RCLike.re (inner ℂ (((memLp_torus_indicator_box ξ hL hf).toLp _) τ)
          (((memLp_torus_indicator_box ξ hL hf).toLp _) τ)) =
          ‖((memLp_torus_indicator_box ξ hL hf).toLp _) τ‖ ^ 2 :=
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
      rw [h2, hτ]
      by_cases hm : torusToBoxND b (2 * L) τ ∈ boxSetND b3 L
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, norm_mul, RCLike.norm_conj,
          norm_halfPhaseND, one_mul]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, norm_zero, zero_pow two_ne_zero]
    rw [integral_congr_ae hae]
    have hmeas : AEStronglyMeasurable
        ((boxSetND b3 L).indicator (fun z : R3 => ‖f z‖ ^ 2))
        (volume.restrict (boxSetND b (2 * L))) :=
      (((hf.norm.pow 2).measurable).indicator (measurableSet_boxSetND b3 L)).aestronglyMeasurable
    rw [integral_torusToBoxND b h2L hmeas, integral_indicator (measurableSet_boxSetND b3 L),
      Measure.restrict_restrict (measurableSet_boxSetND b3 L),
      Set.inter_eq_left.mpr (boxSetND_b3_subset_rotated_2L ξ hL), smul_eq_mul]
  -- Pointwise bounds on ‖φ x‖² and ∑ j ‖dirDeriv b j φ x‖² on boxSetND b3 L
  have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by
    nlinarith [sq_nonneg (u - v)]
  have hφ_pt : ∀ x ∈ boxSetND b3 L,
      ‖φ x‖ ^ 2 ≤ C_max * Real.exp (Real.sqrt 3 * L * β) * (e x) ^ 2 := fun x hx => by
    dsimp only [φ]
    rw [RCLike.norm_conj, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    have hw : ‖cgoPlaneWaveND ζ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) := by
      have h1 := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
      calc _ ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hs2 : ‖realCondSqrt γ_h x‖ ^ 2 ≤ C_max := by
      unfold realCondSqrt
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hγh_pos x).le]
      exact hγh_hi x
    calc _ ≤ Real.exp (Real.sqrt 3 * L * β) * C_max * (e x) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs2 (sq_nonneg _) (Real.exp_nonneg _))
            (sq_nonneg _)
      _ = C_max * Real.exp (Real.sqrt 3 * L * β) * (e x) ^ 2 := by ring
  have hdφ_pt : ∀ x ∈ boxSetND b3 L,
      ∑ j : Fin 3, ‖dirDeriv b j φ x‖ ^ 2 ≤
        C_max * Real.exp (Real.sqrt 3 * L * β) *
          (6 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 +
            2 * ∑ k : Fin 3, (gradVec e x k) ^ 2) := fun x hx => by
    have hterm : ∀ j : Fin 3,
        ‖dirDeriv b j φ x‖ ^ 2 ≤
          C_max * Real.exp (Real.sqrt 3 * L * β) *
            (2 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 +
              2 * (fderiv ℝ e x (b j)) ^ 2) := fun j => by
      have hpw_d := (contDiff_cgoPlaneWaveND ζ).differentiable (by simp) x
      have hsh_d := (contDiff_realCondSqrt hγh_c2 hγh_pos).differentiable (by norm_num) x
      have hec_d : DifferentiableAt ℝ (fun z => (e z : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.comp he).differentiable (by norm_num) x
      have hpw_sh_d : DifferentiableAt ℝ (fun z => cgoPlaneWaveND ζ z * realCondSqrt γ_h z) x :=
        hpw_d.mul hsh_d
      have hφ_in : ContDiff ℝ 1 (fun z => cgoPlaneWaveND ζ z * realCondSqrt γ_h z * (e z : ℂ)) :=
        ((((contDiff_cgoPlaneWaveND ζ).of_le (by simp)).mul
          (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul (Complex.ofRealCLM.contDiff.comp he)).of_le
          (by norm_num)
      change ‖dirDeriv b j (fun z =>
          conj (cgoPlaneWaveND ζ z * realCondSqrt γ_h z * (e z : ℂ))) x‖ ^ 2 ≤ _
      rw [dirDeriv_conj_eq b j hφ_in x, RCLike.norm_conj]
      have hprod : dirDeriv b j (fun z => cgoPlaneWaveND ζ z * realCondSqrt γ_h z * (e z : ℂ)) x =
          cgoPlaneWaveND ζ x * realCondSqrt γ_h x *
            (((Complex.I * evalRND ζ (b j) +
                ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ)) * (e x : ℂ)) +
              (fderiv ℝ e x (b j) : ℂ)) := by
        rw [dirDeriv_mul b j hpw_sh_d hec_d, dirDeriv_mul b j hpw_d hsh_d]
        have h1 : dirDeriv b j (cgoPlaneWaveND ζ) x =
            Complex.I * evalRND ζ (b j) * cgoPlaneWaveND ζ x :=
          dirDeriv_cgoPlaneWaveND b j ζ x
        have h2 : dirDeriv b j (realCondSqrt γ_h) x =
            ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ) * realCondSqrt γ_h x := by
          have hs_at := Real.hasDerivAt_sqrt (hγh_pos x).ne'
          have hc := (Complex.ofRealCLM.hasFDerivAt.comp (γ_h x) hs_at.hasFDerivAt).comp x
            (hγh_c2.differentiable (by norm_num) x).hasFDerivAt
          have hfun : realCondSqrt γ_h = (Complex.ofRealCLM ∘ Real.sqrt) ∘ γ_h := by
            funext z; rfl
          unfold dirDeriv
          rw [hfun, hc.fderiv]
          simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply]
          norm_cast
          have hsp : Real.sqrt (γ_h x) ≠ 0 := (Real.sqrt_pos.mpr (hγh_pos x)).ne'
          field_simp [hsp, (hγh_pos x).ne']
          rw [Real.sq_sqrt (hγh_pos x).le]
        have h3 : dirDeriv b j (fun z => (e z : ℂ)) x = (fderiv ℝ e x (b j) : ℂ) := by
          unfold dirDeriv
          have hc := Complex.ofRealCLM.hasFDerivAt.comp x
            (he.differentiable (by norm_num) x).hasFDerivAt
          change fderiv ℝ (Complex.ofRealCLM ∘ e) x (b j) = _
          rw [hc.fderiv]; rfl
        rw [h1, h2, h3]; ring
      rw [hprod, norm_mul, norm_mul, mul_pow, mul_pow]
      have hw : ‖cgoPlaneWaveND ζ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) := by
        have h1 := norm_cgoSignedPlaneWave_le_on_box ξ hs hL σ hσ hx
        calc _ ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hs2 : ‖realCondSqrt γ_h x‖ ^ 2 ≤ C_max := by
        unfold realCondSqrt
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hγh_pos x).le]
        exact hγh_hi x
      have hfac : ‖(Complex.I * evalRND ζ (b j) +
            ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ)) * (e x : ℂ) +
            (fderiv ℝ e x (b j) : ℂ)‖ ^ 2 ≤
          2 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 + 2 * (fderiv ℝ e x (b j)) ^ 2 := by
        have hc1 : ‖Complex.I * evalRND ζ (b j) +
            ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ)‖ ≤ Real.sqrt 2 * β + C_a := by
          refine (norm_add_le _ _).trans (add_le_add ?_ (hah_bd j x))
          rw [norm_mul, Complex.norm_I, one_mul]
          exact norm_evalRND_cgoSignedVec3D_le ξ hs σ hσ (b j) (b.orthonormal.1 j)
        have htri : ‖(Complex.I * evalRND ζ (b j) +
              ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ)) * (e x : ℂ) +
              (fderiv ℝ e x (b j) : ℂ)‖ ≤
            (Real.sqrt 2 * β + C_a) * |e x| + |fderiv ℝ e x (b j)| := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_right hc1 (abs_nonneg _)
          · rw [Complex.norm_real, Real.norm_eq_abs]
        have hsq := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq2 _ _)
        rw [mul_pow, sq_abs, sq_abs] at hsq
        linarith
      calc _ ≤ Real.exp (Real.sqrt 3 * L * β) * C_max *
            (2 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 + 2 * (fderiv ℝ e x (b j)) ^ 2) :=
            mul_le_mul (mul_le_mul hw hs2 (sq_nonneg _) (Real.exp_nonneg _)) hfac (sq_nonneg _)
              (by positivity)
        _ = _ := by ring
    have hgrad_orth : ∑ j : Fin 3, (fderiv ℝ e x (b j)) ^ 2 = ∑ k : Fin 3, (gradVec e x k) ^ 2 := by
      have hC := sum_clm_mul_orthonormal b b3 (Complex.ofRealCLM.comp (fderiv ℝ e x))
        (Complex.ofRealCLM.comp (fderiv ℝ e x))
      have hre := congrArg Complex.re hC
      simp only [Complex.re_sum, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ← Complex.ofReal_mul, Complex.ofReal_re] at hre
      have hb3_eq : ∀ k : Fin 3, b3 k = EuclideanSpace.single k (1 : ℝ) := fun k => by
        ext i; simp [b3, EuclideanSpace.basisFun_apply]
      calc ∑ j : Fin 3, (fderiv ℝ e x (b j)) ^ 2
          = ∑ j : Fin 3, fderiv ℝ e x (b j) * fderiv ℝ e x (b j) := by simp [sq]
        _ = ∑ k : Fin 3, fderiv ℝ e x (b3 k) * fderiv ℝ e x (b3 k) := hre
        _ = ∑ k : Fin 3, (gradVec e x k) ^ 2 := Finset.sum_congr rfl fun k _ => by
            unfold gradVec; rw [hb3_eq k, sq]
    calc ∑ j : Fin 3, ‖dirDeriv b j φ x‖ ^ 2
        ≤ ∑ j : Fin 3, (C_max * Real.exp (Real.sqrt 3 * L * β) *
            (2 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 + 2 * (fderiv ℝ e x (b j)) ^ 2)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = C_max * Real.exp (Real.sqrt 3 * L * β) *
            (6 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 +
              2 * ∑ j : Fin 3, (fderiv ℝ e x (b j)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum]
          ring
      _ = _ := by rw [hgrad_orth]
  have hint_rc : ∀ {f : R3 → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      IntegrableOn f (boxSetND b3 L) volume := fun hf _ =>
    (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re
  have hi_e : IntegrableOn (fun x => (e x) ^ 2) (boxSetND b3 L) volume :=
    hint_rc (he.continuous.pow 2) (fun _ => sq_nonneg _)
  have hi_ge : IntegrableOn (fun x => ∑ k : Fin 3, (gradVec e x k) ^ 2) (boxSetND b3 L) volume :=
    hint_rc (continuous_finsetSum _ fun k _ =>
      (continuous_gradVec_coord_h1 (he.of_le (by norm_num)) k).pow 2)
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hI0 : ∫ x in boxSetND b3 L, ‖φ x‖ ^ 2 ≤
      C_max * Real.exp (Real.sqrt 3 * L * β) * ∫ x in boxSetND b3 L, (e x) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hint_rc (hφ.continuous.norm.pow 2) fun _ => sq_nonneg _)
      (hi_e.const_mul _) (measurableSet_boxSetND b3 L) hφ_pt
  have hId : ∑ j : Fin 3, ∫ x in boxSetND b3 L, ‖dirDeriv b j φ x‖ ^ 2 ≤
      C_max * Real.exp (Real.sqrt 3 * L * β) *
        (6 * (Real.sqrt 2 * β + C_a) ^ 2 * (∫ x in boxSetND b3 L, (e x) ^ 2) +
          2 * ∫ x in boxSetND b3 L, ∑ k : Fin 3, (gradVec e x k) ^ 2) := by
    have hi_d : ∀ j : Fin 3, IntegrableOn (fun x : R3 => ‖dirDeriv b j φ x‖ ^ 2)
        (boxSetND b3 L) volume := fun j =>
      hint_rc ((continuous_dirDeriv b j hφ).norm.pow 2) fun _ => sq_nonneg _
    rw [← integral_finsetSum Finset.univ fun j _ => hi_d j]
    have hi_lhs : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b j φ x‖ ^ 2)
        (boxSetND b3 L) volume :=
      hint_rc (continuous_finsetSum _ fun j _ => (continuous_dirDeriv b j hφ).norm.pow 2)
        (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hi_t1 : IntegrableOn (fun x => 6 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2)
        (boxSetND b3 L) volume := hi_e.const_mul _
    have hi_t2 : IntegrableOn (fun x => 2 * ∑ k : Fin 3, (gradVec e x k) ^ 2)
        (boxSetND b3 L) volume := hi_ge.const_mul _
    have hi_rhs : IntegrableOn (fun x => C_max * Real.exp (Real.sqrt 3 * L * β) *
        (6 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 + 2 * ∑ k : Fin 3, (gradVec e x k) ^ 2))
        (boxSetND b3 L) volume := (hi_t1.add hi_t2).const_mul _
    calc _ ≤ ∫ x in boxSetND b3 L, C_max * Real.exp (Real.sqrt 3 * L * β) *
            (6 * (Real.sqrt 2 * β + C_a) ^ 2 * (e x) ^ 2 +
              2 * ∑ k : Fin 3, (gradVec e x k) ^ 2) :=
          setIntegral_mono_on hi_lhs hi_rhs (measurableSet_boxSetND b3 L) hdφ_pt
      _ = _ := by rw [integral_const_mul, integral_add hi_t1 hi_t2, integral_const_mul,
          integral_const_mul]
  have hnorm_e : ‖embH1 L hL e (he.of_le (by norm_num))‖ ^ 2 =
      (∫ x in boxSetND b3 L, (e x) ^ 2) +
        (∫ x in boxSetND b3 L, ∑ k : Fin 3, (gradVec e x k) ^ 2) := by
    rw [h1_norm_sq_eq, h1ValNormSq_embH1 hL (he.of_le (by norm_num)),
      h1GradNormSq_embH1 hL (he.of_le (by norm_num))]
  have hIe_nn : 0 ≤ ∫ x in boxSetND b3 L, (e x) ^ 2 :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hIge_nn : 0 ≤ ∫ x in boxSetND b3 L, ∑ k : Fin 3, (gradVec e x k) ^ 2 :=
    setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq_final : ‖Φ_ω‖ ^ 2 ≤
      (((2 * L) ^ 3)⁻¹ * C_max * Real.exp (Real.sqrt 3 * L * β) *
          (s ^ 2 + 6 * (Real.sqrt 2 * β + C_a) ^ 2 + 2)) *
        ‖embH1 L hL e (he.of_le (by norm_num))‖ ^ 2 := by
    rw [hΦω_sq]
    dsimp only [Φ_Lp, Φ_j_Lp]
    rw [hnorm_ind φ hφ.continuous]
    simp_rw [hnorm_ind (dirDeriv b _ φ) (continuous_dirDeriv b _ hφ)]
    rw [← Finset.mul_sum, hnorm_e]
    have hstep1 : s ^ 2 * (((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b3 L, ‖φ x‖ ^ 2) +
          ((2 * L) ^ 3)⁻¹ * ∑ j : Fin 3, ∫ x in boxSetND b3 L, ‖dirDeriv b j φ x‖ ^ 2 ≤
        ((2 * L) ^ 3)⁻¹ * C_max * Real.exp (Real.sqrt 3 * L * β) *
          ((s ^ 2 + 6 * (Real.sqrt 2 * β + C_a) ^ 2) * (∫ x in boxSetND b3 L, (e x) ^ 2) +
            2 * ∫ x in boxSetND b3 L, ∑ k : Fin 3, (gradVec e x k) ^ 2) := by
      have ha := mul_le_mul_of_nonneg_left hI0 (by positivity : 0 ≤ s ^ 2 * ((2 * L) ^ 3)⁻¹)
      have hb := mul_le_mul_of_nonneg_left hId (by positivity : 0 ≤ ((2 * L) ^ 3)⁻¹)
      linarith
    have hstep2 : (s ^ 2 + 6 * (Real.sqrt 2 * β + C_a) ^ 2) * (∫ x in boxSetND b3 L, (e x) ^ 2) +
          2 * ∫ x in boxSetND b3 L, ∑ k : Fin 3, (gradVec e x k) ^ 2 ≤
        (s ^ 2 + 6 * (Real.sqrt 2 * β + C_a) ^ 2 + 2) *
          ((∫ x in boxSetND b3 L, (e x) ^ 2) +
            ∫ x in boxSetND b3 L, ∑ k : Fin 3, (gradVec e x k) ^ 2) := by
      nlinarith [sq_nonneg s, sq_nonneg (Real.sqrt 2 * β + C_a)]
    exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))).trans_eq (by ring)
  have hs_le := Real.sqrt_le_sqrt hsq_final
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)] at hs_le
  exact hs_le

/-- Exact Fourier coordinates of a finite `mFourierBasis` linear combination. -/
private lemma repr_finset_sum_mFourier (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ)
    (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        (∑ m ∈ F, a m • UnitAddTorus.mFourierBasis (d := Fin 3) m) n =
      if n ∈ F then a n else 0 := by
  rw [map_sum]
  simp only [map_smul, HilbertBasis.repr_self, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ m ∈ F,
      a m * (lp.single (E := fun _ : Fin 3 → ℤ => ℂ) 2 m (1 : ℂ) : (Fin 3 → ℤ) → ℂ) n =
        if n = m then a m else 0 := fun m _ => by
    by_cases hnm : n = m
    · subst hnm; simp [lp.single_apply]
    · simp [lp.single_apply, hnm]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]

/-- Exact Fourier coordinates of a finite `mFourierLp` linear combination. -/
private lemma repr_finset_sum_mFourierLp (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ)
    (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        (∑ m ∈ F, a m • UnitAddTorus.mFourierLp (d := Fin 3) 2 m) n =
      if n ∈ F then a n else 0 := by
  have heq : (∑ m ∈ F, a m • UnitAddTorus.mFourierLp (d := Fin 3) 2 m) =
      ∑ m ∈ F, a m • UnitAddTorus.mFourierBasis (d := Fin 3) m :=
    Finset.sum_congr rfl fun m _ => by rw [UnitAddTorus.coe_mFourierBasis]
  rw [heq]; exact repr_finset_sum_mFourier F a n

/-- Almost-everywhere evaluation of a finite `mFourierLp` sum in terms of `shiftedModeND`. -/
private lemma ae_finset_sum_mFourier_shiftedMode (b : OrthonormalBasis (Fin 3) ℝ R3)
    {L_fad : ℝ} (hL_fad : 0 < L_fad) (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    ((∑ n ∈ F, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2TorusND 3) :
        UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => conj (halfPhaseND hd3 b L_fad (torusToBoxND b L_fad τ)) *
        ∑ n ∈ F, a n * shiftedModeND hd3 b L_fad n (torusToBoxND b L_fad τ) := by
  have hsum_ae : ∀ (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → L2TorusND 3),
      ((∑ n ∈ S, g n : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun τ => ∑ n ∈ S, (g n : UnitAddTorus (Fin 3) → ℂ) τ := fun S g => by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with τ hτ
      exact hτ
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      filter_upwards [Lp.coeFn_add (g m) (∑ n ∈ s, g n), ih] with τ hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert hm]
  have hterm_ae : ∀ n : Fin 3 → ℤ,
      ((a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2TorusND 3) :
          UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun τ => conj (halfPhaseND hd3 b L_fad (torusToBoxND b L_fad τ)) *
          (a n * shiftedModeND hd3 b L_fad n (torusToBoxND b L_fad τ)) := fun n => by
    filter_upwards [Lp.coeFn_smul (a n) (UnitAddTorus.mFourierLp (d := Fin 3) 2 n),
      UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n] with τ h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, shiftedModeND_torusToBoxND b hL_fad n τ]
    have hmul : conj (halfPhaseND hd3 b L_fad (torusToBoxND b L_fad τ)) *
        halfPhaseND hd3 b L_fad (torusToBoxND b L_fad τ) = 1 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, norm_halfPhaseND]; norm_num
    linear_combination (a n * UnitAddTorus.mFourier n τ) * hmul.symm
  have hall := (ae_ball_iff F.countable_toSet).mpr fun n _ => hterm_ae n
  filter_upwards [hsum_ae F (fun n => a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n), hall]
    with τ hs ha
  rw [hs, Finset.sum_congr rfl ha, ← Finset.mul_sum]

/-- Finite partial sum of squared coordinates in `l2Zd 3` is bounded by `‖w‖²`. -/
private lemma sum_sq_le_norm_sq_l2Zd (F : Finset (Fin 3 → ℤ)) (w : l2Zd 3) :
    ∑ n ∈ F, ‖w n‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hsq : ‖w‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖w n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
    simpa using h
  have hs_s : Summable fun n : Fin 3 → ℤ => ‖w n‖ ^ 2 := by
    simpa using w.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [hsq]
  exact hs_s.sum_le_tsum F (fun _ _ => sq_nonneg _)

/-- Exact smooth + rough weak pairing decomposition on `Q_L` for a finite-Fourier rough CGO wave
`u = (√γ_h)⁻¹ v` paired against a `C²` boundary-vanishing test function `e`. -/
private lemma rough_cgo_weak_pairing_split_3D {L s σ : ℝ} (hL : 0 < L) (hσ : σ ^ 2 = 1)
    (ξ : R3) {γ γ_h : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγh_c2 : ContDiff ℝ 2 γ_h)
    (hγh_pos : ∀ z, 0 < γ_h z)
    (hds_zero : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv b3 j (realCondSqrt γ_h) (boxPoint b3 j (L / 2) y) = 0 ∧
      dirDeriv b3 j (realCondSqrt γ_h) (boxPoint b3 j (-L / 2) y) = 0)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) :
    let b := cgoFrameND hd3 ξ
    let ζ := cgoSignedVec3D ξ s σ
    let v := cgoFinWave3D ξ s (2 * L) σ F c
    let u := fun x => (realCondSqrt γ_h x)⁻¹ * v x
    let φ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ_h x * (e x : ℂ))
    let q_h := liouvillePotentialReal γ_h
    let η_h : R3 → ℂ := fun x => (((γ x - γ_h x) / γ_h x : ℝ) : ℂ)
    let a_h : Fin 3 → R3 → ℂ := fun j x => ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ)
    let G_fun : Fin 3 → R3 → ℂ := fun j x =>
      η_h x * (dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x +
        (Complex.I * evalRND ζ (b j) - a_h j x) * (1 + cgoFinRem3D ξ (2 * L) F c x))
    ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ) =
      (∫ x in boxSetND b3 L, conj (φ x) *
        ∑ n ∈ F, (faddeevSignedEig3D ξ s (2 * L) σ n * c n) *
          shiftedModeND hd3 b (2 * L) n x) +
      (∫ x in boxSetND b3 L, conj (φ x) * (q_h x * (1 + cgoFinRem3D ξ (2 * L) F c x))) +
      ∑ j : Fin 3, ∫ x in boxSetND b3 L,
        (conj (dirDeriv b j φ x) - (Complex.I * evalRND ζ (b j)) * conj (φ x) -
          a_h j x * conj (φ x)) * G_fun j x := by
  intro b ζ v u φ q_h η_h a_h G_fun
  have hsinv_cd : ContDiff ℝ 2 (fun z => (realCondSqrt γ_h z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hγh_pos z)).comp z
      (contDiff_realCondSqrt hγh_c2 hγh_pos).contDiffAt
  have hv_c2 : ContDiff ℝ 2 v := (contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp)
  have hu : ContDiff ℝ 2 u := hsinv_cd.mul hv_c2
  have hb_c2 : ContDiff ℝ 2 (fun z => realCondSqrt γ_h z * (e z : ℂ)) :=
    (contDiff_realCondSqrt hγh_c2 hγh_pos).mul (Complex.ofRealCLM.contDiff.comp he)
  have hφ : ContDiff ℝ 2 φ :=
    Complex.conjCLE.contDiff.comp ((((contDiff_cgoPlaneWaveND ζ).of_le (by simp)).mul
      (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul (Complex.ofRealCLM.contDiff.comp he))
  have hηh_cont : Continuous η_h :=
    Complex.continuous_ofReal.comp
      ((hγ.continuous.sub hγh_c2.continuous).div hγh_c2.continuous fun z => (hγh_pos z).ne')
  have hah_cont : ∀ j : Fin 3, Continuous (a_h j) := fun j =>
    Complex.continuous_ofReal.comp
      (((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
        (hγh_c2.continuous_fderiv (by norm_num))).div
        (continuous_const.mul hγh_c2.continuous) fun z => (mul_pos zero_lt_two (hγh_pos z)).ne')
  have hG_cont : ∀ j : Fin 3, Continuous (G_fun j) := fun j =>
    hηh_cont.mul ((continuous_dirDeriv b j ((contDiff_cgoFinRem3D ξ (2 * L) F c).of_le
      (by simp))).add ((continuous_const.sub (hah_cont j)).mul
        (continuous_const.add (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous)))
  have hI_smooth :
      ∫ x in boxSetND b3 L, (γ_h x : ℂ) *
          ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ) =
        (∫ x in boxSetND b3 L, conj (φ x) *
          ∑ n ∈ F, (faddeevSignedEig3D ξ s (2 * L) σ n * c n) *
            shiftedModeND hd3 b (2 * L) n x) +
        ∫ x in boxSetND b3 L, conj (φ x) * (q_h x * (1 + cgoFinRem3D ξ (2 * L) F c x)) := by
    have hliouv := liouville_bilin_identity_C hL hγh_c2 hγh_pos hds_zero hv_c2 hb_c2
    have hlhs_eq :
        (∫ x in boxSetND b3 L, (γ_h x : ℂ) *
          ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ)) =
        ∫ x in boxSetND b3 L,
          ∑ i : Fin 3, ∑ j : Fin 3,
            anisoRealToC (isoMat3 γ_h) x i j *
              dirDeriv b3 i (fun z => (realCondSqrt γ_h z)⁻¹ * v z) x *
              dirDeriv b3 j (fun z => (realCondSqrt γ_h z)⁻¹ *
                (realCondSqrt γ_h z * (e z : ℂ))) x := by
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      have hsimp : (fun z => (realCondSqrt γ_h z)⁻¹ * (realCondSqrt γ_h z * (e z : ℂ))) =
          fun z => (e z : ℂ) := by
        funext z; rw [← mul_assoc, inv_mul_cancel₀ (realCondSqrt_ne_zero hγh_pos z), one_mul]
      rw [hsimp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hde : dirDeriv b3 i (fun z => (e z : ℂ)) x = (fderiv ℝ e x (b3 i) : ℂ) := by
        unfold dirDeriv
        have hc := Complex.ofRealCLM.hasFDerivAt.comp x
          (he.differentiable (by norm_num) x).hasFDerivAt
        change fderiv ℝ (Complex.ofRealCLM ∘ e) x (b3 i) = _
        rw [hc.fderiv]; rfl
      have hinner : ∀ j : Fin 3,
          anisoRealToC (isoMat3 γ_h) x i j *
            dirDeriv b3 i (fun z => (realCondSqrt γ_h z)⁻¹ * v z) x *
            dirDeriv b3 j (fun z => (e z : ℂ)) x =
          if j = i then (γ_h x : ℂ) * (dirDeriv b3 i u x * (fderiv ℝ e x (b3 i) : ℂ))
          else 0 := fun j => by
        unfold anisoRealToC isoMat3
        by_cases hji : j = i
        · subst hji; simp [hde, u]; ring
        · have hij : i ≠ j := Ne.symm hji; simp [hji, hij]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hgr := box_greens_first_identity_ND b3 hL hb_c2 hv_c2
    have hflux0 : boxOutwardFluxND b3 L (fun z => realCondSqrt γ_h z * (e z : ℂ)) v = 0 := by
      unfold boxOutwardFluxND
      refine Finset.sum_eq_zero fun k _ => ?_
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      have ⟨hp, hm⟩ := hbe k y hy
      simp [hp, hm]
    rw [hflux0] at hgr
    have hi_lap : IntegrableOn (fun x => (realCondSqrt γ_h x * (e x : ℂ)) * laplacian v x)
        (boxSetND b3 L) volume := by
      have hl_c : Continuous (laplacian v) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 v)]
        exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hv_c2
      exact integrableOn_boxSetND_of_continuous b3 L (hb_c2.continuous.mul hl_c)
    have hi_grd : IntegrableOn (fun x => ∑ j : Fin 3,
        dirDeriv b3 j (fun z => realCondSqrt γ_h z * (e z : ℂ)) x * dirDeriv b3 j v x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (continuous_finsetSum _ fun j _ =>
          (continuous_dirDeriv b3 j hb_c2).mul (continuous_dirDeriv b3 j hv_c2))
    rw [integral_add hi_lap hi_grd] at hgr
    have hgrd_eq : (∫ x in boxSetND b3 L, ∑ j : Fin 3,
          dirDeriv b3 j v x * dirDeriv b3 j (fun z => realCondSqrt γ_h z * (e z : ℂ)) x) =
        -(∫ x in boxSetND b3 L, (realCondSqrt γ_h x * (e x : ℂ)) * laplacian v x) := by
      have hcomm : (∫ x in boxSetND b3 L, ∑ j : Fin 3,
            dirDeriv b3 j v x * dirDeriv b3 j (fun z => realCondSqrt γ_h z * (e z : ℂ)) x) =
          ∫ x in boxSetND b3 L, ∑ j : Fin 3,
            dirDeriv b3 j (fun z => realCondSqrt γ_h z * (e z : ℂ)) x * dirDeriv b3 j v x :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
          Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]; exact eq_neg_of_add_eq_zero_right hgr
    rw [hlhs_eq, hliouv, hgrd_eq, ← integral_neg]
    congr 1
    · refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [laplacian_cgoFinWave3D ξ s (2 * L) σ hσ F c x]
      have hcc : conj (φ x) = cgoPlaneWaveND ζ x * realCondSqrt γ_h x * (e x : ℂ) := star_star _
      rw [hcc]; ring
    · refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      have hcc : conj (φ x) = cgoPlaneWaveND ζ x * realCondSqrt γ_h x * (e x : ℂ) := star_star _
      rw [hcc]; dsimp only [v, cgoFinWave3D, q_h]; ring
  have hI_rough :
      ∫ x in boxSetND b3 L, ((γ x - γ_h x : ℝ) : ℂ) *
          ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ) =
        ∑ j : Fin 3, ∫ x in boxSetND b3 L,
          (conj (dirDeriv b j φ x) - (Complex.I * evalRND ζ (b j)) * conj (φ x) -
            a_h j x * conj (φ x)) * G_fun j x := by
    have hi_g : ∀ j : Fin 3, IntegrableOn (fun x : R3 =>
        (conj (dirDeriv b j φ x) - (Complex.I * evalRND ζ (b j)) * conj (φ x) -
          a_h j x * conj (φ x)) * G_fun j x) (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L
        ((((Complex.continuous_conj.comp (continuous_dirDeriv b j hφ)).sub
          (continuous_const.mul (Complex.continuous_conj.comp hφ.continuous))).sub
          ((hah_cont j).mul (Complex.continuous_conj.comp hφ.continuous))).mul (hG_cont j))
    rw [← integral_finsetSum Finset.univ fun j _ => hi_g j]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    have horth : ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ) =
        ∑ j : Fin 3, dirDeriv b j u x * (fderiv ℝ e x (b j) : ℂ) :=
      sum_clm_mul_orthonormal b3 b (fderiv ℝ u x) (Complex.ofRealCLM.comp (fderiv ℝ e x))
    rw [horth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpw_d := (contDiff_cgoPlaneWaveND ζ).differentiable (by simp) x
    have hsh_d := (contDiff_realCondSqrt hγh_c2 hγh_pos).differentiable (by norm_num) x
    have hsh_dir : dirDeriv b j (realCondSqrt γ_h) x = a_h j x * realCondSqrt γ_h x := by
      have hs_at := Real.hasDerivAt_sqrt (hγh_pos x).ne'
      have hc := (Complex.ofRealCLM.hasFDerivAt.comp (γ_h x) hs_at.hasFDerivAt).comp x
        (hγh_c2.differentiable (by norm_num) x).hasFDerivAt
      have hfun : realCondSqrt γ_h = (Complex.ofRealCLM ∘ Real.sqrt) ∘ γ_h := by funext z; rfl
      unfold dirDeriv
      rw [hfun, hc.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply, a_h]
      norm_cast
      have hsp : Real.sqrt (γ_h x) ≠ 0 := (Real.sqrt_pos.mpr (hγh_pos x)).ne'
      field_simp [hsp, (hγh_pos x).ne']
      rw [Real.sq_sqrt (hγh_pos x).le]
    have hdu_eq : dirDeriv b j u x =
        (realCondSqrt γ_h x)⁻¹ * cgoPlaneWaveND ζ x *
          (dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x +
            (Complex.I * evalRND ζ (b j) - a_h j x) * (1 + cgoFinRem3D ξ (2 * L) F c x)) := by
      have hsinv_dir : dirDeriv b j (fun z => (realCondSqrt γ_h z)⁻¹) x =
          -a_h j x * (realCondSqrt γ_h x)⁻¹ := by
        have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(realCondSqrt γ_h x ^ 2)⁻¹)
            (realCondSqrt γ_h x) := hasDerivAt_inv (realCondSqrt_ne_zero hγh_pos x)
        have h2 := (h1.hasFDerivAt.restrictScalars ℝ).comp x hsh_d.hasFDerivAt
        unfold dirDeriv
        change fderiv ℝ ((fun w : ℂ => w⁻¹) ∘ realCondSqrt γ_h) x (b j) = _
        rw [h2.fderiv]
        simp only [ContinuousLinearMap.comp_apply]
        change dirDeriv b j (realCondSqrt γ_h) x * (-(realCondSqrt γ_h x ^ 2)⁻¹) = _
        rw [hsh_dir]
        have hne := realCondSqrt_ne_zero hγh_pos x
        field_simp [hne]
      have hrem_d := (contDiff_cgoFinRem3D ξ (2 * L) F c).differentiable (by simp) x
      have h1rem_d : DifferentiableAt ℝ (fun z => 1 + cgoFinRem3D ξ (2 * L) F c z) x :=
        (differentiableAt_const (1 : ℂ)).add hrem_d
      have hdv_eq : dirDeriv b j v x =
          cgoPlaneWaveND ζ x * (dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x +
            Complex.I * evalRND ζ (b j) * (1 + cgoFinRem3D ξ (2 * L) F c x)) := by
        change dirDeriv b j (fun z => cgoPlaneWaveND ζ z * (1 + cgoFinRem3D ξ (2 * L) F c z)) x = _
        rw [dirDeriv_mul b j hpw_d h1rem_d, dirDeriv_cgoPlaneWaveND b j ζ x]
        have hd1 : dirDeriv b j (fun z => (1 : ℂ) + cgoFinRem3D ξ (2 * L) F c z) x =
            dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x := by
          unfold dirDeriv
          have hc := (hasFDerivAt_const (1 : ℂ) x).add hrem_d.hasFDerivAt
          change fderiv ℝ ((fun _ : R3 => (1 : ℂ)) + cgoFinRem3D ξ (2 * L) F c) x (b j) = _
          rw [hc.fderiv]; simp
        rw [hd1]; ring
      change dirDeriv b j (fun z => (realCondSqrt γ_h z)⁻¹ * v z) x = _
      rw [dirDeriv_mul b j (hsinv_cd.differentiable (by norm_num) x)
        (hv_c2.differentiable (by norm_num) x), hsinv_dir, hdv_eq]
      dsimp only [v, cgoFinWave3D]; ring
    have htest_eq :
        conj (dirDeriv b j φ x) - (Complex.I * evalRND ζ (b j)) * conj (φ x) -
            a_h j x * conj (φ x) =
          cgoPlaneWaveND ζ x * realCondSqrt γ_h x * (fderiv ℝ e x (b j) : ℂ) := by
      have hec_d : DifferentiableAt ℝ (fun z => (e z : ℂ)) x :=
        (Complex.ofRealCLM.contDiff.comp he).differentiable (by norm_num) x
      have hpw_sh_d : DifferentiableAt ℝ (fun z => cgoPlaneWaveND ζ z * realCondSqrt γ_h z) x :=
        hpw_d.mul hsh_d
      have hφ_in : ContDiff ℝ 1 (fun z => cgoPlaneWaveND ζ z * realCondSqrt γ_h z * (e z : ℂ)) :=
        ((((contDiff_cgoPlaneWaveND ζ).of_le (by simp)).mul
          (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul (Complex.ofRealCLM.contDiff.comp he)).of_le
          (by norm_num)
      have hconj_d : dirDeriv b j φ x =
          conj (dirDeriv b j (fun z => cgoPlaneWaveND ζ z * realCondSqrt γ_h z * (e z : ℂ)) x) :=
        dirDeriv_conj_eq b j hφ_in x
      rw [hconj_d, starRingEnd_self_apply,
        show conj (φ x) = cgoPlaneWaveND ζ x * realCondSqrt γ_h x * (e x : ℂ) from
          starRingEnd_self_apply _,
        dirDeriv_mul b j hpw_sh_d hec_d, dirDeriv_mul b j hpw_d hsh_d,
        dirDeriv_cgoPlaneWaveND b j ζ x, hsh_dir]
      have hde : dirDeriv b j (fun z => (e z : ℂ)) x = (fderiv ℝ e x (b j) : ℂ) := by
        unfold dirDeriv
        have hc := Complex.ofRealCLM.hasFDerivAt.comp x
          (he.differentiable (by norm_num) x).hasFDerivAt
        change fderiv ℝ (Complex.ofRealCLM ∘ e) x (b j) = _
        rw [hc.fderiv]; rfl
      rw [hde]; ring
    have hsh_sq : realCondSqrt γ_h x * realCondSqrt γ_h x = (γ_h x : ℂ) := by
      unfold realCondSqrt; norm_cast; exact Real.mul_self_sqrt (hγh_pos x).le
    have hdiff_eq : ((γ x - γ_h x : ℝ) : ℂ) = (γ_h x : ℂ) * η_h x := by
      dsimp only [η_h]; norm_cast; field_simp [(hγh_pos x).ne']
    rw [hdu_eq, htest_eq, hdiff_eq]
    dsimp only [G_fun]
    have hne := realCondSqrt_ne_zero hγh_pos x
    rw [← hsh_sq]
    field_simp [hne]
  have hlhs_split :
      (∫ x in boxSetND b3 L, (γ x : ℂ) *
          ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ)) =
        (∫ x in boxSetND b3 L, (γ_h x : ℂ) *
          ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ)) +
        ∫ x in boxSetND b3 L, ((γ x - γ_h x : ℝ) : ℂ) *
          ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ) := by
    have hsum_c : Continuous (fun x => ∑ k : Fin 3,
        dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ)) :=
      continuous_finsetSum _ fun k _ =>
        (continuous_dirDeriv b3 k hu).mul
          (Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
            (he.continuous_fderiv (by norm_num))))
    have hi1 : IntegrableOn (fun x : R3 => (γ_h x : ℂ) *
        ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_ofReal.comp hγh_c2.continuous).mul hsum_c)
    have hi2 : IntegrableOn (fun x : R3 => ((γ x - γ_h x : ℝ) : ℂ) *
        ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_ofReal.comp (hγ.continuous.sub hγh_c2.continuous)).mul hsum_c)
    rw [← integral_add hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by push_cast; ring
  rw [hlhs_split, hI_smooth, hI_rough]

/-- Normal derivative of `√(mollify3D h γ)` vanishes on all 6 faces of `∂(boxSetND b3 L)`
whenever `γ = 1` outside `X ⊆ closedBall 0 R` and `R + √3 * h < L / 2`. -/
lemma mollify3D_bdry_dirDeriv_zero {X : Set R3} {R L h : ℝ} (hL : 0 < L) (hh : 0 < h)
    (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRh : R + Real.sqrt 3 * h < L / 2)
    {γ : R3 → ℝ} (hsupp : tsupport (fun z => γ z - 1) ⊆ X)
    (j : Fin 3) (y : Fin 2 → ℝ) (_hy : y ∈ boxCube 2 L) :
    dirDeriv b3 j (realCondSqrt (mollify3D h γ)) (boxPoint b3 j (L / 2) y) = 0 ∧
    dirDeriv b3 j (realCondSqrt (mollify3D h γ)) (boxPoint b3 j (-L / 2) y) = 0 := by
  have hgt : ∀ x : R3, L / 2 ≤ ‖x‖ → dirDeriv b3 j (realCondSqrt (mollify3D h γ)) x = 0 := by
    intro x hx
    have hgt' : R + Real.sqrt 3 * h < ‖x‖ := by linarith
    have hev : mollify3D h γ =ᶠ[𝓝 x] Function.const R3 (1 : ℝ) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt'] with z hz
      exact mollify3D_eq_one_outside hh hXsub hsupp hz
    have hev_s : realCondSqrt (mollify3D h γ) =ᶠ[𝓝 x] Function.const R3 (1 : ℂ) := by
      filter_upwards [hev] with z hz
      simp [realCondSqrt, hz]
    unfold dirDeriv
    rw [hev_s.fderiv_eq, fderiv_const]; simp
  have hnorm_p : L / 2 ≤ ‖boxPoint b3 j (L / 2) y‖ := by
    have h1 : |⟪b3 j, boxPoint b3 j (L / 2) y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j (L / 2) y‖ :=
      abs_real_inner_le_norm _ _
    rw [boxPoint_inner_same b3 j (L / 2) y, abs_of_pos (half_pos hL), b3.orthonormal.1 j,
      one_mul] at h1
    exact h1
  have hnorm_m : L / 2 ≤ ‖boxPoint b3 j (-L / 2) y‖ := by
    have h1 : |⟪b3 j, boxPoint b3 j (-L / 2) y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j (-L / 2) y‖ :=
      abs_real_inner_le_norm _ _
    rw [boxPoint_inner_same b3 j (-L / 2) y, b3.orthonormal.1 j, one_mul] at h1
    rwa [show |-L / 2| = L / 2 by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]] at h1
  exact ⟨hgt _ hnorm_p, hgt _ hnorm_m⟩

/-- Abstract operator-norm bounds for the weighted `l2Zd 3` rough CGO contraction `T` and source
`b_src` at scale `h = s⁻¹`. -/
private lemma rough_cgo_op_norm_bounds_3D {L c_min M₁ L₁ α s : ℝ}
    (hs1 : 1 ≤ s) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (B_repr : L2TorusND 3 →L[ℂ] l2Zd 3) (B_symm : l2Zd 3 →L[ℂ] L2TorusND 3)
    (hBrepr_norm : ∀ f, ‖B_repr f‖ = ‖f‖) (hBsymm_norm : ∀ w, ‖B_symm w‖ = ‖w‖)
    (D_inv_ω : l2Zd 3 →L[ℂ] l2Zd 3) (hDinv : ‖D_inv_ω‖ ≤ s⁻¹)
    (D_deriv : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3)) (hDderiv : ∀ j, ‖D_deriv j‖ ≤ 1)
    (D_q : l2Zd 3 →L[ℂ] l2Zd 3)
    (hDq_norm : ‖D_q‖ ≤ max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2))
    (D_div : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3)) (hDdiv_norm : ∀ j, ‖D_div j‖ ≤ max (12 * L) 7 * s)
    (M_q : L2TorusND 3 →L[ℂ] L2TorusND 3)
    (hMq_norm : ‖M_q‖ ≤ ((105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α +
      3 * M₁ ^ 2 / (4 * c_min ^ 2)) * s ^ (1 - α))
    (M_η : L2TorusND 3 →L[ℂ] L2TorusND 3)
    (hMη_norm : ‖M_η‖ ≤ ((2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)) * s ^ (-(1 + α)))
    (M_a : Fin 3 → (L2TorusND 3 →L[ℂ] L2TorusND 3))
    (hMa_norm : ∀ j, ‖M_a j‖ ≤ Real.sqrt 3 * M₁ / (2 * c_min))
    (ζ_j : Fin 3 → ℂ) (hζj_le : ∀ j, ‖ζ_j j‖ ≤ 2 * Real.sqrt 2 * s)
    (src_one : L2TorusND 3) (hsrc_one_norm : ‖src_one‖ ≤ 1) :
    let ψ_op := B_symm.comp D_inv_ω
    let dψ_op := fun j => B_symm.comp (D_deriv j)
    let F_lin := fun j => M_η.comp (dψ_op j + ((Complex.I * ζ_j j) • ψ_op - (M_a j).comp ψ_op))
    let T := -(D_q.comp (B_repr.comp (M_q.comp ψ_op)) +
      ∑ j : Fin 3, ((D_div j).comp (B_repr.comp (F_lin j)) -
        D_q.comp (B_repr.comp ((M_a j).comp (F_lin j)))))
    let src_q := M_q src_one
    let F_0 := fun j => M_η ((Complex.I * ζ_j j) • src_one - M_a j src_one)
    let b_src := -(D_q (B_repr src_q) +
      ∑ j : Fin 3, (D_div j (B_repr (F_0 j)) - D_q (B_repr (M_a j (F_0 j)))))
    ‖T‖ ≤ roughCgoContrConst3D L c_min M₁ L₁ α * s ^ (-α) ∧
    ‖b_src‖ ≤ roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α) := by
  intro ψ_op dψ_op F_lin T src_q F_0 b_src
  have hs : 0 < s := by linarith
  have hh1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  set C_Dq : ℝ := max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2)
  set C_Ddiv : ℝ := max (12 * L) 7
  set C_q : ℝ := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  set C_η : ℝ := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  set C_a : ℝ := Real.sqrt 3 * M₁ / (2 * c_min)
  have hCDq_nn : 0 ≤ C_Dq := le_trans (Real.sqrt_nonneg 2) (le_max_right _ _)
  have hCDdiv_nn : 0 ≤ C_Ddiv := le_trans (by norm_num : (0 : ℝ) ≤ 7) (le_max_right _ _)
  have hCq_nn : 0 ≤ C_q := by positivity
  have hCη_nn : 0 ≤ C_η := by positivity
  have hCa_nn : 0 ≤ C_a := by positivity
  have hBrepr_op : ‖B_repr‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by rw [one_mul, hBrepr_norm]
  have hBsymm_op : ‖B_symm‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by rw [one_mul, hBsymm_norm]
  have hψ_norm : ‖ψ_op‖ ≤ s⁻¹ := by
    calc ‖B_symm.comp D_inv_ω‖ ≤ ‖B_symm‖ * ‖D_inv_ω‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * s⁻¹ := mul_le_mul hBsymm_op hDinv (norm_nonneg _) zero_le_one
      _ = s⁻¹ := one_mul _
  have hdψ_norm : ∀ j : Fin 3, ‖dψ_op j‖ ≤ 1 := fun j => by
    calc ‖B_symm.comp (D_deriv j)‖
        ≤ ‖B_symm‖ * ‖D_deriv j‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * 1 := mul_le_mul hBsymm_op (hDderiv j) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul _
  have hFlin_norm : ∀ j : Fin 3,
      ‖F_lin j‖ ≤ C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a) := fun j => by
    have h1 : ‖(Complex.I * ζ_j j) • ψ_op‖ ≤ 2 * Real.sqrt 2 := by
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
      calc ‖ζ_j j‖ * ‖ψ_op‖ ≤ (2 * Real.sqrt 2 * s) * s⁻¹ :=
            mul_le_mul (hζj_le j) hψ_norm (norm_nonneg _) (by positivity)
        _ = 2 * Real.sqrt 2 := by field_simp [hs.ne']
    have h2 : ‖(M_a j).comp ψ_op‖ ≤ C_a := by
      calc ‖(M_a j).comp ψ_op‖ ≤ ‖M_a j‖ * ‖ψ_op‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C_a * s⁻¹ := mul_le_mul (hMa_norm j) hψ_norm (norm_nonneg _) hCa_nn
        _ ≤ C_a * 1 := mul_le_mul_of_nonneg_left hh1 hCa_nn
        _ = C_a := mul_one _
    have h3 : ‖dψ_op j + ((Complex.I * ζ_j j) • ψ_op - (M_a j).comp ψ_op)‖ ≤
        1 + 2 * Real.sqrt 2 + C_a := by
      have ha := norm_add_le (dψ_op j) ((Complex.I * ζ_j j) • ψ_op - (M_a j).comp ψ_op)
      have hb := norm_sub_le ((Complex.I * ζ_j j) • ψ_op) ((M_a j).comp ψ_op)
      linarith [hdψ_norm j]
    calc ‖F_lin j‖ ≤ ‖M_η‖ * ‖dψ_op j + ((Complex.I * ζ_j j) • ψ_op - (M_a j).comp ψ_op)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a) :=
          mul_le_mul hMη_norm h3 (norm_nonneg _) (by positivity)
  have hs_pow1 : s ^ (1 - α) * s⁻¹ = s ^ (-α) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring
  have hs_pow2 : s * s ^ (-(1 + α)) = s ^ (-α) := by
    calc s * s ^ (-(1 + α)) = s ^ (1 : ℝ) * s ^ (-(1 + α)) := by rw [Real.rpow_one]
      _ = s ^ (1 + -(1 + α)) := (Real.rpow_add hs _ _).symm
      _ = s ^ (-α) := by congr 1; ring
  have hs_pow3 : s * s ^ (-α) = s ^ (1 - α) := by
    calc s * s ^ (-α) = s ^ (1 : ℝ) * s ^ (-α) := by rw [Real.rpow_one]
      _ = s ^ (1 + -α) := (Real.rpow_add hs _ _).symm
      _ = s ^ (1 - α) := by rw [← sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · dsimp only [T]
    rw [norm_neg]
    have hT1 : ‖D_q.comp (B_repr.comp (M_q.comp ψ_op))‖ ≤ C_Dq * C_q * s ^ (-α) := by
      have h1 : ‖M_q.comp ψ_op‖ ≤ C_q * s ^ (-α) := by
        calc ‖M_q.comp ψ_op‖ ≤ ‖M_q‖ * ‖ψ_op‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (C_q * s ^ (1 - α)) * s⁻¹ :=
              mul_le_mul hMq_norm hψ_norm (norm_nonneg _) (by positivity)
          _ = C_q * s ^ (-α) := by rw [mul_assoc, hs_pow1]
      have h2 : ‖B_repr.comp (M_q.comp ψ_op)‖ ≤ C_q * s ^ (-α) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          ((mul_le_mul hBrepr_op h1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      calc ‖D_q.comp (B_repr.comp (M_q.comp ψ_op))‖
          ≤ ‖D_q‖ * ‖B_repr.comp (M_q.comp ψ_op)‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ C_Dq * (C_q * s ^ (-α)) := mul_le_mul hDq_norm h2 (norm_nonneg _) hCDq_nn
        _ = C_Dq * C_q * s ^ (-α) := by ring
    have hT2 : ∀ j : Fin 3,
        ‖(D_div j).comp (B_repr.comp (F_lin j)) -
          D_q.comp (B_repr.comp ((M_a j).comp (F_lin j)))‖ ≤
        (C_Ddiv + C_Dq * C_a) * C_η * (1 + 2 * Real.sqrt 2 + C_a) * s ^ (-α) := fun j => by
      have ha : ‖(D_div j).comp (B_repr.comp (F_lin j))‖ ≤
          C_Ddiv * s * (C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a)) := by
        have hbf : ‖B_repr.comp (F_lin j)‖ ≤
            C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hBrepr_op (hFlin_norm j) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hDdiv_norm j) hbf (norm_nonneg _) (by positivity))
      have hb : ‖D_q.comp (B_repr.comp ((M_a j).comp (F_lin j)))‖ ≤
          C_Dq * C_a * s * (C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a)) := by
        have hma : ‖(M_a j).comp (F_lin j)‖ ≤
            C_a * (C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a)) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (hMa_norm j) (hFlin_norm j) (norm_nonneg _) hCa_nn)
        have hbf : ‖B_repr.comp ((M_a j).comp (F_lin j))‖ ≤
            C_a * (C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a)) :=
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            ((mul_le_mul hBrepr_op hma (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
        have hdq := (ContinuousLinearMap.opNorm_comp_le D_q _).trans
          (mul_le_mul hDq_norm hbf (norm_nonneg _) hCDq_nn)
        have hle1 : C_Dq * C_a ≤ C_Dq * C_a * s :=
          le_mul_of_one_le_right (mul_nonneg hCDq_nn hCa_nn) hs1
        calc _ ≤ C_Dq * C_a * (C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a)) :=
              hdq.trans_eq (by ring)
          _ ≤ C_Dq * C_a * s * (C_η * s ^ (-(1 + α)) * (1 + 2 * Real.sqrt 2 + C_a)) :=
              mul_le_mul_of_nonneg_right hle1 (by positivity)
      calc _ ≤ ‖(D_div j).comp (B_repr.comp (F_lin j))‖ +
            ‖D_q.comp (B_repr.comp ((M_a j).comp (F_lin j)))‖ := norm_sub_le _ _
        _ ≤ (C_Ddiv + C_Dq * C_a) * C_η * (1 + 2 * Real.sqrt 2 + C_a) * (s * s ^ (-(1 + α))) :=
            (add_le_add ha hb).trans_eq (by ring)
        _ = _ := by rw [hs_pow2]
    have hsum := (norm_sum_le Finset.univ fun j : Fin 3 =>
        (D_div j).comp (B_repr.comp (F_lin j)) -
          D_q.comp (B_repr.comp ((M_a j).comp (F_lin j)))).trans
      (Finset.sum_le_sum fun j _ => hT2 j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    have htot := (norm_add_le _ _).trans (add_le_add hT1 hsum)
    refine htot.trans_eq ?_
    unfold roughCgoContrConst3D; dsimp only [C_Dq, C_Ddiv, C_q, C_η, C_a]; ring
  · dsimp only [b_src]
    rw [norm_neg]
    have hb1 : ‖D_q (B_repr src_q)‖ ≤ C_Dq * C_q * s ^ (1 - α) := by
      have hsq : ‖src_q‖ ≤ C_q * s ^ (1 - α) :=
        (M_q.le_opNorm src_one).trans
          ((mul_le_mul hMq_norm hsrc_one_norm (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
      calc ‖D_q (B_repr src_q)‖ ≤ ‖D_q‖ * ‖B_repr src_q‖ := D_q.le_opNorm _
        _ = ‖D_q‖ * ‖src_q‖ := by rw [hBrepr_norm]
        _ ≤ C_Dq * (C_q * s ^ (1 - α)) := mul_le_mul hDq_norm hsq (norm_nonneg _) hCDq_nn
        _ = C_Dq * C_q * s ^ (1 - α) := by ring
    have hb2 : ∀ j : Fin 3,
        ‖D_div j (B_repr (F_0 j)) - D_q (B_repr (M_a j (F_0 j)))‖ ≤
        (C_Ddiv + C_Dq * C_a) * C_η * (2 * Real.sqrt 2 + C_a) * s ^ (1 - α) := fun j => by
      have hF0 : ‖F_0 j‖ ≤ C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α) := by
        have h1 : ‖(Complex.I * ζ_j j) • src_one‖ ≤ 2 * Real.sqrt 2 * s := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul]
          exact (mul_le_mul (hζj_le j) hsrc_one_norm (norm_nonneg _) (by positivity)).trans_eq
            (mul_one _)
        have h2 : ‖M_a j src_one‖ ≤ C_a * s := by
          have ha := ((M_a j).le_opNorm src_one).trans
            ((mul_le_mul (hMa_norm j) hsrc_one_norm (norm_nonneg _) hCa_nn).trans_eq (mul_one _))
          exact ha.trans (le_mul_of_one_le_right hCa_nn hs1)
        have h3 : ‖(Complex.I * ζ_j j) • src_one - M_a j src_one‖ ≤ (2 * Real.sqrt 2 + C_a) * s :=
          (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        calc ‖F_0 j‖ ≤ ‖M_η‖ * ‖(Complex.I * ζ_j j) • src_one - M_a j src_one‖ := M_η.le_opNorm _
          _ ≤ (C_η * s ^ (-(1 + α))) * ((2 * Real.sqrt 2 + C_a) * s) :=
              mul_le_mul hMη_norm h3 (norm_nonneg _) (by positivity)
          _ = C_η * (2 * Real.sqrt 2 + C_a) * (s * s ^ (-(1 + α))) := by ring
          _ = C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α) := by rw [hs_pow2]
      have ha : ‖D_div j (B_repr (F_0 j))‖ ≤
          C_Ddiv * s * (C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α)) := by
        calc ‖D_div j (B_repr (F_0 j))‖ ≤ ‖D_div j‖ * ‖B_repr (F_0 j)‖ := (D_div j).le_opNorm _
          _ = ‖D_div j‖ * ‖F_0 j‖ := by rw [hBrepr_norm]
          _ ≤ (C_Ddiv * s) * (C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α)) :=
              mul_le_mul (hDdiv_norm j) hF0 (norm_nonneg _) (by positivity)
      have hb : ‖D_q (B_repr (M_a j (F_0 j)))‖ ≤
          C_Dq * C_a * s * (C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α)) := by
        have hma : ‖M_a j (F_0 j)‖ ≤ C_a * (C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α)) :=
          ((M_a j).le_opNorm _).trans (mul_le_mul (hMa_norm j) hF0 (norm_nonneg _) hCa_nn)
        have hdq : ‖D_q (B_repr (M_a j (F_0 j)))‖ ≤
            C_Dq * C_a * (C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α)) := by
          calc ‖D_q (B_repr (M_a j (F_0 j)))‖ ≤ ‖D_q‖ * ‖B_repr (M_a j (F_0 j))‖ := D_q.le_opNorm _
            _ = ‖D_q‖ * ‖M_a j (F_0 j)‖ := by rw [hBrepr_norm]
            _ ≤ C_Dq * (C_a * (C_η * (2 * Real.sqrt 2 + C_a) * s ^ (-α))) :=
                mul_le_mul hDq_norm hma (norm_nonneg _) hCDq_nn
            _ = _ := by ring
        have hle1 : C_Dq * C_a ≤ C_Dq * C_a * s :=
          le_mul_of_one_le_right (mul_nonneg hCDq_nn hCa_nn) hs1
        exact hdq.trans (mul_le_mul_of_nonneg_right hle1 (by positivity))
      calc _ ≤ ‖D_div j (B_repr (F_0 j))‖ + ‖D_q (B_repr (M_a j (F_0 j)))‖ := norm_sub_le _ _
        _ ≤ (C_Ddiv + C_Dq * C_a) * C_η * (2 * Real.sqrt 2 + C_a) * (s * s ^ (-α)) :=
            (add_le_add ha hb).trans_eq (by ring)
        _ = _ := by rw [hs_pow3]
    have hsum := (norm_sum_le Finset.univ fun j : Fin 3 =>
        D_div j (B_repr (F_0 j)) - D_q (B_repr (M_a j (F_0 j)))).trans
      (Finset.sum_le_sum fun j _ => hb2 j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    have htot := (norm_add_le _ _).trans (add_le_add hb1 hsum)
    refine htot.trans_eq ?_
    unfold roughCgoSrcConst3D; dsimp only [C_Dq, C_Ddiv, C_q, C_η, C_a]; ring

/-- Exact weak-pairing identity linking `∫_{Q_L} γ ∇u · ∇e` to the weighted `l2Zd 3` residual
`inner ℂ Φ_ω (D_lam_div_ω2 ((w_F - T w_F) - b_src))` for any finite Fourier set `F`. -/
private lemma rough_cgo_pair_inner_eq_3D {L s σ : ℝ} (hL : 0 < L) (hs : 0 < s) (hσ : σ ^ 2 = 1)
    (ξ : R3) {γ γ_h : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγh_c2 : ContDiff ℝ 2 γ_h)
    (hγh_pos : ∀ z, 0 < γ_h z)
    (hds_zero : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv b3 j (realCondSqrt γ_h) (boxPoint b3 j (L / 2) y) = 0 ∧
      dirDeriv b3 j (realCondSqrt γ_h) (boxPoint b3 j (-L / 2) y) = 0)
    (D_inv_ω : l2Zd 3 →L[ℂ] l2Zd 3)
    (hDinv : ∀ w n, D_inv_ω w n = ((roughWeight3D ξ s L n : ℝ) : ℂ)⁻¹ * w n)
    (D_deriv : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3))
    (hDderiv : ∀ j w n, D_deriv j w n =
      (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) / (roughWeight3D ξ s L n : ℂ)) * w n)
    (D_q : l2Zd 3 →L[ℂ] l2Zd 3)
    (hDq : ∀ w n, D_q w n =
      ((roughWeight3D ξ s L n : ℂ) / faddeevSignedEig3D ξ s (2 * L) σ n) * w n)
    (D_div : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3))
    (hDdiv : ∀ j w n, D_div j w n =
      ((roughWeight3D ξ s L n : ℂ) * (-Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) -
        Complex.I * evalRND (cgoSignedVec3D ξ s σ) (cgoFrameND hd3 ξ j)) /
        faddeevSignedEig3D ξ s (2 * L) σ n) * w n)
    (D_lam_div_ω2 : l2Zd 3 →L[ℂ] l2Zd 3)
    (hDlam : ∀ w n, D_lam_div_ω2 w n =
      (faddeevSignedEig3D ξ s (2 * L) σ n / (roughWeight3D ξ s L n : ℂ) ^ 2) * w n)
    (M_q : L2TorusND 3 →L[ℂ] L2TorusND 3)
    (hMq : ∀ f, (M_q f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => liouvillePotentialReal γ_h (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ) *
        (f : UnitAddTorus (Fin 3) → ℂ) τ)
    (M_η : L2TorusND 3 →L[ℂ] L2TorusND 3)
    (hMη : ∀ f, (M_η f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => (((γ (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ) -
          γ_h (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)) /
          γ_h (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ) : ℝ) : ℂ) *
        (f : UnitAddTorus (Fin 3) → ℂ) τ)
    (M_a : Fin 3 → (L2TorusND 3 →L[ℂ] L2TorusND 3))
    (hMa : ∀ j f, (M_a j f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => ((fderiv ℝ γ_h (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ) (cgoFrameND hd3 ξ j) /
          (2 * γ_h (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)) : ℝ) : ℂ) *
        (f : UnitAddTorus (Fin 3) → ℂ) τ)
    (src_one : L2TorusND 3)
    (hsrc_one : (src_one : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => conj (halfPhaseND hd3 (cgoFrameND hd3 ξ) (2 * L)
        (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)))
    (F : Finset (Fin 3 → ℤ)) (w_star w_F : l2Zd 3)
    (hwF_apply : ∀ n, w_F n = if n ∈ F then w_star n else 0)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e)
    (Φ_ω : l2Zd 3)
    (hΦω_eq : ∀ n, Φ_ω n = (roughWeight3D ξ s L n : ℂ) *
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_box ξ hL
          ((Complex.conjCLE.contDiff.comp ((((contDiff_cgoPlaneWaveND
            (cgoSignedVec3D ξ s σ)).of_le (by simp)).mul
            (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul
            (Complex.ofRealCLM.contDiff.comp he))).continuous)).toLp _) n)
    (hΦj_eq : ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_box ξ hL
          (continuous_dirDeriv (cgoFrameND hd3 ξ) j
            (Complex.conjCLE.contDiff.comp ((((contDiff_cgoPlaneWaveND
              (cgoSignedVec3D ξ s σ)).of_le (by simp)).mul
              (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul
              (Complex.ofRealCLM.contDiff.comp he))))).toLp _) n =
        (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ)) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
            ((memLp_torus_indicator_box ξ hL
              ((Complex.conjCLE.contDiff.comp ((((contDiff_cgoPlaneWaveND
                (cgoSignedVec3D ξ s σ)).of_le (by simp)).mul
                (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul
                (Complex.ofRealCLM.contDiff.comp he))).continuous)).toLp _) n) :
    let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
    let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap
    let ζ_j : Fin 3 → ℂ := fun j => evalRND (cgoSignedVec3D ξ s σ) (cgoFrameND hd3 ξ j)
    let ψ_op := B_symm.comp D_inv_ω
    let dψ_op := fun j => B_symm.comp (D_deriv j)
    let F_lin := fun j => M_η.comp (dψ_op j + ((Complex.I * ζ_j j) • ψ_op - (M_a j).comp ψ_op))
    let T := -(D_q.comp (B_repr.comp (M_q.comp ψ_op)) +
      ∑ j : Fin 3, ((D_div j).comp (B_repr.comp (F_lin j)) -
        D_q.comp (B_repr.comp ((M_a j).comp (F_lin j)))))
    let src_q := M_q src_one
    let F_0 := fun j => M_η ((Complex.I * ζ_j j) • src_one - M_a j src_one)
    let b_src := -(D_q (B_repr src_q) +
      ∑ j : Fin 3, (D_div j (B_repr (F_0 j)) - D_q (B_repr (M_a j (F_0 j)))))
    let c : (Fin 3 → ℤ) → ℂ := fun n => ((roughWeight3D ξ s L n : ℝ) : ℂ)⁻¹ * w_star n
    let u := fun x => (realCondSqrt γ_h x)⁻¹ * cgoFinWave3D ξ s (2 * L) σ F c x
    ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ) =
      (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (D_lam_div_ω2 ((w_F - T w_F) - b_src)) := by
  intro B_repr B_symm ζ_j ψ_op dψ_op F_lin T src_q F_0 b_src c u
  have h2L : 0 < 2 * L := by positivity
  set b := cgoFrameND hd3 ξ
  set β := cgoBetaND ξ s
  have hβ_pos : 0 < β := cgoBetaND_pos ξ hs
  let ω := roughWeight3D ξ s L
  let ζ := cgoSignedVec3D ξ s σ
  let q_h : R3 → ℂ := liouvillePotentialReal γ_h
  let η_h : R3 → ℂ := fun x => (((γ x - γ_h x) / γ_h x : ℝ) : ℂ)
  let a_h : Fin 3 → R3 → ℂ := fun j x => ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ)
  have hqh_cont : Continuous q_h := by
    have hs_cd := contDiff_realCondSqrt hγh_c2 hγh_pos
    have hl : Continuous (laplacian (realCondSqrt γ_h)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ_h))]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs_cd
    exact hl.div hs_cd.continuous (realCondSqrt_ne_zero hγh_pos)
  have hηh_cont : Continuous η_h :=
    Complex.continuous_ofReal.comp
      ((hγ.continuous.sub hγh_c2.continuous).div hγh_c2.continuous fun z => (hγh_pos z).ne')
  have hah_cont : ∀ j : Fin 3, Continuous (a_h j) := fun j =>
    Complex.continuous_ofReal.comp
      (((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
        (hγh_c2.continuous_fderiv (by norm_num))).div
        (continuous_const.mul hγh_c2.continuous) fun z => (mul_pos zero_lt_two (hγh_pos z)).ne')
  let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ_h x * (e x : ℂ))
  have hφ : ContDiff ℝ 2 φ :=
    Complex.conjCLE.contDiff.comp
      ((((contDiff_cgoPlaneWaveND ζ).of_le (by simp)).mul
        (contDiff_realCondSqrt hγh_c2 hγh_pos)).mul (Complex.ofRealCLM.contDiff.comp he))
  let Φ_Lp : L2TorusND 3 := (memLp_torus_indicator_box ξ hL hφ.continuous).toLp _
  let Φ_j_Lp : Fin 3 → L2TorusND 3 := fun j =>
    (memLp_torus_indicator_box ξ hL (continuous_dirDeriv b j hφ)).toLp _
  have hlam_ne : ∀ n, faddeevSignedEig3D ξ s (2 * L) σ n ≠ 0 := fun n h0 => by
    have hge := norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n
    rw [h0, norm_zero] at hge
    have hpos : 0 < 2 * Real.pi * β / (2 * L) := by positivity
    linarith
  have hω_ne : ∀ n, (ω n : ℂ) ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (roughWeight3D_pos ξ hs L n).ne'
  have hinner_Dq : ∀ g : L2TorusND 3,
      inner ℂ Φ_ω (D_lam_div_ω2 (D_q (B_repr g))) = inner ℂ Φ_Lp g := fun g => by
    rw [lp.inner_eq_tsum, ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map Φ_Lp g,
      lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    have h1 := hlam_ne n; have h2 := hω_ne n
    rw [RCLike.inner_apply', RCLike.inner_apply', hΦω_eq n, map_mul, Complex.conj_ofReal,
      hDlam, hDq]
    change ((ω n : ℂ) * conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n)) *
      ((faddeevSignedEig3D ξ s (2 * L) σ n / (ω n : ℂ) ^ 2) *
        (((ω n : ℂ) / faddeevSignedEig3D ξ s (2 * L) σ n) * (B_repr g) n)) =
      conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n) * (B_repr g) n
    field_simp [h1, h2]
  have hinner_Ddiv : ∀ (j : Fin 3) (g : L2TorusND 3),
      inner ℂ Φ_ω (D_lam_div_ω2 (D_div j (B_repr g))) =
        inner ℂ (Φ_j_Lp j) g - (Complex.I * ζ_j j) * inner ℂ Φ_Lp g := fun j g => by
    rw [lp.inner_eq_tsum,
      ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map (Φ_j_Lp j) g,
      ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map Φ_Lp g,
      lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hs1 := (lp.hasSum_inner (𝕜 := ℂ)
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr (Φ_j_Lp j))
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g)).summable
    have hs2 := ((lp.hasSum_inner (𝕜 := ℂ)
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp)
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr g)).summable).mul_left (Complex.I * ζ_j j)
    rw [← tsum_mul_left, ← hs1.tsum_sub hs2]
    refine tsum_congr fun n => ?_
    have h1 := hlam_ne n; have h2 := hω_ne n
    have hΦj_n : (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (Φ_j_Lp j) n =
        (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ)) *
          (UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n := hΦj_eq j n
    rw [RCLike.inner_apply', RCLike.inner_apply', RCLike.inner_apply',
      hΦω_eq n, hΦj_n, map_mul, Complex.conj_ofReal, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, hDlam, hDdiv]
    change ((ω n : ℂ) * conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n)) *
      ((faddeevSignedEig3D ξ s (2 * L) σ n / (ω n : ℂ) ^ 2) *
        (((ω n : ℂ) * (-Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) - Complex.I * ζ_j j) /
          faddeevSignedEig3D ξ s (2 * L) σ n) * (B_repr g) n)) =
      (-Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) *
        conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n)) * (B_repr g) n -
      Complex.I * ζ_j j * (conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n) *
        (B_repr g) n)
    field_simp [h1, h2]
  have hψ_ae : (ψ_op w_F : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
        cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ) := by
    have h_eq : ψ_op w_F = ∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n := by
      apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
      ext n
      change ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm (D_inv_ω w_F))) n =
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          (∑ m ∈ F, c m • UnitAddTorus.mFourierLp (d := Fin 3) 2 m) n
      rw [LinearIsometryEquiv.apply_symm_apply, repr_finset_sum_mFourierLp, hDinv, hwF_apply]
      by_cases hn : n ∈ F <;> simp [hn, c]
    rw [h_eq]
    exact ae_finset_sum_mFourier_shiftedMode b h2L F c
  have hdψ_ae : ∀ j : Fin 3, (dψ_op j w_F : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
        dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) (torusToBoxND b (2 * L) τ) := fun j => by
    have h_eq : dψ_op j w_F =
        ∑ n ∈ F, (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n) •
          UnitAddTorus.mFourierLp (d := Fin 3) 2 n := by
      apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
      ext n
      change ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm (D_deriv j w_F))) n =
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          (∑ m ∈ F, (Complex.I * (shiftedFreqND hd3 (2 * L) m j : ℂ) * c m) •
            UnitAddTorus.mFourierLp (d := Fin 3) 2 m) n
      rw [LinearIsometryEquiv.apply_symm_apply, repr_finset_sum_mFourierLp, hDderiv, hwF_apply]
      by_cases hn : n ∈ F
      · simp only [hn, ↓reduceIte, c, div_eq_mul_inv]; ring
      · simp [hn]
    rw [h_eq]
    have hrem_d : ∀ x : R3, dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x =
        ∑ n ∈ F, (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n) *
          shiftedModeND hd3 b (2 * L) n x := fun x => by
      unfold cgoFinRem3D dirDeriv
      have hhd : HasFDerivAt (fun z => ∑ n ∈ F, c n * shiftedModeND hd3 b (2 * L) n z)
          (∑ n ∈ F, c n • fderiv ℝ (shiftedModeND hd3 b (2 * L) n) x) x :=
        HasFDerivAt.fun_sum fun n _ =>
          ((contDiff_shiftedModeND b (2 * L) n).differentiable (by simp) x).hasFDerivAt.const_mul
            (c n)
      rw [hhd.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun n _ => ?_
      simp only [smul_apply, smul_eq_mul]
      change c n * dirDeriv b j (shiftedModeND hd3 b (2 * L) n) x = _
      rw [dirDeriv_shiftedModeND b (2 * L) n j x]; ring
    filter_upwards [ae_finset_sum_mFourier_shiftedMode b h2L F
      (fun n => Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n)] with τ hτ
    rw [hτ, hrem_d]
  let g_q : L2TorusND 3 := M_q (ψ_op w_F) + src_q
  let g_j : Fin 3 → L2TorusND 3 := fun j => F_lin j w_F + F_0 j
  have hz_eq : (w_F - T w_F) - b_src =
      w_F + D_q (B_repr g_q) +
        ∑ j : Fin 3, (D_div j (B_repr (g_j j)) - D_q (B_repr (M_a j (g_j j)))) := by
    dsimp only [T, b_src, g_q, g_j]
    simp only [neg_apply, add_apply, sum_apply, sub_apply, ContinuousLinearMap.comp_apply,
      map_add, sub_neg_eq_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    abel
  have hrhs_expand :
      inner ℂ Φ_ω (D_lam_div_ω2 ((w_F - T w_F) - b_src)) =
        inner ℂ Φ_ω (D_lam_div_ω2 w_F) + inner ℂ Φ_Lp g_q +
          ∑ j : Fin 3, (inner ℂ (Φ_j_Lp j) (g_j j) -
            (Complex.I * ζ_j j) * inner ℂ Φ_Lp (g_j j) -
            inner ℂ Φ_Lp (M_a j (g_j j))) := by
    rw [hz_eq, map_add, map_add, map_sum, inner_add_right, inner_add_right, inner_sum]
    rw [hinner_Dq g_q]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sub, inner_sub_right, hinner_Ddiv j (g_j j), hinner_Dq (M_a j (g_j j))]
  have hterm_wF : (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (D_lam_div_ω2 w_F) =
      ∫ x in boxSetND b3 L, conj (φ x) *
        ∑ n ∈ F, (faddeevSignedEig3D ξ s (2 * L) σ n * c n) *
          shiftedModeND hd3 b (2 * L) n x := by
    let lam_Lp : L2TorusND 3 :=
      ∑ n ∈ F, (faddeevSignedEig3D ξ s (2 * L) σ n * c n) •
        UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    have h1 : inner ℂ Φ_ω (D_lam_div_ω2 w_F) = inner ℂ Φ_Lp lam_Lp := by
      rw [lp.inner_eq_tsum,
        ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map Φ_Lp lam_Lp,
        lp.inner_eq_tsum]
      refine tsum_congr fun n => ?_
      rw [RCLike.inner_apply', RCLike.inner_apply', hΦω_eq n, map_mul, Complex.conj_ofReal, hDlam]
      dsimp only [lam_Lp]
      rw [repr_finset_sum_mFourierLp, hwF_apply]
      by_cases hn : n ∈ F
      · simp only [hn, ↓reduceIte, c]
        have h2 := hω_ne n
        change ((ω n : ℂ) * conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n)) *
          ((faddeevSignedEig3D ξ s (2 * L) σ n / (ω n : ℂ) ^ 2) * w_star n) =
          conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n) *
            (faddeevSignedEig3D ξ s (2 * L) σ n * (((ω n : ℝ) : ℂ)⁻¹ * w_star n))
        field_simp [h2]
      · simp [hn]
    have hlam_ae := ae_finset_sum_mFourier_shiftedMode b h2L F
      (fun n => faddeevSignedEig3D ξ s (2 * L) σ n * c n)
    have hcont_lam : Continuous (fun x => ∑ n ∈ F,
        (faddeevSignedEig3D ξ s (2 * L) σ n * c n) * shiftedModeND hd3 b (2 * L) n x) :=
      continuous_finsetSum F fun n _ =>
        continuous_const.mul (contDiff_shiftedModeND b (2 * L) n).continuous
    rw [h1, inner_l2Torus_box_indicator ξ hL hφ.continuous hcont_lam lam_Lp hlam_ae]
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity : (2 * L) ^ 3 ≠ 0), Complex.ofReal_one, one_mul]
  have hterm_gq : (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_Lp g_q =
      ∫ x in boxSetND b3 L, conj (φ x) * (q_h x * (1 + cgoFinRem3D ξ (2 * L) F c x)) := by
    have hgq_ae : (g_q : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
          (q_h (torusToBoxND b (2 * L) τ) *
            (1 + cgoFinRem3D ξ (2 * L) F c (torusToBoxND b (2 * L) τ))) := by
      filter_upwards [Lp.coeFn_add (M_q (ψ_op w_F)) src_q, hMq (ψ_op w_F), hMq src_one,
        hψ_ae, hsrc_one] with τ hadd hm1 hm2 hψ h1
      rw [hadd, Pi.add_apply, hm1, hm2, hψ, h1]; ring
    have hcont_gq : Continuous (fun x => q_h x * (1 + cgoFinRem3D ξ (2 * L) F c x)) :=
      hqh_cont.mul (continuous_const.add (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous)
    rw [inner_l2Torus_box_indicator ξ hL hφ.continuous hcont_gq g_q hgq_ae]
    rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity : (2 * L) ^ 3 ≠ 0), Complex.ofReal_one, one_mul]
  let G_fun : Fin 3 → R3 → ℂ := fun j x =>
    η_h x * (dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x +
      (Complex.I * ζ_j j - a_h j x) * (1 + cgoFinRem3D ξ (2 * L) F c x))
  have hG_cont : ∀ j : Fin 3, Continuous (G_fun j) := fun j =>
    hηh_cont.mul ((continuous_dirDeriv b j ((contDiff_cgoFinRem3D ξ (2 * L) F c).of_le
      (by simp))).add ((continuous_const.sub (hah_cont j)).mul
        (continuous_const.add (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous)))
  have hgj_ae : ∀ j : Fin 3, (g_j j : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
        G_fun j (torusToBoxND b (2 * L) τ) := fun j => by
    dsimp only [g_j, F_lin, F_0]
    simp only [ContinuousLinearMap.comp_apply]
    filter_upwards [Lp.coeFn_add (M_η ((dψ_op j + ((Complex.I * ζ_j j) • ψ_op -
          (M_a j).comp ψ_op)) w_F)) (M_η ((Complex.I * ζ_j j) • src_one - M_a j src_one)),
      hMη ((dψ_op j + ((Complex.I * ζ_j j) • ψ_op - (M_a j).comp ψ_op)) w_F),
      hMη ((Complex.I * ζ_j j) • src_one - M_a j src_one),
      Lp.coeFn_add (dψ_op j w_F) ((Complex.I * ζ_j j) • ψ_op w_F - M_a j (ψ_op w_F)),
      Lp.coeFn_sub ((Complex.I * ζ_j j) • ψ_op w_F) (M_a j (ψ_op w_F)),
      Lp.coeFn_smul (Complex.I * ζ_j j) (ψ_op w_F), hMa j (ψ_op w_F),
      Lp.coeFn_sub ((Complex.I * ζ_j j) • src_one) (M_a j src_one),
      Lp.coeFn_smul (Complex.I * ζ_j j) src_one, hMa j src_one,
      hdψ_ae j, hψ_ae, hsrc_one]
      with τ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hdψ hψ h1p
    rw [h1, Pi.add_apply, h2, h3]
    change η_h (torusToBoxND b (2 * L) τ) *
        ((dψ_op j w_F + ((Complex.I * ζ_j j) • ψ_op w_F - M_a j (ψ_op w_F)) : L2TorusND 3) τ) +
      η_h (torusToBoxND b (2 * L) τ) *
        (((Complex.I * ζ_j j) • src_one - M_a j src_one : L2TorusND 3) τ) = _
    rw [h4, Pi.add_apply, h5, Pi.sub_apply, h6, Pi.smul_apply, smul_eq_mul, h7,
      h8, Pi.sub_apply, h9, Pi.smul_apply, smul_eq_mul, h10, hdψ, hψ, h1p]
    dsimp only [G_fun]; ring
  have hterm_gj : ∀ j : Fin 3,
      (((2 * L) ^ 3 : ℝ) : ℂ) * (inner ℂ (Φ_j_Lp j) (g_j j) -
        (Complex.I * ζ_j j) * inner ℂ Φ_Lp (g_j j) -
        inner ℂ Φ_Lp (M_a j (g_j j))) =
      ∫ x in boxSetND b3 L,
        (conj (dirDeriv b j φ x) - (Complex.I * ζ_j j) * conj (φ x) - a_h j x * conj (φ x)) *
          G_fun j x := fun j => by
    have hMag_ae : (M_a j (g_j j) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)) *
          (a_h j (torusToBoxND b (2 * L) τ) * G_fun j (torusToBoxND b (2 * L) τ)) := by
      filter_upwards [hMa j (g_j j), hgj_ae j] with τ h1 h2
      rw [h1, h2]; ring
    have hI1 := inner_l2Torus_box_indicator ξ hL (continuous_dirDeriv b j hφ) (hG_cont j)
      (g_j j) (hgj_ae j)
    have hI2 := inner_l2Torus_box_indicator ξ hL hφ.continuous (hG_cont j) (g_j j) (hgj_ae j)
    have hI3 := inner_l2Torus_box_indicator ξ hL hφ.continuous
      ((hah_cont j).mul (hG_cont j)) (M_a j (g_j j)) hMag_ae
    simp only [Pi.mul_apply] at hI3
    rw [hI1, hI2, hI3]
    have hcancel : (((2 * L) ^ 3 : ℝ) : ℂ) * (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (by positivity : (2 * L) ^ 3 ≠ 0), Complex.ofReal_one]
    have hmul : (((2 * L) ^ 3 : ℝ) : ℂ) *
        ((((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            (∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * G_fun j x) -
          Complex.I * ζ_j j * ((((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∫ x in boxSetND b3 L, conj (φ x) * G_fun j x) -
          (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∫ x in boxSetND b3 L, conj (φ x) * (a_h j x * G_fun j x)) =
        (∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * G_fun j x) -
          Complex.I * ζ_j j * (∫ x in boxSetND b3 L, conj (φ x) * G_fun j x) -
          ∫ x in boxSetND b3 L, conj (φ x) * (a_h j x * G_fun j x) := by
      linear_combination
        (∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * G_fun j x) * hcancel -
        Complex.I * ζ_j j * (∫ x in boxSetND b3 L, conj (φ x) * G_fun j x) * hcancel -
        (∫ x in boxSetND b3 L, conj (φ x) * (a_h j x * G_fun j x)) * hcancel
    rw [hmul, ← integral_const_mul]
    have hi1 : IntegrableOn (fun x : R3 => conj (dirDeriv b j φ x) * G_fun j x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_conj.comp (continuous_dirDeriv b j hφ)).mul (hG_cont j))
    have hi2 : IntegrableOn (fun x : R3 => Complex.I * ζ_j j * (conj (φ x) * G_fun j x))
        (boxSetND b3 L) volume :=
      (integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_conj.comp hφ.continuous).mul (hG_cont j))).const_mul
          (Complex.I * ζ_j j)
    have hi3 : IntegrableOn (fun x : R3 => conj (φ x) * (a_h j x * G_fun j x))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_conj.comp hφ.continuous).mul ((hah_cont j).mul (hG_cont j)))
    have hi12 : IntegrableOn (fun x : R3 => conj (dirDeriv b j φ x) * G_fun j x -
        Complex.I * ζ_j j * (conj (φ x) * G_fun j x)) (boxSetND b3 L) volume := hi1.sub hi2
    rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
  have hsplit := rough_cgo_weak_pairing_split_3D (s := s) hL hσ ξ hγ hγh_c2 hγh_pos hds_zero
    F c he hbe
  rw [hsplit, hrhs_expand, mul_add, mul_add, Finset.mul_sum, hterm_wF, hterm_gq]
  congr 1
  exact Finset.sum_congr rfl fun j _ => (hterm_gj j).symm

/-- **Existence of Arbitrarily Accurate Finite-Fourier Rough `C^{1,α}` CGO Quasimodes (3D):**
For ANY `C^{1,α}` conductivity `γ` (`1/2 < α ≤ 1`, NO second derivatives on `γ`), with `γ = 1`
outside `X ⊆ closedBall 0 R` (`2 R < L`), `c_min ≤ γ ≤ C_max`, `‖Dγ‖ ≤ M₁`, `‖Dγ(x)-Dγ(y)‖ ≤ L₁
‖x-y‖^α`, any `ξ : R3` and `s ≥ 1` with `‖ξ‖ ≤ 2 s`, `R + √3 s⁻¹ < L / 2`, and contraction
`roughCgoContrConst3D * s ^ (-α) ≤ 1 / 2`, and any `ε > 0`, there exist finite Fourier modes
`F, c` such that `γ_h := mollify3D s⁻¹ γ`, `v_F := cgoFinWave3D ξ s (2 * L) σ F c`, and
`u_F := (realCondSqrt γ_h)⁻¹ * v_F` (`ContDiff ℝ 2 u_F`) satisfy:
1. Weak `H¹` Dirichlet-lift gradient error `≤ ε` (with respect to the ROUGH conductivity `γ`!),
2. `∑_{n ∈ F} ‖c n‖² ≤ (2 * roughCgoSrcConst3D * s ^ (-α))²`,
3. `∑_{n ∈ F} ‖κ_n‖² ‖c n‖² ≤ (2 * roughCgoSrcConst3D * s ^ (1 - α))²`. -/
theorem rough_cgo_fin_quasimode_exists_3D {X : Set R3}
    {R L c_min C_max M₁ L₁ α : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ X)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁)
    (hgrad_hol : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (ξ : R3) {s : ℝ} (hs1 : 1 ≤ s) (hξs : ‖ξ‖ ≤ 2 * s)
    (hRh : R + Real.sqrt 3 * s⁻¹ < L / 2)
    (hcontr : roughCgoContrConst3D L c_min M₁ L₁ α * s ^ (-α) ≤ 1 / 2)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      let γ_h := mollify3D s⁻¹ γ
      let v := cgoFinWave3D ξ s (2 * L) σ F c
      let u := fun x => (realCondSqrt γ_h x)⁻¹ * v x
      have hu : ContDiff ℝ 2 u := by
        have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
        have hγ_abs : ∀ z : R3, |γ z| ≤ C_max := fun z =>
          abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
        have hm2 := (contDiff_mollify3D_two (inv_pos.mpr (by linarith : 0 < s)) hC_pos.le
          hγ.continuous.aestronglyMeasurable hγ_abs).1
        have hmpos : ∀ z, 0 < γ_h z := fun z =>
          lt_of_lt_of_le hc_min (mollify3D_bounds (inv_pos.mpr (by linarith : 0 < s))
            hγ.continuous.aestronglyMeasurable hbnd z).1
        have hsinv : ContDiff ℝ 2 (fun z => (realCondSqrt γ_h z)⁻¹) := by
          rw [contDiff_iff_contDiffAt]; intro z
          exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hmpos z)).comp z
            (contDiff_realCondSqrt hm2 hmpos).contDiffAt
        exact hsinv.mul ((contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp))
      let U := embH1C L (by linarith) u (hu.of_le (by norm_num))
      let Ulift := weakAnisoDirichletLiftC (by linarith) hc_min (continuous_isoMat3 hγ.continuous)
        (isAnisoElliptic_isoMat3 hbnd) U
      h1GradNormSqC L (U.1 - Ulift.1, U.2 - Ulift.2) ≤ ε ∧
      (∑ n ∈ F, ‖c n‖ ^ 2 ≤ (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α)) ^ 2) ∧
      (∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
        (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α)) ^ 2) := by
  have hL : 0 < L := by linarith
  have h2L : 0 < 2 * L := by positivity
  have hs : 0 < s := by linarith
  have hh : 0 < s⁻¹ := inv_pos.mpr hs
  have hh1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hα : 0 < α := by linarith
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_abs : ∀ z : R3, |γ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  set h : ℝ := s⁻¹
  set b := cgoFrameND hd3 ξ
  set β := cgoBetaND ξ s
  have hβ_pos : 0 < β := cgoBetaND_pos ξ hs
  have hβ_ge1 : 1 ≤ β := hs1.trans (cgoBetaND_ge_self ξ hs.le)
  have hβ_le : β ≤ 2 * s := by
    dsimp only [β]; unfold cgoBetaND
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξs 2
    nlinarith
  set γ_h : R3 → ℝ := mollify3D h γ
  have hγh_c2 : ContDiff ℝ 2 γ_h :=
    (contDiff_mollify3D_two hh hC_pos.le hγ.continuous.aestronglyMeasurable hγ_abs).1
  have hγh_bnd : ∀ z : R3, c_min ≤ γ_h z ∧ γ_h z ≤ C_max :=
    fun z => mollify3D_bounds hh hγ.continuous.aestronglyMeasurable hbnd z
  have hγh_pos : ∀ z : R3, 0 < γ_h z := fun z => lt_of_lt_of_le hc_min (hγh_bnd z).1
  -- Explicit coefficient bounds for q_h, η_h, a_{h,j}
  set C_Dq : ℝ := max (Real.sqrt 10 * L / Real.pi) (Real.sqrt 2)
  set C_Ddiv : ℝ := max (12 * L) 7
  set C_q : ℝ := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  set C_η : ℝ := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  set C_a : ℝ := Real.sqrt 3 * M₁ / (2 * c_min)
  have hCDq_nn : 0 ≤ C_Dq := le_trans (Real.sqrt_nonneg 2) (le_max_right _ _)
  have hCDdiv_nn : 0 ≤ C_Ddiv := le_trans (by norm_num : (0 : ℝ) ≤ 7) (le_max_right _ _)
  have hCq_nn : 0 ≤ C_q := by positivity
  have hCη_nn : 0 ≤ C_η := by positivity
  have hCa_nn : 0 ≤ C_a := by positivity
  let q_h : R3 → ℂ := liouvillePotentialReal γ_h
  let η_h : R3 → ℂ := fun x => (((γ x - γ_h x) / γ_h x : ℝ) : ℂ)
  let a_h : Fin 3 → R3 → ℂ := fun j x => ((fderiv ℝ γ_h x (b j) / (2 * γ_h x) : ℝ) : ℂ)
  have hqh_cont : Continuous q_h := by
    have hs_cd := contDiff_realCondSqrt hγh_c2 hγh_pos
    have hl : Continuous (laplacian (realCondSqrt γ_h)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt γ_h))]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hs_cd
    exact hl.div hs_cd.continuous (realCondSqrt_ne_zero hγh_pos)
  have hηh_cont : Continuous η_h :=
    Complex.continuous_ofReal.comp
      ((hγ.continuous.sub hγh_c2.continuous).div hγh_c2.continuous fun z => (hγh_pos z).ne')
  have hah_cont : ∀ j : Fin 3, Continuous (a_h j) := fun j =>
    Complex.continuous_ofReal.comp
      (((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
        (hγh_c2.continuous_fderiv (by norm_num))).div
        (continuous_const.mul hγh_c2.continuous) fun z => (mul_pos zero_lt_two (hγh_pos z)).ne')
  have hqh_bd : ∀ x : R3, ‖q_h x‖ ≤ C_q * s ^ (1 - α) := fun x => by
    have h1 := norm_liouvillePotentialReal_mollify3D_le_C1_alpha hh hh1 hα hα_hi hL₁ hc_min hM₁
      hγ hbnd hgrad_bd hgrad_hol x
    have hpow : h ^ (α - 1) = s ^ (1 - α) := by
      dsimp only [h]
      rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]; congr 1; ring
    rwa [hpow] at h1
  have hηh_bd : ∀ x : R3, ‖η_h x‖ ≤ C_η * s ^ (-(1 + α)) := fun x => by
    dsimp only [η_h]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hγh_pos x)]
    have hsub := abs_mollify3D_sub_le_C1_alpha hh hα hL₁ hC_pos.le hγ hγ_abs hgrad_hol x
    rw [abs_sub_comm] at hsub
    have hpow : (Real.sqrt 3 * h) ^ (1 + α) = (Real.sqrt 3) ^ (1 + α) * s ^ (-(1 + α)) := by
      dsimp only [h]
      rw [Real.mul_rpow (Real.sqrt_nonneg 3) (inv_nonneg.mpr hs.le), Real.inv_rpow hs.le,
        ← Real.rpow_neg hs.le]
    calc |γ x - γ_h x| / γ_h x
        ≤ ((2 ^ α / 2) * L₁ * (Real.sqrt 3 * h) ^ (1 + α)) / c_min :=
          div_le_div₀ (by positivity) hsub hc_min (hγh_bnd x).1
      _ = C_η * s ^ (-(1 + α)) := by rw [hpow]; dsimp only [C_η]; ring
  have hah_bd : ∀ (j : Fin 3) (x : R3), ‖a_h j x‖ ≤ C_a := fun j x => by
    dsimp only [a_h]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos zero_lt_two (hγh_pos x))]
    have hfd := abs_fderiv_mollify3D_unit_le_C1 hh hC_pos.le hM₁ hγ hγ_abs hgrad_bd
      (b.orthonormal.1 j) x
    exact div_le_div₀ (by positivity) hfd (by positivity) (by linarith [(hγh_bnd x).1])
  -- Boundary normal derivative of √γ_h vanishes on ∂Q_L
  have hds_zero := mollify3D_bdry_dirDeriv_zero hL hh hXsub hRh hsupp
  -- Build bounded multiplication CLMs on L2TorusND 3
  let M_q := torusMulBoundedCLM (fun τ => q_h (torusToBoxND b (2 * L) τ))
    (hqh_cont.aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b (2 * L)))
    (by positivity) (fun τ => hqh_bd _)
  let M_η := torusMulBoundedCLM (fun τ => η_h (torusToBoxND b (2 * L) τ))
    (hηh_cont.aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b (2 * L)))
    (by positivity) (fun τ => hηh_bd _)
  let M_a : Fin 3 → (L2TorusND 3 →L[ℂ] L2TorusND 3) := fun j =>
    torusMulBoundedCLM (fun τ => a_h j (torusToBoxND b (2 * L) τ))
      ((hah_cont j).aestronglyMeasurable.comp_measurable (measurable_torusToBoxND b (2 * L)))
      hCa_nn (fun τ => hah_bd j _)
  -- Build diagonal frequency multipliers on l2Zd 3
  let ω := roughWeight3D ξ s L
  let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap
  have hBrepr_norm : ∀ f : L2TorusND 3, ‖B_repr f‖ = ‖f‖ :=
    fun f => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map f
  have hBsymm_norm : ∀ w : l2Zd 3, ‖B_symm w‖ = ‖w‖ :=
    fun w => (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.norm_map w
  let D_inv_ω : l2Zd 3 →L[ℂ] l2Zd 3 :=
    l2ZdDiagCLM (fun n => ((ω n : ℝ) : ℂ)⁻¹) (C := s⁻¹) hh.le fun n => by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (roughWeight3D_pos ξ hs L n)]
      exact inv_anti₀ hs (s_le_roughWeight3D ξ hs L n)
  let D_deriv : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3) := fun j =>
    l2ZdDiagCLM (fun n => Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) / (ω n : ℂ))
      (C := 1) zero_le_one fun n => by
      rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (roughWeight3D_pos ξ hs L n),
        div_le_one (roughWeight3D_pos ξ hs L n)]
      exact abs_shiftedFreq_le_roughWeight3D ξ s L n j
  let D_q : l2Zd 3 →L[ℂ] l2Zd 3 :=
    l2ZdDiagCLM (fun n => (ω n : ℂ) / faddeevSignedEig3D ξ s (2 * L) σ n)
      (C := C_Dq) hCDq_nn fun n => by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (roughWeight3D_pos ξ hs L n)]
      have hm := h1Zeta_div_norm_faddeevSignedEig3D_le ξ hs h2L σ hσ n
      have hL_eq : Real.sqrt 10 * (2 * L) / (2 * Real.pi) = Real.sqrt 10 * L / Real.pi := by
        field_simp [Real.pi_pos.ne']
      rw [hL_eq] at hm
      have hβ_div : Real.sqrt 2 / β ≤ Real.sqrt 2 :=
        (div_le_self (Real.sqrt_nonneg 2) hβ_ge1)
      exact hm.trans (max_le (le_max_left _ _) (hβ_div.trans (le_max_right _ _)))
  let ζ_j : Fin 3 → ℂ := fun j => evalRND (cgoSignedVec3D ξ s σ) (b j)
  have hζj_le : ∀ j : Fin 3, ‖ζ_j j‖ ≤ 2 * Real.sqrt 2 * s := fun j => by
    calc ‖ζ_j j‖ ≤ Real.sqrt 2 * β :=
          norm_evalRND_cgoSignedVec3D_le ξ hs σ hσ (b j) (b.orthonormal.1 j)
      _ ≤ Real.sqrt 2 * (2 * s) := mul_le_mul_of_nonneg_left hβ_le (Real.sqrt_nonneg 2)
      _ = 2 * Real.sqrt 2 * s := by ring
  let D_div : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3) := fun j =>
    l2ZdDiagCLM (fun n => (ω n : ℂ) * (-Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) -
        Complex.I * ζ_j j) / faddeevSignedEig3D ξ s (2 * L) σ n)
      (C := C_Ddiv * s) (by positivity) fun n => by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (roughWeight3D_pos ξ hs L n)]
      have hnum_le : ‖-Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) - Complex.I * ζ_j j‖ ≤
          ‖shiftedFreqVec3D ξ (2 * L) n‖ + Real.sqrt 2 * β := by
        have h1 := norm_sub_le (-Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ))
          (Complex.I * ζ_j j)
        rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_mul, Complex.norm_I, one_mul] at h1
        have hkj : |shiftedFreqND hd3 (2 * L) n j| ≤ ‖shiftedFreqVec3D ξ (2 * L) n‖ := by
          have hsq : |shiftedFreqND hd3 (2 * L) n j| ^ 2 ≤ ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 := by
            rw [sq_abs, norm_sq_shiftedFreqVec3D]
            exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
          have h2 := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (abs_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h2
        exact h1.trans (add_le_add hkj
          (norm_evalRND_cgoSignedVec3D_le ξ hs σ hσ (b j) (b.orthonormal.1 j)))
      have hm := h1Zeta_div_form_faddeevSignedEig3D_le ξ hs h2L σ hσ n
      have hlam_pos : 0 < ‖faddeevSignedEig3D ξ s (2 * L) σ n‖ :=
        lt_of_lt_of_le (by positivity) (norm_faddeevSignedEig3D_ge_beta ξ hs h2L σ hσ n)
      have hstep : ω n * ‖-Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) - Complex.I * ζ_j j‖ /
          ‖faddeevSignedEig3D ξ s (2 * L) σ n‖ ≤ max (3 * (2 * L) * β) 7 :=
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hnum_le (roughWeight3D_pos ξ hs L n).le) hlam_pos.le).trans hm
      refine hstep.trans (max_le ?_ ?_)
      · calc 3 * (2 * L) * β ≤ 3 * (2 * L) * (2 * s) := by nlinarith
          _ = 12 * L * s := by ring
          _ ≤ C_Ddiv * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
      · calc (7 : ℝ) ≤ 7 * s := by nlinarith
          _ ≤ C_Ddiv * s := mul_le_mul_of_nonneg_right (le_max_right _ _) hs.le
  let D_lam_div_ω2 : l2Zd 3 →L[ℂ] l2Zd 3 :=
    l2ZdDiagCLM (fun n => faddeevSignedEig3D ξ s (2 * L) σ n / (ω n : ℂ) ^ 2)
      (C := 8) (by norm_num) fun n => by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (roughWeight3D_pos ξ hs L n)]
      exact norm_faddeevSignedEig3D_div_weight_sq_le ξ hs hσ hβ_le n
  -- Linear operators ψ_op, dψ_op, F_lin, and contraction T on l2Zd 3
  let ψ_op : l2Zd 3 →L[ℂ] L2TorusND 3 := B_symm.comp D_inv_ω
  let dψ_op : Fin 3 → (l2Zd 3 →L[ℂ] L2TorusND 3) := fun j => B_symm.comp (D_deriv j)
  let F_lin : Fin 3 → (l2Zd 3 →L[ℂ] L2TorusND 3) := fun j =>
    M_η.comp (dψ_op j + ((Complex.I * ζ_j j) • ψ_op - (M_a j).comp ψ_op))
  let T : l2Zd 3 →L[ℂ] l2Zd 3 :=
    -(D_q.comp (B_repr.comp (M_q.comp ψ_op)) +
      ∑ j : Fin 3, ((D_div j).comp (B_repr.comp (F_lin j)) -
        D_q.comp (B_repr.comp ((M_a j).comp (F_lin j)))))
  -- Unit half-phase element `src_one` and derived source terms
  have hmem_one : MemLp (fun τ => conj (halfPhaseND hd3 b (2 * L) (torusToBoxND b (2 * L) τ)))
      2 (torusMeasureND 3) :=
    MemLp.of_bound
      ((Complex.continuous_conj.measurable.comp
        ((measurable_halfPhaseND hd3 b (2 * L)).comp (measurable_torusToBoxND b (2 * L)))
        ).aestronglyMeasurable)
      1 (Eventually.of_forall fun τ => by rw [RCLike.norm_conj, norm_halfPhaseND])
  let src_one : L2TorusND 3 := hmem_one.toLp _
  have hsrc_one_norm : ‖src_one‖ ≤ 1 :=
    norm_l2Torus_le_of_ae_bound zero_le_one (by
      filter_upwards [hmem_one.coeFn_toLp] with τ hτ
      rw [hτ, RCLike.norm_conj, norm_halfPhaseND])
  let src_q : L2TorusND 3 := M_q src_one
  let F_0 : Fin 3 → L2TorusND 3 := fun j =>
    M_η ((Complex.I * ζ_j j) • src_one - M_a j src_one)
  let b_src : l2Zd 3 :=
    -(D_q (B_repr src_q) +
      ∑ j : Fin 3, (D_div j (B_repr (F_0 j)) - D_q (B_repr (M_a j (F_0 j)))))
  -- Operator norm bounds on T and b_src via extracted helper
  have hs_pow1 : s ^ (1 - α) * s⁻¹ = s ^ (-α) := by
    rw [← Real.rpow_neg_one s, ← Real.rpow_add hs]; congr 1; ring
  obtain ⟨hT_norm, hb_src_norm⟩ := rough_cgo_op_norm_bounds_3D hs1 hc_min hM₁ hL₁
    B_repr B_symm hBrepr_norm hBsymm_norm
    D_inv_ω (norm_l2ZdDiagCLM_le _ _ _)
    D_deriv (fun j => norm_l2ZdDiagCLM_le _ _ _)
    D_q (norm_l2ZdDiagCLM_le _ _ _)
    D_div (fun j => norm_l2ZdDiagCLM_le _ _ _)
    M_q (norm_torusMulBoundedCLM_le _ _ _ _)
    M_η (norm_torusMulBoundedCLM_le _ _ _ _)
    M_a (fun j => norm_torusMulBoundedCLM_le _ _ _ _)
    ζ_j hζj_le src_one hsrc_one_norm
  have hT_half : ‖T‖ ≤ 1 / 2 := hT_norm.trans hcontr
  have hT_lt : ‖T‖ < 1 := lt_of_le_of_lt hT_half (by norm_num)
  -- Solve (I - T) w* = b_src via Neumann series
  let w_star : l2Zd 3 := neumannInverse T b_src
  have hw_sol : w_star - T w_star = b_src := neumannInverse_solves hT_lt b_src
  have hw_norm : ‖w_star‖ ≤ 2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α) := by
    have hinv : ‖neumannInverse T‖ ≤ 2 :=
      (norm_neumannInverse_le hT_lt).trans (by
        rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
        linarith)
    calc ‖w_star‖ ≤ ‖neumannInverse T‖ * ‖b_src‖ := (neumannInverse T).le_opNorm b_src
      _ ≤ 2 * (roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α)) :=
          mul_le_mul hinv hb_src_norm (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  -- Choose finite truncation F of w_star so that the weak residual makes lift error ≤ ε
  set C_Φ : ℝ := Real.sqrt (((2 * L) ^ 3)⁻¹ * C_max * Real.exp (Real.sqrt 3 * L * β) *
    (s ^ 2 + 6 * (Real.sqrt 2 * β + C_a) ^ 2 + 2))
  have hCΦ_pos : 0 < C_Φ := Real.sqrt_pos.mpr (by positivity)
  set K_w : ℝ := (2 * L) ^ 3 * 12 * C_Φ
  have hKw_pos : 0 < K_w := by positivity
  set δ_w : ℝ := Real.sqrt (ε / (2 * (1 + L ^ 2 / 12))) * c_min / K_w
  have hδw_pos : 0 < δ_w := by positivity
  have hsum_w : HasSum (fun n : Fin 3 → ℤ =>
      w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n) (B_symm w_star) := by
    have h := (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr (B_symm w_star)
    have hrepr : ∀ n, (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (B_symm w_star) n = w_star n :=
      fun n => by
        change (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm w_star) n = _
        rw [LinearIsometryEquiv.apply_symm_apply]
    simpa only [hrepr] using h
  obtain ⟨F, hF_tail⟩ := Metric.tendsto_atTop.mp hsum_w δ_w hδw_pos
  let c : (Fin 3 → ℤ) → ℂ := fun n => ((ω n : ℝ) : ℂ)⁻¹ * w_star n
  let w_F : l2Zd 3 := B_repr (∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n)
  have hwF_apply : ∀ n : Fin 3 → ℤ, w_F n = if n ∈ F then w_star n else 0 := fun n =>
    repr_finset_sum_mFourier F (fun m => w_star m) n
  have hwF_dist : ‖w_F - w_star‖ ≤ δ_w := by
    have h1 := hF_tail F (Finset.Subset.refl F)
    rw [dist_eq_norm] at h1
    have h2 : w_F - w_star =
        B_repr ((∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n) -
          B_symm w_star) := by
      rw [map_sub]
      have hrb : B_repr (B_symm w_star) = w_star :=
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply w_star
      rw [hrb]
    rw [h2, hBrepr_norm]
    exact h1.le
  refine ⟨F, c, ?_, ?_, ?_⟩
  · -- Goal 1: Weak H¹ lift gradient error ≤ ε
    let v := cgoFinWave3D ξ s (2 * L) σ F c
    let u := fun x => (realCondSqrt γ_h x)⁻¹ * v x
    have hu : ContDiff ℝ 2 u := by
      have hsinv : ContDiff ℝ 2 (fun z => (realCondSqrt γ_h z)⁻¹) := by
        rw [contDiff_iff_contDiffAt]; intro z
        exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hγh_pos z)).comp z
          (contDiff_realCondSqrt hγh_c2 hγh_pos).contDiffAt
      exact hsinv.mul ((contDiff_cgoFinWave3D ξ s (2 * L) σ F c).of_le (by simp))
    have hR_le : 2 * (1 + L ^ 2 / 12) * ((K_w * δ_w) / c_min) ^ 2 ≤ ε := by
      have hKd : K_w * δ_w = Real.sqrt (ε / (2 * (1 + L ^ 2 / 12))) * c_min :=
        mul_div_cancel₀ _ hKw_pos.ne'
      have h1 : (K_w * δ_w) / c_min = Real.sqrt (ε / (2 * (1 + L ^ 2 / 12))) := by
        rw [hKd, mul_div_cancel_right₀ _ hc_min.ne']
      rw [h1, Real.sq_sqrt (by positivity),
        mul_div_cancel₀ _ (by positivity : (2 * (1 + L ^ 2 / 12) : ℝ) ≠ 0)]
    refine (weak_H1_lift_grad_err_of_residual hL hc_min (by positivity : 0 ≤ K_w * δ_w)
      hγ.continuous hbnd hu ?_).trans hR_le
    intro e he hbe
    -- Build weighted test vector Φ_ω for test function e
    obtain ⟨Φ_ω, hΦω_eq, hΦj_eq, hΦω_norm⟩ :=
      rough_cgo_test_weighted_exists hL hC_pos hCa_nn hs ξ σ hσ hγh_c2 hγh_pos
        (fun z => (hγh_bnd z).2) hah_bd he hbe
    -- Exact weak pairing identity: ∫_{Q_L} γ ∇u · ∇e = (2 L)³ ⟪Φ_ω, D_{λ/ω²}((w_F - T w_F) - b)⟫
    have hpair_eq :
        ∫ x in boxSetND b3 L, (γ x : ℂ) *
            ∑ k : Fin 3, dirDeriv b3 k u x * (fderiv ℝ e x (b3 k) : ℂ) =
          (((2 * L) ^ 3 : ℝ) : ℂ) *
            inner ℂ Φ_ω (D_lam_div_ω2 ((w_F - T w_F) - b_src)) :=
      rough_cgo_pair_inner_eq_3D hL hs hσ ξ hγ hγh_c2 hγh_pos hds_zero
        D_inv_ω (fun w n => l2ZdDiagCLM_apply _ _ _ w n)
        D_deriv (fun j w n => l2ZdDiagCLM_apply _ _ _ w n)
        D_q (fun w n => l2ZdDiagCLM_apply _ _ _ w n)
        D_div (fun j w n => l2ZdDiagCLM_apply _ _ _ w n)
        D_lam_div_ω2 (fun w n => l2ZdDiagCLM_apply _ _ _ w n)
        M_q (fun f => torusMulBoundedCLM_coeFn _ _ _ _ f)
        M_η (fun f => torusMulBoundedCLM_coeFn _ _ _ _ f)
        M_a (fun j f => torusMulBoundedCLM_coeFn _ _ _ _ f)
        src_one hmem_one.coeFn_toLp F w_star w_F hwF_apply he hbe Φ_ω hΦω_eq hΦj_eq
    -- Bound the RHS via Cauchy-Schwarz and ‖D_{λ/ω²}‖ ≤ 8, ‖I - T‖ ≤ 3/2
    rw [hpair_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hdiff_eq : (w_F - T w_F) - b_src = (w_F - w_star) - T (w_F - w_star) := by
      rw [← hw_sol, map_sub]; abel
    have hz_bd : ‖D_lam_div_ω2 ((w_F - T w_F) - b_src)‖ ≤ 12 * δ_w := by
      rw [hdiff_eq]
      have h1 : ‖(w_F - w_star) - T (w_F - w_star)‖ ≤ (3 / 2) * ‖w_F - w_star‖ := by
        have ht : ‖T (w_F - w_star)‖ ≤ (1 / 2) * ‖w_F - w_star‖ :=
          (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT_half (norm_nonneg _))
        have hsub := norm_sub_le (w_F - w_star) (T (w_F - w_star))
        linarith
      calc ‖D_lam_div_ω2 ((w_F - w_star) - T (w_F - w_star))‖
          ≤ ‖D_lam_div_ω2‖ * ‖(w_F - w_star) - T (w_F - w_star)‖ := D_lam_div_ω2.le_opNorm _
        _ ≤ 8 * ((3 / 2) * ‖w_F - w_star‖) :=
            mul_le_mul (norm_l2ZdDiagCLM_le _ _ _) h1 (norm_nonneg _) (by norm_num)
        _ = 12 * ‖w_F - w_star‖ := by ring
        _ ≤ 12 * δ_w := mul_le_mul_of_nonneg_left hwF_dist (by norm_num)
    have hcs : ‖inner ℂ Φ_ω (D_lam_div_ω2 ((w_F - T w_F) - b_src))‖ ≤
        (C_Φ * ‖embH1 L hL e (he.of_le (by norm_num))‖) * (12 * δ_w) :=
      (norm_inner_le_norm _ _).trans (mul_le_mul hΦω_norm hz_bd (norm_nonneg _) (by positivity))
    calc (2 * L) ^ 3 * ‖inner ℂ Φ_ω (D_lam_div_ω2 ((w_F - T w_F) - b_src))‖
        ≤ (2 * L) ^ 3 * ((C_Φ * ‖embH1 L hL e (he.of_le (by norm_num))‖) * (12 * δ_w)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
      _ = K_w * δ_w * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by dsimp only [K_w]; ring
  · -- Goal 2: ∑_{n ∈ F} ‖c n‖² ≤ (2 * C_src * s ^ (-α))²
    have hterm : ∀ n ∈ F, ‖c n‖ ^ 2 ≤ s⁻¹ ^ 2 * ‖w_star n‖ ^ 2 := fun n _ => by
      dsimp only [c]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (roughWeight3D_pos ξ hs L n), mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (inv_nonneg.mpr (roughWeight3D_pos ξ hs L n).le)
          (inv_anti₀ hs (s_le_roughWeight3D ξ hs L n)) 2)
        (sq_nonneg _)
    have h1 : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ (s⁻¹ * ‖w_star‖) ^ 2 := by
      calc ∑ n ∈ F, ‖c n‖ ^ 2
          ≤ ∑ n ∈ F, s⁻¹ ^ 2 * ‖w_star n‖ ^ 2 := Finset.sum_le_sum hterm
        _ = s⁻¹ ^ 2 * ∑ n ∈ F, ‖w_star n‖ ^ 2 := (Finset.mul_sum ..).symm
        _ ≤ s⁻¹ ^ 2 * ‖w_star‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_sq_le_norm_sq_l2Zd F w_star) (sq_nonneg _)
        _ = (s⁻¹ * ‖w_star‖) ^ 2 := (mul_pow _ _ 2).symm
    have h2 : s⁻¹ * ‖w_star‖ ≤ 2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α) := by
      calc s⁻¹ * ‖w_star‖
          ≤ s⁻¹ * (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left hw_norm hh.le
        _ = 2 * roughCgoSrcConst3D L c_min M₁ L₁ α * (s ^ (1 - α) * s⁻¹) := by ring
        _ = 2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α) := by rw [hs_pow1]
    exact h1.trans (pow_le_pow_left₀ (by positivity) h2 2)
  · -- Goal 3: ∑_{n ∈ F} ‖κ_n‖² ‖c n‖² ≤ (2 * C_src * s ^ (1 - α))²
    have hterm : ∀ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤ ‖w_star n‖ ^ 2 :=
      fun n _ => by
        dsimp only [c]
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (roughWeight3D_pos ξ hs L n), mul_pow, inv_pow, ← mul_assoc]
        have hle : ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ((ω n) ^ 2)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one (pow_pos (roughWeight3D_pos ξ hs L n) 2)]
          unfold roughWeight3D
          rw [Real.sq_sqrt (by positivity)]
          linarith [sq_nonneg s]
        exact (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq (one_mul _)
    exact ((Finset.sum_le_sum hterm).trans (sum_sq_le_norm_sq_l2Zd F w_star)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw_norm 2)

end WeightedRoughCGO3D

/-! ## Section 3: Distributional Liouville Fourier Transform & Weak `H¹` DtN Perturbation -/

section RoughWeakDtNToDistFourier3D

/-- Distributional Fourier transform of the Liouville potential `q = div a + |a|²` where
`a_k = ∂_k γ / (2 γ)` — requires ONLY `ContDiff ℝ 1 γ` (zero second derivatives!):
`distLiouvilleFourier3D L γ ζ = ∑_k (2π i ⟨e_k, ζ⟩) ∫_{Q_L} a_k(x) e^{-2π i ⟨x, ζ⟩} dx
  + ∫_{Q_L} (∑_k a_k(x)²) e^{-2π i ⟨x, ζ⟩} dx`. -/
noncomputable def distLiouvilleFourier3D (L : ℝ) (γ : R3 → ℝ) (ζ : R3) : ℂ :=
  (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
    ∫ x in boxSetND b3 L, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ))) +
  ∫ x in boxSetND b3 L,
    ((∑ k : Fin 3, (fderiv ℝ γ x (b3 k) / (2 * γ x)) ^ 2 : ℝ) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ))

/-- Exact integration-by-parts match: for any `C²` positive `g` with `g = 1` outside
`closedBall 0 R` (`2 R < L`), the classical Fourier integral of `liouvillePotentialReal g`
at frequency `(2π) • ζ` equals `distLiouvilleFourier3D L g ζ`. -/
theorem fourier_liouvillePotentialReal_eq_distLiouvilleFourier3D {R L : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hgpos : ∀ x, 0 < g x)
    (hsupp : tsupport (fun z => g z - 1) ⊆ Metric.closedBall (0 : R3) R) (ζ : R3) :
    ∫ x in boxSetND b3 L, liouvillePotentialReal g x *
        Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ζ, x⟫ : ℂ)) =
      distLiouvilleFourier3D L g ζ := by
  let e : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ))
  have he_eq : ∀ x : R3, Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ζ, x⟫ : ℂ)) = e x :=
    fun x => by
      dsimp only [e]; congr 1
      rw [real_inner_smul_left, real_inner_comm ζ x]; push_cast; ring
  let M : R3 →L[ℝ] ℂ := (-2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
  have he_M : e = fun x => Complex.exp (M x) := funext fun x => by
    dsimp only [e, M]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ x]
  have he_c1 : ContDiff ℝ 1 e := by
    rw [he_M]; exact Complex.contDiff_exp.comp M.contDiff
  have hde : ∀ (k : Fin 3) (x : R3),
      dirDeriv b3 k e x = (-2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * e x := fun k x => by
    have hfd : HasFDerivAt (fun y => Complex.exp (M y)) (Complex.exp (M x) • M) x := by
      have h1 := (Complex.hasDerivAt_exp (M x)).hasFDerivAt.restrictScalars ℝ
      exact (h1.comp x M.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [mul_comm])
    unfold dirDeriv
    rw [he_M, hfd.fderiv, smul_apply, smul_eq_mul]
    simp only [M, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ (b3 k)]
    ring
  have hnum_r : ∀ k : Fin 3, ContDiff ℝ 1 (fun u : R3 => fderiv ℝ g u (b3 k)) := fun k => by
    have hd : (fun u : R3 => fderiv ℝ g u (b3 k)) =
        Complex.reCLM ∘ dirDeriv b3 k (Complex.ofRealCLM ∘ g) := funext fun u => by
      unfold dirDeriv
      have hc := Complex.ofRealCLM.hasFDerivAt.comp u
        (hg.differentiable (by norm_num) u).hasFDerivAt
      simp only [Function.comp_apply, hc.fderiv]; rfl
    rw [hd]
    exact Complex.reCLM.contDiff.comp
      (contDiff_dirDeriv b3 k (Complex.ofRealCLM.contDiff.comp hg))
  let a : Fin 3 → R3 → ℂ := fun k x => ((fderiv ℝ g x (b3 k) / (2 * g x) : ℝ) : ℂ)
  have ha_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (a k) := fun k => by
    have ha_r : ContDiff ℝ 1 (fun x : R3 => fderiv ℝ g x (b3 k) / (2 * g x)) :=
      (hnum_r k).div (contDiff_const.mul (hg.of_le (by norm_num)))
        fun x => (mul_pos zero_lt_two (hgpos x)).ne'
    exact Complex.ofRealCLM.contDiff.comp ha_r
  have ha_bdry : ∀ (k : Fin 3) (m : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      a k (boxPoint b3 m (L / 2) y) = 0 ∧ a k (boxPoint b3 m (-L / 2) y) = 0 := fun k m y _ => by
    have hloc : ∀ t : ℝ, |t| = L / 2 → a k (boxPoint b3 m t y) = 0 := fun t ht => by
      set x := boxPoint b3 m t y
      have hx_not : x ∉ tsupport (fun z => g z - 1) := fun hx => by
        have hb := hsupp hx
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have hcs : |⟪b3 m, x⟫| ≤ R := by
          calc |⟪b3 m, x⟫| ≤ ‖b3 m‖ * ‖x‖ := abs_real_inner_le_norm _ _
            _ = ‖x‖ := by rw [b3.orthonormal.1 m, one_mul]
            _ ≤ R := hb
        rw [boxPoint_inner_same, ht] at hcs; linarith
      have hev : g =ᶠ[𝓝 x] Function.const R3 (1 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with z hz
        have h0 : g z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => g w - 1) hz
        dsimp only [Function.const]; linarith
      dsimp only [a]
      rw [hev.fderiv_eq, fderiv_const]; simp
    exact ⟨hloc (L / 2) (abs_of_pos (by linarith)),
      hloc (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  have hda : ∀ (k : Fin 3) (x : R3),
      dirDeriv b3 k (a k) x + a k x ^ 2 =
        ((fderiv ℝ (fun u => fderiv ℝ g u (b3 k)) x (b3 k) / (2 * g x) -
          (fderiv ℝ g x (b3 k)) ^ 2 / (4 * g x ^ 2) : ℝ) : ℂ) := fun k x => by
    have hl : HasDerivAt (fun t : ℝ => x + t • b3 k) (b3 k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 k)).const_add x
    have h1 : HasDerivAt (fun t : ℝ => fderiv ℝ g (x + t • b3 k) (b3 k))
        (fderiv ℝ (fun u => fderiv ℝ g u (b3 k)) x (b3 k)) 0 := by
      have hc : HasFDerivAt (fun u => fderiv ℝ g u (b3 k))
          (fderiv ℝ (fun u => fderiv ℝ g u (b3 k)) x) (x + (0 : ℝ) • b3 k) := by
        rw [zero_smul, add_zero]; exact ((hnum_r k).differentiable one_ne_zero x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have h2 : HasDerivAt (fun t : ℝ => 2 * g (x + t • b3 k)) (2 * fderiv ℝ g x (b3 k)) 0 := by
      have hc : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • b3 k) := by
        rw [zero_smul, add_zero]; exact (hg.differentiable (by norm_num) x).hasFDerivAt
      exact (hc.comp_hasDerivAt 0 hl).const_mul 2
    have hq_r : HasDerivAt (fun t : ℝ => fderiv ℝ g (x + t • b3 k) (b3 k) /
        (2 * g (x + t • b3 k)))
        ((fderiv ℝ (fun u => fderiv ℝ g u (b3 k)) x (b3 k) * (2 * g x) -
          fderiv ℝ g x (b3 k) * (2 * fderiv ℝ g x (b3 k))) / (2 * g x) ^ 2) 0 := by
      have hne : 2 * g (x + (0 : ℝ) • b3 k) ≠ 0 := by
        rw [zero_smul, add_zero]; exact (mul_pos zero_lt_two (hgpos x)).ne'
      simpa only [zero_smul, add_zero] using h1.fun_div h2 hne
    have hq_c : HasDerivAt (fun t : ℝ => a k (x + t • b3 k)) (dirDeriv b3 k (a k) x) 0 := by
      have hc : HasFDerivAt (a k) (fderiv ℝ (a k) x) (x + (0 : ℝ) • b3 k) := by
        rw [zero_smul, add_zero]; exact ((ha_c1 k).differentiable one_ne_zero x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hq_c2 : HasDerivAt (fun t : ℝ => a k (x + t • b3 k))
        ((((fderiv ℝ (fun u => fderiv ℝ g u (b3 k)) x (b3 k) * (2 * g x) -
          fderiv ℝ g x (b3 k) * (2 * fderiv ℝ g x (b3 k))) / (2 * g x) ^ 2 : ℝ) : ℂ)) 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hq_r
    rw [hq_c.unique hq_c2]
    dsimp only [a]
    norm_cast
    have hgx : g x ≠ 0 := (hgpos x).ne'
    field_simp [hgx]; ring
  have hcongr : ∫ x in boxSetND b3 L, liouvillePotentialReal g x *
        Complex.exp (-Complex.I * (⟪(2 * Real.pi) • ζ, x⟫ : ℂ)) =
      (∑ k : Fin 3, ∫ x in boxSetND b3 L, e x * dirDeriv b3 k (a k) x) +
        ∫ x in boxSetND b3 L,
          ((∑ k : Fin 3, (fderiv ℝ g x (b3 k) / (2 * g x)) ^ 2 : ℝ) : ℂ) * e x := by
    have hi_k : ∀ k : Fin 3, IntegrableOn (fun x => e x * dirDeriv b3 k (a k) x)
        (boxSetND b3 L) volume := fun k =>
      integrableOn_boxSetND_of_continuous b3 L
        (he_c1.continuous.mul ((ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
          ((ha_c1 k).continuous_fderiv one_ne_zero)))
    have hi_sum : IntegrableOn (fun x => ∑ k : Fin 3, e x * dirDeriv b3 k (a k) x)
        (boxSetND b3 L) volume := integrable_finsetSum Finset.univ fun k _ => hi_k k
    have hi_sq : IntegrableOn (fun x =>
        ((∑ k : Fin 3, (fderiv ℝ g x (b3 k) / (2 * g x)) ^ 2 : ℝ) : ℂ) * e x)
        (boxSetND b3 L) volume := by
      have hc : Continuous (fun x =>
          ((∑ k : Fin 3, (fderiv ℝ g x (b3 k) / (2 * g x)) ^ 2 : ℝ) : ℂ)) := by
        have hfun : (fun x => ((∑ k : Fin 3, (fderiv ℝ g x (b3 k) / (2 * g x)) ^ 2 : ℝ) : ℂ)) =
            fun x => ∑ k : Fin 3, a k x ^ 2 := funext fun x => by
          dsimp only [a]; push_cast; rfl
        rw [hfun]
        exact continuous_finsetSum _ fun k _ => (ha_c1 k).continuous.pow 2
      exact integrableOn_boxSetND_of_continuous b3 L (hc.mul he_c1.continuous)
    rw [← integral_finsetSum _ (fun k _ => hi_k k), ← integral_add hi_sum hi_sq]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [he_eq x, liouvillePotentialReal_eq_sum_derivs hg hgpos x]
    have hsum_a : ∑ k : Fin 3, (dirDeriv b3 k (a k) x + a k x ^ 2) =
        ((∑ k : Fin 3, (fderiv ℝ (fun u => fderiv ℝ g u (b3 k)) x (b3 k) / (2 * g x) -
          (fderiv ℝ g x (b3 k)) ^ 2 / (4 * g x ^ 2)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => hda k x
    rw [← hsum_a, Finset.sum_add_distrib, add_mul, Finset.sum_mul, Complex.ofReal_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [a]; push_cast; ring
  rw [hcongr]
  unfold distLiouvilleFourier3D
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [box_ibp_C1_3D hL k he_c1 (ha_c1 k) (ha_bdry k)]
  have hrew : ∫ x in boxSetND b3 L, dirDeriv b3 k e x * a k x =
      (-2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * ∫ x in boxSetND b3 L, a k x * e x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hde k x]; ring
  rw [hrew]; ring

/-- Explicit `C^{1,α}` approximation constant for `distLiouvilleFourier3D L (mollify3D h γ) ζ`. -/
noncomputable def distMollDiffConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_da := (1 / (2 * c_min) + Real.sqrt 3 * M₁ / (2 * c_min ^ 2)) * L₁ * (Real.sqrt 3) ^ α
  L ^ 3 * C_da * (6 * Real.pi + 3 * M₁ / c_min)

lemma distMollDiffConst3D_nonneg {L c_min M₁ L₁ α : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) : 0 ≤ distMollDiffConst3D L c_min M₁ L₁ α := by
  unfold distMollDiffConst3D; positivity

/-- **`O((1 + ‖ζ‖) h^α)` Distributional Fourier Approximation under Mollification:**
for any `C^{1,α}` conductivity `γ` (`0 < α ≤ 1`, `c_min ≤ γ ≤ C_max`, `‖Dγ‖ ≤ M₁`,
`‖Dγ(x) - Dγ(y)‖ ≤ L₁ ‖x - y‖^α`) and `0 < h ≤ 1`:
`‖distLiouvilleFourier3D L (mollify3D h γ) ζ - distLiouvilleFourier3D L γ ζ‖ ≤
  distMollDiffConst3D L c_min M₁ L₁ α * (1 + ‖ζ‖) * h ^ α`. -/
theorem norm_distLiouvilleFourier3D_mollify_sub_le {L h c_min C_max M₁ L₁ α : ℝ}
    (hL : 0 < L) (hh : 0 < h) (hh1 : h ≤ 1) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα : 0 < α) (hα1 : α ≤ 1) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁)
    (hgrad_hol : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) (ζ : R3) :
    ‖distLiouvilleFourier3D L (mollify3D h γ) ζ - distLiouvilleFourier3D L γ ζ‖ ≤
      distMollDiffConst3D L c_min M₁ L₁ α * (1 + ‖ζ‖) * h ^ α := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_abs : ∀ z : R3, |γ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  set γ_h : R3 → ℝ := mollify3D h γ
  have hsp := unrestricted_C1_alpha_grad_split hh hα hL₁ hC_pos.le hM₁ hγ hγ_abs hgrad_bd hgrad_hol
  have hm_bnd : ∀ z : R3, c_min ≤ γ_h z ∧ γ_h z ≤ C_max :=
    fun z => mollify3D_bounds hh hγ.continuous.aestronglyMeasurable hbnd z
  have hγ_pos : ∀ z : R3, 0 < γ z := fun z => lt_of_lt_of_le hc_min (hbnd z).1
  have hγh_pos : ∀ z : R3, 0 < γ_h z := fun z => lt_of_lt_of_le hc_min (hm_bnd z).1
  let a : Fin 3 → R3 → ℝ := fun k x => fderiv ℝ γ x (b3 k) / (2 * γ x)
  let ah : Fin 3 → R3 → ℝ := fun k x => fderiv ℝ γ_h x (b3 k) / (2 * γ_h x)
  let e : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ))
  have he_norm : ∀ x : R3, ‖e x‖ = 1 := fun x => by
    dsimp only [e]
    rw [show -2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ) =
      ((-2 * Real.pi * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have ha_cont : ∀ k : Fin 3, Continuous (a k) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp (hγ.continuous_fderiv one_ne_zero)).div
      (continuous_const.mul hγ.continuous) fun z => (mul_pos zero_lt_two (hγ_pos z)).ne'
  have hah_cont : ∀ k : Fin 3, Continuous (ah k) := fun k =>
    ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
      (hsp.1.continuous_fderiv (by norm_num))).div
      (continuous_const.mul hsp.1.continuous) fun z => (mul_pos zero_lt_two (hγh_pos z)).ne'
  set C_da : ℝ := (1 / (2 * c_min) + Real.sqrt 3 * M₁ / (2 * c_min ^ 2)) * L₁ * (Real.sqrt 3) ^ α
  have hCda_nn : 0 ≤ C_da := by positivity
  have hda_pt : ∀ (k : Fin 3) (x : R3), |ah k x - a k x| ≤ C_da * h ^ α := fun k x => by
    have hsplit : ah k x - a k x =
        (fderiv ℝ γ_h x (b3 k) - fderiv ℝ γ x (b3 k)) / (2 * γ_h x) +
          fderiv ℝ γ x (b3 k) * (γ x - γ_h x) / (2 * γ_h x * γ x) := by
      dsimp only [ah, a]; field_simp [(hγ_pos x).ne', (hγh_pos x).ne']; ring
    have hd_diff : |fderiv ℝ γ_h x (b3 k) - fderiv ℝ γ x (b3 k)| ≤
        L₁ * (Real.sqrt 3) ^ α * h ^ α := by
      have hsub := hsp.2.1 k x
      have hfd : fderiv ℝ (fun z => γ z - γ_h z) x (b3 k) =
          fderiv ℝ γ x (b3 k) - fderiv ℝ γ_h x (b3 k) := by
        have h1 := ((hγ.differentiable one_ne_zero x).hasFDerivAt.sub
          (hsp.1.differentiable (by norm_num) x).hasFDerivAt).fderiv
        change fderiv ℝ (γ - γ_h) x (b3 k) = _
        rw [h1]; rfl
      rw [hfd, abs_sub_comm] at hsub
      exact hsub.trans_eq (by
        rw [Real.mul_rpow (Real.sqrt_nonneg 3) hh.le]; ring)
    have hv_diff : |γ x - γ_h x| ≤ L₁ * (Real.sqrt 3) ^ (1 + α) * h ^ α := by
      have h1 := abs_mollify3D_sub_le_C1_alpha hh hα hL₁ hC_pos.le hγ hγ_abs hgrad_hol x
      rw [abs_sub_comm] at h1
      have h2a : (2 : ℝ) ^ α / 2 ≤ 1 := by
        rw [div_le_one (by norm_num : (0 : ℝ) < 2)]
        calc (2 : ℝ) ^ α ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
          _ = 2 := Real.rpow_one 2
      have hha : h ^ (1 + α) ≤ h ^ α := by
        rw [Real.rpow_add hh, Real.rpow_one]
        exact mul_le_of_le_one_left (Real.rpow_nonneg hh.le _) hh1
      calc |γ x - γ_h x| ≤ (2 ^ α / 2) * L₁ * (Real.sqrt 3 * h) ^ (1 + α) := h1
        _ ≤ 1 * L₁ * ((Real.sqrt 3) ^ (1 + α) * h ^ α) := by
            rw [Real.mul_rpow (Real.sqrt_nonneg 3) hh.le]
            exact mul_le_mul (mul_le_mul_of_nonneg_right h2a hL₁)
              (mul_le_mul_of_nonneg_left hha (Real.rpow_nonneg (Real.sqrt_nonneg 3) _))
              (by positivity) (by positivity)
        _ = L₁ * (Real.sqrt 3) ^ (1 + α) * h ^ α := by ring
    have hdγ_le : |fderiv ℝ γ x (b3 k)| ≤ M₁ := by
      calc |fderiv ℝ γ x (b3 k)| = ‖fderiv ℝ γ x (b3 k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ x‖ * ‖b3 k‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ γ x‖ := by rw [b3.orthonormal.1 k, mul_one]
        _ ≤ M₁ := hgrad_bd x
    have ht1 : |(fderiv ℝ γ_h x (b3 k) - fderiv ℝ γ x (b3 k)) / (2 * γ_h x)| ≤
        (1 / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ α * h ^ α := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hγh_pos x))]
      calc |fderiv ℝ γ_h x (b3 k) - fderiv ℝ γ x (b3 k)| / (2 * γ_h x)
          ≤ (L₁ * (Real.sqrt 3) ^ α * h ^ α) / (2 * c_min) :=
            div_le_div₀ (by positivity) hd_diff (by positivity) (by linarith [(hm_bnd x).1])
        _ = _ := by ring
    have ht2 : |fderiv ℝ γ x (b3 k) * (γ x - γ_h x) / (2 * γ_h x * γ x)| ≤
        (Real.sqrt 3 * M₁ / (2 * c_min ^ 2)) * L₁ * (Real.sqrt 3) ^ α * h ^ α := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos zero_lt_two (hγh_pos x)) (hγ_pos x))]
      have hden : 2 * c_min ^ 2 ≤ 2 * γ_h x * γ x := by
        have h1 : c_min * c_min ≤ γ_h x * γ x :=
          mul_le_mul (hm_bnd x).1 (hbnd x).1 hc_min.le (hγh_pos x).le
        nlinarith
      have hnum : |fderiv ℝ γ x (b3 k)| * |γ x - γ_h x| ≤
          M₁ * (L₁ * (Real.sqrt 3) ^ (1 + α) * h ^ α) :=
        mul_le_mul hdγ_le hv_diff (abs_nonneg _) hM₁
      have hsq3 : (Real.sqrt 3) ^ (1 + α) = Real.sqrt 3 * (Real.sqrt 3) ^ α := by
        rw [Real.rpow_add (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)), Real.rpow_one]
      calc |fderiv ℝ γ x (b3 k)| * |γ x - γ_h x| / (2 * γ_h x * γ x)
          ≤ (M₁ * (L₁ * (Real.sqrt 3) ^ (1 + α) * h ^ α)) / (2 * c_min ^ 2) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = _ := by rw [hsq3]; ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [C_da]; ring))
  have ha_le : ∀ (k : Fin 3) (x : R3), |a k x| ≤ M₁ / (2 * c_min) := fun k x => by
    dsimp only [a]; rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hγ_pos x))]
    have hd : |fderiv ℝ γ x (b3 k)| ≤ M₁ := by
      calc |fderiv ℝ γ x (b3 k)| = ‖fderiv ℝ γ x (b3 k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ x‖ * ‖b3 k‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ γ x‖ := by rw [b3.orthonormal.1 k, mul_one]
        _ ≤ M₁ := hgrad_bd x
    exact div_le_div₀ hM₁ hd (by positivity) (by linarith [(hbnd x).1])
  have hah_le : ∀ (k : Fin 3) (x : R3), |ah k x| ≤ M₁ / (2 * c_min) := fun k x => by
    dsimp only [ah]; rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hγh_pos x))]
    exact div_le_div₀ hM₁ (abs_fderiv_mollify3D_le_C1 hh hC_pos.le hM₁ hγ hγ_abs hgrad_bd k x)
      (by positivity) (by linarith [(hm_bnd x).1])
  have hvol : (volume (boxSetND b3 L)).toReal = L ^ 3 := by
    have hpre := preimage_boxCoordEquiv_boxSetND b3 L
    have hmp := measurePreserving_boxCoordEquiv b3
    rw [← hmp.measure_preimage (measurableSet_boxSetND b3 L).nullMeasurableSet, hpre,
      volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
  -- Bound the linear part (sum over k < 3)
  have hlin_bd : ‖(∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, (ah k x : ℂ) * e x) -
      (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
        ∫ x in boxSetND b3 L, (a k x : ℂ) * e x)‖ ≤
      6 * Real.pi * L ^ 3 * C_da * ‖ζ‖ * h ^ α := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k : Fin 3,
        ‖(2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
            (∫ x in boxSetND b3 L, (ah k x : ℂ) * e x) -
          (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
            (∫ x in boxSetND b3 L, (a k x : ℂ) * e x)‖ ≤
          2 * Real.pi * L ^ 3 * C_da * ‖ζ‖ * h ^ α := fun k => by
      rw [← mul_sub, norm_mul]
      have hi1 : IntegrableOn (fun x => (ah k x : ℂ) * e x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((Complex.continuous_ofReal.comp (hah_cont k)).mul he_cont)
      have hi2 : IntegrableOn (fun x => (a k x : ℂ) * e x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((Complex.continuous_ofReal.comp (ha_cont k)).mul he_cont)
      rw [← integral_sub hi1 hi2]
      have hc1 : ‖2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)‖ ≤ 2 * Real.pi * ‖ζ‖ := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
          Real.norm_eq_abs]
        have hcs : |⟪b3 k, ζ⟫| ≤ ‖ζ‖ := by
          calc |⟪b3 k, ζ⟫| ≤ ‖b3 k‖ * ‖ζ‖ := abs_real_inner_le_norm _ _
            _ = ‖ζ‖ := by rw [b3.orthonormal.1 k, one_mul]
        exact mul_le_mul_of_nonneg_left hcs (by positivity)
      have hc2 : ‖∫ x in boxSetND b3 L, ((ah k x : ℂ) * e x - (a k x : ℂ) * e x)‖ ≤
          L ^ 3 * (C_da * h ^ α) := by
        calc ‖∫ x in boxSetND b3 L, ((ah k x : ℂ) * e x - (a k x : ℂ) * e x)‖
            ≤ ∫ x in boxSetND b3 L, ‖(ah k x : ℂ) * e x - (a k x : ℂ) * e x‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _x in boxSetND b3 L, C_da * h ^ α := by
              refine setIntegral_mono_on (hi1.sub hi2).norm
                ((integrableOn_boxSetND_of_continuous b3 L
                  (continuous_const : Continuous fun _ : R3 => ((C_da * h ^ α : ℝ) : ℂ))).re)
                (measurableSet_boxSetND b3 L) fun x _ => ?_
              rw [← sub_mul, norm_mul, he_norm x, mul_one, ← Complex.ofReal_sub,
                Complex.norm_real, Real.norm_eq_abs]
              exact hda_pt k x
          _ = L ^ 3 * (C_da * h ^ α) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
      exact (mul_le_mul hc1 hc2 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    calc ∑ k : Fin 3, ‖(2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
            (∫ x in boxSetND b3 L, (ah k x : ℂ) * e x) -
          (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
            (∫ x in boxSetND b3 L, (a k x : ℂ) * e x)‖
        ≤ ∑ _k : Fin 3, (2 * Real.pi * L ^ 3 * C_da * ‖ζ‖ * h ^ α) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = 6 * Real.pi * L ^ 3 * C_da * ‖ζ‖ * h ^ α := by simp; ring
  -- Bound the quadratic part
  have hsq_bd : ‖(∫ x in boxSetND b3 L, ((∑ k : Fin 3, ah k x ^ 2 : ℝ) : ℂ) * e x) -
      (∫ x in boxSetND b3 L, ((∑ k : Fin 3, a k x ^ 2 : ℝ) : ℂ) * e x)‖ ≤
      L ^ 3 * (3 * M₁ / c_min) * C_da * h ^ α := by
    have hi1 : IntegrableOn (fun x => ((∑ k : Fin 3, ah k x ^ 2 : ℝ) : ℂ) * e x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun k _ => (hah_cont k).pow 2)).mul he_cont)
    have hi2 : IntegrableOn (fun x => ((∑ k : Fin 3, a k x ^ 2 : ℝ) : ℂ) * e x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun k _ => (ha_cont k).pow 2)).mul he_cont)
    rw [← integral_sub hi1 hi2]
    calc ‖∫ x in boxSetND b3 L, (((∑ k : Fin 3, ah k x ^ 2 : ℝ) : ℂ) * e x -
            ((∑ k : Fin 3, a k x ^ 2 : ℝ) : ℂ) * e x)‖
        ≤ ∫ x in boxSetND b3 L, ‖((∑ k : Fin 3, ah k x ^ 2 : ℝ) : ℂ) * e x -
            ((∑ k : Fin 3, a k x ^ 2 : ℝ) : ℂ) * e x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _x in boxSetND b3 L, (3 * M₁ / c_min) * C_da * h ^ α := by
          refine setIntegral_mono_on (hi1.sub hi2).norm
            ((integrableOn_boxSetND_of_continuous b3 L
              (continuous_const : Continuous fun _ : R3 =>
                (((3 * M₁ / c_min) * C_da * h ^ α : ℝ) : ℂ))).re)
            (measurableSet_boxSetND b3 L) fun x _ => ?_
          rw [← sub_mul, norm_mul, he_norm x, mul_one, ← Complex.ofReal_sub,
            Complex.norm_real, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have htk : ∀ k : Fin 3, |ah k x ^ 2 - a k x ^ 2| ≤ (M₁ / c_min) * C_da * h ^ α :=
            fun k => by
              rw [show ah k x ^ 2 - a k x ^ 2 = (ah k x + a k x) * (ah k x - a k x) by ring,
                abs_mul]
              have hsum : |ah k x + a k x| ≤ M₁ / c_min := by
                calc |ah k x + a k x| ≤ |ah k x| + |a k x| := abs_add_le _ _
                  _ ≤ M₁ / (2 * c_min) + M₁ / (2 * c_min) := add_le_add (hah_le k x) (ha_le k x)
                  _ = M₁ / c_min := by ring
              exact (mul_le_mul hsum (hda_pt k x) (abs_nonneg _) (by positivity)).trans_eq (by ring)
          calc ∑ k : Fin 3, |ah k x ^ 2 - a k x ^ 2|
              ≤ ∑ _k : Fin 3, ((M₁ / c_min) * C_da * h ^ α) :=
                Finset.sum_le_sum fun k _ => htk k
            _ = (3 * M₁ / c_min) * C_da * h ^ α := by simp; ring
      _ = L ^ 3 * (3 * M₁ / c_min) * C_da * h ^ α := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]; ring
  -- Combine linear and quadratic bounds
  unfold distLiouvilleFourier3D distMollDiffConst3D
  change ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, (ah k x : ℂ) * e x) +
        ∫ x in boxSetND b3 L, ((∑ k : Fin 3, ah k x ^ 2 : ℝ) : ℂ) * e x) -
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, (a k x : ℂ) * e x) +
        ∫ x in boxSetND b3 L, ((∑ k : Fin 3, a k x ^ 2 : ℝ) : ℂ) * e x)‖ ≤ _
  rw [show ∀ u₁ v₁ u₂ v₂ : ℂ, (u₁ + v₁) - (u₂ + v₂) = (u₁ - u₂) + (v₁ - v₂) by intros; ring]
  refine (norm_add_le _ _).trans ((add_le_add hlin_bd hsq_bd).trans ?_)
  have h1 : ‖ζ‖ ≤ 1 + ‖ζ‖ := by linarith
  have h2 : (1 : ℝ) ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
  have hp1 : 6 * Real.pi * L ^ 3 * C_da * ‖ζ‖ * h ^ α ≤
      6 * Real.pi * L ^ 3 * C_da * (1 + ‖ζ‖) * h ^ α := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * Real.pi * L ^ 3 * C_da)
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hh.le _)
  have hp2 : L ^ 3 * (3 * M₁ / c_min) * C_da * h ^ α ≤
      L ^ 3 * (3 * M₁ / c_min) * C_da * (1 + ‖ζ‖) * h ^ α := by
    have hcoeff : 0 ≤ L ^ 3 * (3 * M₁ / c_min) * C_da := by positivity
    have := mul_le_mul_of_nonneg_left h2 hcoeff
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hh.le _)
  dsimp only [C_da] at hp1 hp2 ⊢
  linarith

/-- Exact cancellation of `O(s²)` in the pair dot product `ζ(1) · ζ(-1) = ‖ξ‖² / 2`:
`∑_j (ζ(1) · b j) * (ζ(-1) · b j) = ‖ξ‖² / 2` for ANY orthonormal basis `b` of `R3`. -/
theorem sum_evalRND_cgoSignedVec3D_pair (b : OrthonormalBasis (Fin 3) ℝ R3) (ξ : R3) (s : ℝ) :
    ∑ j : Fin 3, evalRND (cgoSignedVec3D ξ s 1) (b j) *
        evalRND (cgoSignedVec3D ξ s (-1)) (b j) = ((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) := by
  have h1 : ∑ j : Fin 3, (evalRND (cgoSignedVec3D ξ s 1) (b j)) ^ 2 = 0 := by
    rw [sum_sq_evalRND_orthonormalBasis, cdotND_cgoSignedVec3D_self ξ s 1 (by norm_num)]
  have h2 : ∑ j : Fin 3, (evalRND (cgoSignedVec3D ξ s (-1)) (b j)) ^ 2 = 0 := by
    rw [sum_sq_evalRND_orthonormalBasis, cdotND_cgoSignedVec3D_self ξ s (-1) (by norm_num)]
  have hsum : ∑ j : Fin 3,
      (evalRND (cgoSignedVec3D ξ s 1) (b j) + evalRND (cgoSignedVec3D ξ s (-1)) (b j)) ^ 2 =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ j : Fin 3,
        (evalRND (cgoSignedVec3D ξ s 1) (b j) + evalRND (cgoSignedVec3D ξ s (-1)) (b j)) ^ 2 =
          ((⟪b j, ξ⟫ ^ 2 : ℝ) : ℂ) := fun j => by
      rw [evalRND_cgoSignedVec3D_add, real_inner_comm]; push_cast; ring
    simp_rw [hpt, ← Complex.ofReal_sum]
    congr 1
    have hnorm := (b.repr.norm_map ξ).symm
    have hsq : ‖ξ‖ ^ 2 = ‖b.repr ξ‖ ^ 2 := by rw [hnorm]
    rw [hsq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun j _ => by rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs]
  have hpol : 2 * ∑ j : Fin 3, evalRND (cgoSignedVec3D ξ s 1) (b j) *
        evalRND (cgoSignedVec3D ξ s (-1)) (b j) =
      (∑ j : Fin 3, (evalRND (cgoSignedVec3D ξ s 1) (b j) +
          evalRND (cgoSignedVec3D ξ s (-1)) (b j)) ^ 2) -
        (∑ j : Fin 3, (evalRND (cgoSignedVec3D ξ s 1) (b j)) ^ 2) -
        (∑ j : Fin 3, (evalRND (cgoSignedVec3D ξ s (-1)) (b j)) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, h1, h2, sub_zero, sub_zero] at hpol
  push_cast at hpol ⊢
  linear_combination hpol / 2

/-- `L²(Q_L)` bound for `cgoFinRem3D` directly from `∑_{n ∈ F} ‖c n‖² ≤ ρ_sq`. -/
lemma cgo_fin_rem_L2_le_of_sum_3D (ξ : R3) {L ρ_sq : ℝ} (hL : 0 < L)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ρ_sq) :
    ∫ x in boxSetND b3 L, ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2 ≤ (2 * L) ^ 3 * ρ_sq := by
  have h2L : 0 < 2 * L := by positivity
  have hc_r : Continuous (fun x => ‖cgoFinRem3D ξ (2 * L) F c x‖ ^ 2) :=
    (contDiff_cgoFinRem3D ξ (2 * L) F c).continuous.norm.pow 2
  have h1 := setIntegral_boxSetND_b3_le_torus ξ hL hc_r (fun _ => sq_nonneg _)
  have h2 : ∫ τ, ‖cgoFinRem3D ξ (2 * L) F c (torusToBoxND (cgoFrameND hd3 ξ) (2 * L) τ)‖ ^ 2
      ∂(torusMeasureND 3) = ∑ n ∈ F, ‖c n‖ ^ 2 :=
    integral_norm_sq_finSum_shiftedMode_torus (cgoFrameND hd3 ξ) h2L F c
  exact h1.trans (by rw [h2]; exact mul_le_mul_of_nonneg_left hc_sum (by positivity))

/-- `L²(Q_L)` gradient bound for `cgoFinRem3D` directly from `∑_{n ∈ F} ‖κ_n‖² ‖c n‖² ≤ G_sq`. -/
lemma cgo_fin_rem_grad_L2_le_of_sum_3D (ξ : R3) {L G_sq : ℝ} (hL : 0 < L)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    (hgrad_sum : ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤ G_sq) :
    ∫ x in boxSetND b3 L,
        ∑ j : Fin 3, ‖dirDeriv (cgoFrameND hd3 ξ) j (cgoFinRem3D ξ (2 * L) F c) x‖ ^ 2 ≤
      (2 * L) ^ 3 * G_sq := by
  have h2L : 0 < 2 * L := by positivity
  set b := cgoFrameND hd3 ξ
  let ψ := cgoFinRem3D ξ (2 * L) F c
  have hψ_sm : ContDiff ℝ 2 ψ := (contDiff_cgoFinRem3D ξ (2 * L) F c).of_le (by simp)
  have hdir_ψ : ∀ (j : Fin 3) (x : R3),
      dirDeriv b j ψ x = ∑ n ∈ F, (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n) *
        shiftedModeND hd3 b (2 * L) n x := fun j x => by
    unfold ψ cgoFinRem3D dirDeriv
    rw [fderiv_fun_sum fun n _ => (contDiff_const.mul
      (contDiff_shiftedModeND b (2 * L) n)).differentiable (by simp) x,
      FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fderiv_const_mul ((contDiff_shiftedModeND b (2 * L) n).differentiable (by simp) x),
      smul_apply, smul_eq_mul]
    have hd := dirDeriv_shiftedModeND b (2 * L) n j x
    unfold dirDeriv at hd; rw [hd]; ring
  have hi_j : ∀ j : Fin 3, IntegrableOn (fun x => ‖dirDeriv b j ψ x‖ ^ 2)
      (boxSetND b3 L) volume := fun j =>
    (integrableOn_boxSetND_of_continuous b3 L
      (Complex.continuous_ofReal.comp ((continuous_dirDeriv b j hψ_sm).norm.pow 2))).re
  rw [integral_finsetSum _ fun j _ => hi_j j]
  have hterm : ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, ‖dirDeriv b j ψ x‖ ^ 2 ≤
        (2 * L) ^ 3 * ∑ n ∈ F, (shiftedFreqND hd3 (2 * L) n j) ^ 2 * ‖c n‖ ^ 2 := fun j => by
    have hc : Continuous (fun x => ‖dirDeriv b j ψ x‖ ^ 2) :=
      (continuous_dirDeriv b j hψ_sm).norm.pow 2
    have h1 := setIntegral_boxSetND_b3_le_torus ξ hL hc (fun _ => sq_nonneg _)
    have h2 : ∫ τ, ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2 ∂(torusMeasureND 3) =
        ∑ n ∈ F, (shiftedFreqND hd3 (2 * L) n j) ^ 2 * ‖c n‖ ^ 2 := by
      have heq : (fun τ => ‖dirDeriv b j ψ (torusToBoxND b (2 * L) τ)‖ ^ 2) =
          fun τ => ‖∑ n ∈ F, (Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n) *
            shiftedModeND hd3 b (2 * L) n (torusToBoxND b (2 * L) τ)‖ ^ 2 :=
        funext fun τ => by rw [hdir_ψ j]
      rw [heq, integral_norm_sq_finSum_shiftedMode_torus b h2L F
        (fun n => Complex.I * (shiftedFreqND hd3 (2 * L) n j : ℂ) * c n)]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs]
    exact h1.trans_eq (by rw [h2])
  calc ∑ j : Fin 3, ∫ x in boxSetND b3 L, ‖dirDeriv b j ψ x‖ ^ 2
      ≤ ∑ j : Fin 3, ((2 * L) ^ 3 * ∑ n ∈ F, (shiftedFreqND hd3 (2 * L) n j) ^ 2 * ‖c n‖ ^ 2) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (2 * L) ^ 3 * ∑ n ∈ F, (∑ j : Fin 3, (shiftedFreqND hd3 (2 * L) n j) ^ 2) * ‖c n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun n _ => (Finset.sum_mul ..).symm
    _ = (2 * L) ^ 3 * ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun n _ => by rw [norm_sq_shiftedFreqVec3D]
    _ ≤ (2 * L) ^ 3 * G_sq := mul_le_mul_of_nonneg_left hgrad_sum (by positivity)

/-- Explicit constant for the rough bilinear perturbation `∫ (γ - γ_h) ∇u₁ · ∇u₂` (zero `O(s²)`
and zero `O(s)` growth thanks to exact CGO pair cancellations `ζ(1)·ζ(-1) = ‖ξ‖²/2` and
`ζ(1)+ζ(-1) = -ξ`). -/
noncomputable def roughBilinPerturbConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_η := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  let C_a := Real.sqrt 3 * M₁ / (2 * c_min)
  let R0 := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  C_η * (2 * L) ^ 3 *
    ((1 / 2 + 3 * C_a + 3 * C_a ^ 2) * (1 + R0) ^ 2 +
      2 * Real.sqrt 3 * (2 * Real.sqrt 2 + C_a) * (1 + R0) * R0 + R0 ^ 2)

lemma roughBilinPerturbConst3D_nonneg {L c_min M₁ L₁ α : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) : 0 ≤ roughBilinPerturbConst3D L c_min M₁ L₁ α := by
  unfold roughBilinPerturbConst3D
  have hR0 : 0 ≤ 2 * roughCgoSrcConst3D L c_min M₁ L₁ α :=
    mul_nonneg zero_le_two (roughCgoSrcConst3D_nonneg hc hM₁ hL₁)
  have hCη : 0 ≤ (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α) := by positivity
  have hCa : 0 ≤ Real.sqrt 3 * M₁ / (2 * c_min) := by positivity
  positivity

private lemma rough_bilin_perturb_pt_bound_3D {L c_min C_max M₁ L₁ α : ℝ}
    (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) (hα : 0 < α)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁)
    (hgrad_hol : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (ξ : R3) {s : ℝ} (hs1 : 1 ≤ s) (hξs : ‖ξ‖ ≤ 2 * s)
    (F₁ F₂ : Finset (Fin 3 → ℤ)) (c₁ c₂ : (Fin 3 → ℤ) → ℂ) (x : R3) :
    let γ_h := mollify3D s⁻¹ γ
    let u₁ := fun z => (realCondSqrt γ_h z)⁻¹ * cgoFinWave3D ξ s (2 * L) 1 F₁ c₁ z
    let u₂ := fun z => (realCondSqrt γ_h z)⁻¹ * cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂ z
    let b := cgoFrameND hd3 ξ
    let C_η : ℝ := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
    let C_a : ℝ := Real.sqrt 3 * M₁ / (2 * c_min)
    let ψ₁ : R3 → ℂ := cgoFinRem3D ξ (2 * L) F₁ c₁
    let ψ₂ : R3 → ℂ := cgoFinRem3D ξ (2 * L) F₂ c₂
    let G1 : R3 → ℝ := fun z => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b j ψ₁ z‖ ^ 2)
    let G2 : R3 → ℝ := fun z => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b j ψ₂ z‖ ^ 2)
    let K_A : ℝ := (1 / 2 + 3 * C_a + 3 * C_a ^ 2) * (1 + ‖ξ‖ ^ 2)
    let K_B : ℝ := Real.sqrt 3 * (2 * Real.sqrt 2 + C_a) * s
    ‖((γ x - γ_h x : ℝ) : ℂ) * ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k u₂ x‖ ≤
      C_η * s ^ (-(1 + α)) *
        (K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) +
          K_B * (G2 x + ‖ψ₁ x‖ * G2 x) +
          K_B * (G1 x + ‖ψ₂ x‖ * G1 x) + G1 x * G2 x) := by
  intro γ_h u₁ u₂ b C_η C_a ψ₁ ψ₂ G1 G2 K_A K_B
  have hs : 0 < s := by linarith
  have hh : 0 < s⁻¹ := inv_pos.mpr hs
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_abs : ∀ z : R3, |γ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  have hγh_c2 : ContDiff ℝ 2 γ_h :=
    (contDiff_mollify3D_two hh hC_pos.le hγ.continuous.aestronglyMeasurable hγ_abs).1
  have hγh_bnd : ∀ z : R3, c_min ≤ γ_h z ∧ γ_h z ≤ C_max :=
    fun z => mollify3D_bounds hh hγ.continuous.aestronglyMeasurable hbnd z
  have hγh_pos : ∀ z : R3, 0 < γ_h z := fun z => lt_of_lt_of_le hc_min (hγh_bnd z).1
  set β := cgoBetaND ξ s
  have hβ_le : β ≤ 2 * s := by
    dsimp only [β]; unfold cgoBetaND
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξs 2
    nlinarith
  have hCη_nn : 0 ≤ C_η := by positivity
  have hCa_nn : 0 ≤ C_a := by positivity
  have hKA_nn : 0 ≤ K_A := by positivity
  let ζ₁ : Fin 3 → ℂ := fun j => evalRND (cgoSignedVec3D ξ s 1) (b j)
  let ζ₂ : Fin 3 → ℂ := fun j => evalRND (cgoSignedVec3D ξ s (-1)) (b j)
  let a_h : Fin 3 → R3 → ℂ := fun j z => ((fderiv ℝ γ_h z (b j) / (2 * γ_h z) : ℝ) : ℂ)
  have hsinv_c2 : ContDiff ℝ 2 (fun z => (realCondSqrt γ_h z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hγh_pos z)).comp z
      (contDiff_realCondSqrt hγh_c2 hγh_pos).contDiffAt
  -- Exact derivative of u_i along b j
  have hdu : ∀ (σ : ℝ) (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (j : Fin 3) (x : R3),
      dirDeriv b j (fun z => (realCondSqrt γ_h z)⁻¹ * cgoFinWave3D ξ s (2 * L) σ F c z) x =
        (realCondSqrt γ_h x)⁻¹ * cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
          ((Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j) - a_h j x) *
              (1 + cgoFinRem3D ξ (2 * L) F c x) +
            dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x) := fun σ F c j x => by
    have hv_d := ((contDiff_cgoFinWave3D ξ s (2 * L) σ F c).differentiable (by simp) x)
    have hpw_d := ((contDiff_cgoPlaneWaveND (cgoSignedVec3D ξ s σ)).differentiable (by simp) x)
    have hrem_d := ((contDiff_cgoFinRem3D ξ (2 * L) F c).differentiable (by simp) x)
    rw [dirDeriv_mul b j (hsinv_c2.differentiable (by norm_num) x) hv_d]
    have hd_sinv : dirDeriv b j (fun z => (realCondSqrt γ_h z)⁻¹) x =
        -a_h j x * (realCondSqrt γ_h x)⁻¹ := by
      have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt t)⁻¹)
          (-(2 * (Real.sqrt (γ_h x)) ^ 3)⁻¹) (γ_h x) := by
        have hi1 := (Real.hasDerivAt_sqrt (hγh_pos x).ne').inv
          (Real.sqrt_pos.mpr (hγh_pos x)).ne'
        convert hi1 using 1
        have hsp : Real.sqrt (γ_h x) ≠ 0 := (Real.sqrt_pos.mpr (hγh_pos x)).ne'
        field_simp [hsp]
      have h2 := (Complex.ofRealCLM.hasFDerivAt.comp (γ_h x) h1.hasFDerivAt).comp x
        (hγh_c2.differentiable (by norm_num) x).hasFDerivAt
      have hfun : (fun z => (realCondSqrt γ_h z)⁻¹) =
          (Complex.ofRealCLM ∘ (fun t : ℝ => (Real.sqrt t)⁻¹)) ∘ γ_h :=
        funext fun z => by simp [realCondSqrt]
      unfold dirDeriv
      rw [hfun, h2.fderiv]
      simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
        ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, a_h, realCondSqrt]
      norm_cast
      have hsp : Real.sqrt (γ_h x) ≠ 0 := (Real.sqrt_pos.mpr (hγh_pos x)).ne'
      field_simp [hsp, (hγh_pos x).ne']
      rw [Real.sq_sqrt (hγh_pos x).le]
    have hd_v : dirDeriv b j (cgoFinWave3D ξ s (2 * L) σ F c) x =
        cgoPlaneWaveND (cgoSignedVec3D ξ s σ) x *
          (Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j) * (1 + cgoFinRem3D ξ (2 * L) F c x) +
            dirDeriv b j (cgoFinRem3D ξ (2 * L) F c) x) := by
      unfold cgoFinWave3D
      have h1r_d : DifferentiableAt ℝ (fun z => (1 : ℂ) + cgoFinRem3D ξ (2 * L) F c z) x :=
        (contDiff_const.add (contDiff_cgoFinRem3D ξ (2 * L) F c)).differentiable (by simp) x
      rw [dirDeriv_mul b j hpw_d h1r_d,
        dirDeriv_cgoPlaneWaveND b j (cgoSignedVec3D ξ s σ) x,
        dirDeriv_add b j (differentiableAt_const (1 : ℂ)) hrem_d]
      have hd1 : dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 := by unfold dirDeriv; simp
      rw [hd1, zero_add]; ring
    rw [hd_sinv, hd_v]
    unfold cgoFinWave3D; ring
  -- Pointwise bounds on η_h, a_h, ζ_1, ζ_2
  have hη_pt : ∀ x : R3, ‖((γ x - γ_h x : ℝ) : ℂ) / (γ_h x : ℂ)‖ ≤ C_η * s ^ (-(1 + α)) :=
    fun x => by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (hγh_pos x)]
      have hsub := abs_mollify3D_sub_le_C1_alpha hh hα hL₁ hC_pos.le hγ hγ_abs hgrad_hol x
      rw [abs_sub_comm] at hsub
      have hpow : (Real.sqrt 3 * s⁻¹) ^ (1 + α) = (Real.sqrt 3) ^ (1 + α) * s ^ (-(1 + α)) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 3) (inv_nonneg.mpr hs.le), Real.inv_rpow hs.le,
          ← Real.rpow_neg hs.le]
      calc |γ x - γ_h x| / γ_h x
          ≤ ((2 ^ α / 2) * L₁ * (Real.sqrt 3 * s⁻¹) ^ (1 + α)) / c_min :=
            div_le_div₀ (by positivity) hsub hc_min (hγh_bnd x).1
        _ = C_η * s ^ (-(1 + α)) := by rw [hpow]; dsimp only [C_η]; ring
  have hah_bd : ∀ (j : Fin 3) (x : R3), ‖a_h j x‖ ≤ C_a := fun j x => by
    dsimp only [a_h]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos zero_lt_two (hγh_pos x))]
    have hfd := abs_fderiv_mollify3D_unit_le_C1 hh hC_pos.le hM₁ hγ hγ_abs hgrad_bd
      (b.orthonormal.1 j) x
    exact div_le_div₀ (by positivity) hfd (by positivity) (by linarith [(hγh_bnd x).1])
  have hζ_bd : ∀ (j : Fin 3) (σ : ℝ), σ ^ 2 = 1 → ∀ x : R3,
      ‖Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j) - a_h j x‖ ≤ (2 * Real.sqrt 2 + C_a) * s :=
    fun j σ hσ x => by
      have h1 := norm_sub_le (Complex.I * evalRND (cgoSignedVec3D ξ s σ) (b j)) (a_h j x)
      rw [norm_mul, Complex.norm_I, one_mul] at h1
      have h2 : ‖evalRND (cgoSignedVec3D ξ s σ) (b j)‖ ≤ 2 * Real.sqrt 2 * s := by
        calc _ ≤ Real.sqrt 2 * β :=
              norm_evalRND_cgoSignedVec3D_le ξ hs σ hσ (b j) (b.orthonormal.1 j)
          _ ≤ Real.sqrt 2 * (2 * s) := mul_le_mul_of_nonneg_left hβ_le (Real.sqrt_nonneg 2)
          _ = 2 * Real.sqrt 2 * s := by ring
      have h3 : C_a ≤ C_a * s := le_mul_of_one_le_right hCa_nn hs1
      linarith [hah_bd j x]
  -- Pointwise norm bound on the integrand via basis rotation b3 → b and exact cancellations
  have hpt : ∀ x : R3,
      ‖((γ x - γ_h x : ℝ) : ℂ) * ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k u₂ x‖ ≤
        C_η * s ^ (-(1 + α)) *
          (K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) +
            K_B * (G2 x + ‖ψ₁ x‖ * G2 x) +
            K_B * (G1 x + ‖ψ₂ x‖ * G1 x) + G1 x * G2 x) := fun x => by
    have hrot : ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k u₂ x =
        ∑ j : Fin 3, dirDeriv b j u₁ x * dirDeriv b j u₂ x :=
      sum_clm_mul_orthonormal b3 b (fderiv ℝ u₁ x) (fderiv ℝ u₂ x)
    rw [hrot]
    have hfac : ((γ x - γ_h x : ℝ) : ℂ) * ∑ j : Fin 3, dirDeriv b j u₁ x * dirDeriv b j u₂ x =
        (((γ x - γ_h x : ℝ) : ℂ) / (γ_h x : ℂ)) * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) *
          ((∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * (Complex.I * ζ₂ j - a_h j x)) *
              ((1 + ψ₁ x) * (1 + ψ₂ x)) +
            (1 + ψ₁ x) * ∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * dirDeriv b j ψ₂ x +
            (1 + ψ₂ x) * ∑ j : Fin 3, (Complex.I * ζ₂ j - a_h j x) * dirDeriv b j ψ₁ x +
            ∑ j : Fin 3, dirDeriv b j ψ₁ x * dirDeriv b j ψ₂ x) := by
      have hinv2 : (realCondSqrt γ_h x)⁻¹ * (realCondSqrt γ_h x)⁻¹ = ((γ_h x : ℂ))⁻¹ := by
        unfold realCondSqrt
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hγh_pos x).le]
      have hterm : ∀ j : Fin 3,
          dirDeriv b j u₁ x * dirDeriv b j u₂ x =
            ((γ_h x : ℂ))⁻¹ * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) *
              (((Complex.I * ζ₁ j - a_h j x) * (Complex.I * ζ₂ j - a_h j x)) *
                  ((1 + ψ₁ x) * (1 + ψ₂ x)) +
                (1 + ψ₁ x) * ((Complex.I * ζ₁ j - a_h j x) * dirDeriv b j ψ₂ x) +
                (1 + ψ₂ x) * ((Complex.I * ζ₂ j - a_h j x) * dirDeriv b j ψ₁ x) +
                dirDeriv b j ψ₁ x * dirDeriv b j ψ₂ x) := fun j => by
        rw [hdu 1 F₁ c₁ j x, hdu (-1) F₂ c₂ j x]
        have hpw := cgoPlaneWaveND_signed_mul ξ s x
        dsimp only [ζ₁, ζ₂, ψ₁, ψ₂]
        calc (realCondSqrt γ_h x)⁻¹ * cgoPlaneWaveND (cgoSignedVec3D ξ s 1) x *
              ((Complex.I * evalRND (cgoSignedVec3D ξ s 1) (b j) - a_h j x) *
                  (1 + cgoFinRem3D ξ (2 * L) F₁ c₁ x) +
                dirDeriv b j (cgoFinRem3D ξ (2 * L) F₁ c₁) x) *
              ((realCondSqrt γ_h x)⁻¹ * cgoPlaneWaveND (cgoSignedVec3D ξ s (-1)) x *
                ((Complex.I * evalRND (cgoSignedVec3D ξ s (-1)) (b j) - a_h j x) *
                    (1 + cgoFinRem3D ξ (2 * L) F₂ c₂ x) +
                  dirDeriv b j (cgoFinRem3D ξ (2 * L) F₂ c₂) x))
            = ((realCondSqrt γ_h x)⁻¹ * (realCondSqrt γ_h x)⁻¹) *
                (cgoPlaneWaveND (cgoSignedVec3D ξ s 1) x *
                  cgoPlaneWaveND (cgoSignedVec3D ξ s (-1)) x) *
                (((Complex.I * evalRND (cgoSignedVec3D ξ s 1) (b j) - a_h j x) *
                    (Complex.I * evalRND (cgoSignedVec3D ξ s (-1)) (b j) - a_h j x)) *
                    ((1 + cgoFinRem3D ξ (2 * L) F₁ c₁ x) * (1 + cgoFinRem3D ξ (2 * L) F₂ c₂ x)) +
                  (1 + cgoFinRem3D ξ (2 * L) F₁ c₁ x) *
                    ((Complex.I * evalRND (cgoSignedVec3D ξ s 1) (b j) - a_h j x) *
                      dirDeriv b j (cgoFinRem3D ξ (2 * L) F₂ c₂) x) +
                  (1 + cgoFinRem3D ξ (2 * L) F₂ c₂ x) *
                    ((Complex.I * evalRND (cgoSignedVec3D ξ s (-1)) (b j) - a_h j x) *
                      dirDeriv b j (cgoFinRem3D ξ (2 * L) F₁ c₁) x) +
                  dirDeriv b j (cgoFinRem3D ξ (2 * L) F₁ c₁) x *
                    dirDeriv b j (cgoFinRem3D ξ (2 * L) F₂ c₂) x) := by ring
          _ = _ := by rw [hinv2, hpw]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [div_eq_mul_inv]; ring
    rw [hfac, norm_mul, norm_mul]
    have hexp1 : ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, mul_one]
    -- Bound the 4 inner terms
    have hA_coeff : ‖∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * (Complex.I * ζ₂ j - a_h j x)‖ ≤
        K_A := by
      have hid : ∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * (Complex.I * ζ₂ j - a_h j x) =
          -((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ) +
            Complex.I * ∑ j : Fin 3, a_h j x * (⟪ξ, b j⟫ : ℂ) +
            ∑ j : Fin 3, a_h j x ^ 2 := by
        have hexp : ∀ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * (Complex.I * ζ₂ j - a_h j x) =
            -(ζ₁ j * ζ₂ j) - Complex.I * a_h j x * (ζ₁ j + ζ₂ j) + a_h j x ^ 2 := fun j => by
          have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination (ζ₁ j * ζ₂ j) * hi2
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        dsimp only [ζ₁, ζ₂]
        rw [sum_evalRND_cgoSignedVec3D_pair b ξ s]
        congr 1
        rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [evalRND_cgoSignedVec3D_add]; ring
      rw [hid]
      have ht1 : ‖-((‖ξ‖ ^ 2 / 2 : ℝ) : ℂ)‖ = ‖ξ‖ ^ 2 / 2 := by
        rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have ht2 : ‖Complex.I * ∑ j : Fin 3, a_h j x * (⟪ξ, b j⟫ : ℂ)‖ ≤ 3 * C_a * ‖ξ‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 3, ‖a_h j x * (⟪ξ, b j⟫ : ℂ)‖
            ≤ ∑ _j : Fin 3, (C_a * ‖ξ‖) := Finset.sum_le_sum fun j _ => by
              rw [norm_mul]
              have hcs : ‖(⟪ξ, b j⟫ : ℂ)‖ ≤ ‖ξ‖ := by
                rw [Complex.norm_real, Real.norm_eq_abs]
                calc |⟪ξ, b j⟫| ≤ ‖ξ‖ * ‖b j‖ := abs_real_inner_le_norm _ _
                  _ = ‖ξ‖ := by rw [b.orthonormal.1 j, mul_one]
              exact mul_le_mul (hah_bd j x) hcs (norm_nonneg _) hCa_nn
          _ = 3 * C_a * ‖ξ‖ := by simp; ring
      have ht3 : ‖∑ j : Fin 3, a_h j x ^ 2‖ ≤ 3 * C_a ^ 2 := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 3, ‖a_h j x ^ 2‖
            ≤ ∑ _j : Fin 3, C_a ^ 2 := Finset.sum_le_sum fun j _ => by
              rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hah_bd j x) 2
          _ = 3 * C_a ^ 2 := by simp
      have hξ_le1 : ‖ξ‖ ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ‖ - 1 / 2)]
      refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add ht1.le ht2)) ht3)).trans ?_
      dsimp only [K_A]; nlinarith [sq_nonneg ‖ξ‖, sq_nonneg C_a]
    have h1ψ : ∀ z : ℂ, ‖1 + z‖ ≤ 1 + ‖z‖ := fun z => (norm_add_le 1 z).trans_eq (by rw [norm_one])
    have hA_term : ‖(∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * (Complex.I * ζ₂ j - a_h j x)) *
          ((1 + ψ₁ x) * (1 + ψ₂ x))‖ ≤
        K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) := by
      rw [norm_mul, norm_mul]
      have hprod : ‖1 + ψ₁ x‖ * ‖1 + ψ₂ x‖ ≤ 1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by
        calc ‖1 + ψ₁ x‖ * ‖1 + ψ₂ x‖ ≤ (1 + ‖ψ₁ x‖) * (1 + ‖ψ₂ x‖) :=
              mul_le_mul (h1ψ _) (h1ψ _) (norm_nonneg _) (by positivity)
          _ = 1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by ring
      exact mul_le_mul hA_coeff hprod (by positivity) hKA_nn
    have hsum_d2 : ∑ j : Fin 3, ‖dirDeriv b j ψ₂ x‖ ≤ Real.sqrt 3 * G2 x := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : Fin 3 => (1 : ℝ)) (fun j : Fin 3 => ‖dirDeriv b j ψ₂ x‖)
      simpa [G2] using hcs
    have hsum_d1 : ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ ≤ Real.sqrt 3 * G1 x := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : Fin 3 => (1 : ℝ)) (fun j : Fin 3 => ‖dirDeriv b j ψ₁ x‖)
      simpa [G1] using hcs
    have hB_term : ‖(1 + ψ₁ x) * ∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * dirDeriv b j ψ₂ x‖ ≤
        K_B * (G2 x + ‖ψ₁ x‖ * G2 x) := by
      rw [norm_mul]
      have hs_bd : ‖∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * dirDeriv b j ψ₂ x‖ ≤ K_B * G2 x :=
        by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 3, ‖(Complex.I * ζ₁ j - a_h j x) * dirDeriv b j ψ₂ x‖
            ≤ ∑ j : Fin 3, ((2 * Real.sqrt 2 + C_a) * s) * ‖dirDeriv b j ψ₂ x‖ :=
              Finset.sum_le_sum fun j _ => by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hζ_bd j 1 (by norm_num) x) (norm_nonneg _)
          _ = ((2 * Real.sqrt 2 + C_a) * s) * ∑ j : Fin 3, ‖dirDeriv b j ψ₂ x‖ :=
              (Finset.mul_sum ..).symm
          _ ≤ ((2 * Real.sqrt 2 + C_a) * s) * (Real.sqrt 3 * G2 x) :=
              mul_le_mul_of_nonneg_left hsum_d2 (by positivity)
          _ = K_B * G2 x := by dsimp only [K_B]; ring
      exact (mul_le_mul (h1ψ _) hs_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hC_term : ‖(1 + ψ₂ x) * ∑ j : Fin 3, (Complex.I * ζ₂ j - a_h j x) * dirDeriv b j ψ₁ x‖ ≤
        K_B * (G1 x + ‖ψ₂ x‖ * G1 x) := by
      rw [norm_mul]
      have hs_bd : ‖∑ j : Fin 3, (Complex.I * ζ₂ j - a_h j x) * dirDeriv b j ψ₁ x‖ ≤ K_B * G1 x :=
        by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ j : Fin 3, ‖(Complex.I * ζ₂ j - a_h j x) * dirDeriv b j ψ₁ x‖
            ≤ ∑ j : Fin 3, ((2 * Real.sqrt 2 + C_a) * s) * ‖dirDeriv b j ψ₁ x‖ :=
              Finset.sum_le_sum fun j _ => by
                rw [norm_mul]
                exact mul_le_mul_of_nonneg_right (hζ_bd j (-1) (by norm_num) x) (norm_nonneg _)
          _ = ((2 * Real.sqrt 2 + C_a) * s) * ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ :=
              (Finset.mul_sum ..).symm
          _ ≤ ((2 * Real.sqrt 2 + C_a) * s) * (Real.sqrt 3 * G1 x) :=
              mul_le_mul_of_nonneg_left hsum_d1 (by positivity)
          _ = K_B * G1 x := by dsimp only [K_B]; ring
      exact (mul_le_mul (h1ψ _) hs_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hD_term : ‖∑ j : Fin 3, dirDeriv b j ψ₁ x * dirDeriv b j ψ₂ x‖ ≤ G1 x * G2 x := by
      refine (norm_sum_le _ _).trans ?_
      have h1 : ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x * dirDeriv b j ψ₂ x‖ =
          ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ * ‖dirDeriv b j ψ₂ x‖ :=
        Finset.sum_congr rfl fun j _ => norm_mul _ _
      rw [h1]
      exact Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun j : Fin 3 => ‖dirDeriv b j ψ₁ x‖) (fun j : Fin 3 => ‖dirDeriv b j ψ₂ x‖)
    have htot : ‖(∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * (Complex.I * ζ₂ j - a_h j x)) *
            ((1 + ψ₁ x) * (1 + ψ₂ x)) +
          (1 + ψ₁ x) * ∑ j : Fin 3, (Complex.I * ζ₁ j - a_h j x) * dirDeriv b j ψ₂ x +
          (1 + ψ₂ x) * ∑ j : Fin 3, (Complex.I * ζ₂ j - a_h j x) * dirDeriv b j ψ₁ x +
          ∑ j : Fin 3, dirDeriv b j ψ₁ x * dirDeriv b j ψ₂ x‖ ≤
        K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) +
          K_B * (G2 x + ‖ψ₁ x‖ * G2 x) +
          K_B * (G1 x + ‖ψ₂ x‖ * G1 x) + G1 x * G2 x :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hA_term hB_term)) hC_term)) hD_term)
    exact mul_le_mul (hη_pt x) htot (norm_nonneg _) (by positivity)
  exact hpt x

/-- **Rough Bilinear Perturbation Bound (`O((1 + ‖ξ‖²) s^{1 - 2α})`):**
for `γ ∈ C^{1,α}` (`1/2 < α ≤ 1`), `γ_h := mollify3D s⁻¹ γ`, and a pair of signed finite-Fourier
CGO waves `v₁` (`σ = 1`), `v₂` (`σ = -1`) satisfying the `O(s^{-α})` / `O(s^{1-α})` coefficient
bounds, the rough bilinear mismatch `∫_{Q_L} (γ - γ_h) ∑_k ∂_k (γ_h^{-1/2} v₁) ∂_k (γ_h^{-1/2} v₂)`
decays as `roughBilinPerturbConst3D * (1 + ‖ξ‖²) * s ^ (1 - 2 * α)`. -/
theorem rough_bilin_perturb_bound_3D {L c_min C_max M₁ L₁ α : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) (hα : 0 < α) (hα1 : α ≤ 1)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgrad_bd : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁)
    (hgrad_hol : ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (ξ : R3) {s : ℝ} (hs1 : 1 ≤ s) (hξs : ‖ξ‖ ≤ 2 * s)
    (F₁ F₂ : Finset (Fin 3 → ℤ)) (c₁ c₂ : (Fin 3 → ℤ) → ℂ)
    (hc1_sum : ∑ n ∈ F₁, ‖c₁ n‖ ^ 2 ≤ (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α)) ^ 2)
    (hg1_sum : ∑ n ∈ F₁, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c₁ n‖ ^ 2 ≤
      (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α)) ^ 2)
    (hc2_sum : ∑ n ∈ F₂, ‖c₂ n‖ ^ 2 ≤ (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α)) ^ 2)
    (hg2_sum : ∑ n ∈ F₂, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c₂ n‖ ^ 2 ≤
      (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α)) ^ 2) :
    let γ_h := mollify3D s⁻¹ γ
    let u₁ := fun x => (realCondSqrt γ_h x)⁻¹ * cgoFinWave3D ξ s (2 * L) 1 F₁ c₁ x
    let u₂ := fun x => (realCondSqrt γ_h x)⁻¹ * cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂ x
    ‖∫ x in boxSetND b3 L, ((γ x - γ_h x : ℝ) : ℂ) *
        ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k u₂ x‖ ≤
      roughBilinPerturbConst3D L c_min M₁ L₁ α * (1 + ‖ξ‖ ^ 2) * s ^ (1 - 2 * α) := by
  intro γ_h u₁ u₂
  have hs : 0 < s := by linarith
  have hh : 0 < s⁻¹ := inv_pos.mpr hs
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  have hγ_abs : ∀ z : R3, |γ z| ≤ C_max := fun z =>
    abs_le.mpr ⟨by linarith [(hbnd z).1], (hbnd z).2⟩
  have hγh_c2 : ContDiff ℝ 2 γ_h :=
    (contDiff_mollify3D_two hh hC_pos.le hγ.continuous.aestronglyMeasurable hγ_abs).1
  have hγh_pos : ∀ z : R3, 0 < γ_h z := fun z =>
    lt_of_lt_of_le hc_min (mollify3D_bounds hh hγ.continuous.aestronglyMeasurable hbnd z).1
  set b := cgoFrameND hd3 ξ
  set C_η : ℝ := (2 ^ α / (2 * c_min)) * L₁ * (Real.sqrt 3) ^ (1 + α)
  set C_a : ℝ := Real.sqrt 3 * M₁ / (2 * c_min)
  set R0 : ℝ := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  have hCη_nn : 0 ≤ C_η := by positivity
  have hCa_nn : 0 ≤ C_a := by positivity
  have hR0_nn : 0 ≤ R0 := mul_nonneg zero_le_two (roughCgoSrcConst3D_nonneg hc_min hM₁ hL₁)
  let ψ₁ : R3 → ℂ := cgoFinRem3D ξ (2 * L) F₁ c₁
  let ψ₂ : R3 → ℂ := cgoFinRem3D ξ (2 * L) F₂ c₂
  have hψ₁_c2 : ContDiff ℝ 2 ψ₁ := (contDiff_cgoFinRem3D ξ (2 * L) F₁ c₁).of_le (by simp)
  have hψ₂_c2 : ContDiff ℝ 2 ψ₂ := (contDiff_cgoFinRem3D ξ (2 * L) F₂ c₂).of_le (by simp)
  have hsinv_c2 : ContDiff ℝ 2 (fun z => (realCondSqrt γ_h z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hγh_pos z)).comp z
      (contDiff_realCondSqrt hγh_c2 hγh_pos).contDiffAt
  have hu₁_c2 : ContDiff ℝ 2 u₁ :=
    hsinv_c2.mul ((contDiff_cgoFinWave3D ξ s (2 * L) 1 F₁ c₁).of_le (by simp))
  have hu₂_c2 : ContDiff ℝ 2 u₂ :=
    hsinv_c2.mul ((contDiff_cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂).of_le (by simp))
  let G1 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ ^ 2)
  let G2 : R3 → ℝ := fun x => Real.sqrt (∑ j : Fin 3, ‖dirDeriv b j ψ₂ x‖ ^ 2)
  have hG1_c : Continuous G1 :=
    (continuous_finsetSum _ fun j _ => (continuous_dirDeriv b j hψ₁_c2).norm.pow 2).sqrt
  have hG2_c : Continuous G2 :=
    (continuous_finsetSum _ fun j _ => (continuous_dirDeriv b j hψ₂_c2).norm.pow 2).sqrt
  set K_A : ℝ := (1 / 2 + 3 * C_a + 3 * C_a ^ 2) * (1 + ‖ξ‖ ^ 2)
  set K_B : ℝ := Real.sqrt 3 * (2 * Real.sqrt 2 + C_a) * s
  have hKA_nn : 0 ≤ K_A := by positivity
  have hKB_nn : 0 ≤ K_B := by positivity
  have hpt : ∀ x ∈ boxSetND b3 L,
      ‖((γ x - γ_h x : ℝ) : ℂ) * ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k u₂ x‖ ≤
        C_η * s ^ (-(1 + α)) *
          (K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) +
            K_B * (G2 x + ‖ψ₁ x‖ * G2 x) +
            K_B * (G1 x + ‖ψ₂ x‖ * G1 x) + G1 x * G2 x) := fun x _ =>
    rough_bilin_perturb_pt_bound_3D hc_min hM₁ hL₁ hα hγ hbnd hgrad_bd hgrad_hol ξ hs1 hξs
      F₁ F₂ c₁ c₂ x
  -- Integrate the 4 terms over boxSetND b3 L using L² Cauchy-Schwarz
  have hcs_box : ∀ {f g : R3 → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∫ x in boxSetND b3 L, f x * g x ≤
        Real.sqrt (∫ x in boxSetND b3 L, f x ^ 2) * Real.sqrt (∫ x in boxSetND b3 L, g x ^ 2) := by
    intro f g hf hg hf0 hg0
    have h1 := sq_integral_mul_le_boxSetND b3 L hf hg
    have hnn : 0 ≤ ∫ x in boxSetND b3 L, f x * g x :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => mul_nonneg (hf0 x) (hg0 x)
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq hnn, Real.sqrt_mul
      (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => sq_nonneg _)] at hsq
    exact hsq
  have hvol_le : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus ξ hL (continuous_const : Continuous fun _ : R3 =>
      (1 : ℝ) ^ 2) (fun _ => by positivity)
    simpa [Measure.real] using h1
  have hs_negα_le1 : s ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have hψ1_L2 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₁ x‖ ^ 2) ≤ Real.sqrt ((2 * L) ^ 3) * R0 := by
    have h1 := cgo_fin_rem_L2_le_of_sum_3D ξ hL F₁ c₁ hc1_sum
    have h2 : (R0 * s ^ (-α)) ^ 2 ≤ R0 ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hR0_nn hs_negα_le1) 2
    calc Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₁ x‖ ^ 2)
        ≤ Real.sqrt ((2 * L) ^ 3 * R0 ^ 2) :=
          Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ = Real.sqrt ((2 * L) ^ 3) * R0 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR0_nn]
  have hψ2_L2 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₂ x‖ ^ 2) ≤ Real.sqrt ((2 * L) ^ 3) * R0 := by
    have h1 := cgo_fin_rem_L2_le_of_sum_3D ξ hL F₂ c₂ hc2_sum
    have h2 : (R0 * s ^ (-α)) ^ 2 ≤ R0 ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hR0_nn hs_negα_le1) 2
    calc Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₂ x‖ ^ 2)
        ≤ Real.sqrt ((2 * L) ^ 3 * R0 ^ 2) :=
          Real.sqrt_le_sqrt (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
      _ = Real.sqrt ((2 * L) ^ 3) * R0 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hR0_nn]
  have hG1_L2 : Real.sqrt (∫ x in boxSetND b3 L, G1 x ^ 2) ≤
      Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α)) := by
    have hsq : ∀ x : R3, G1 x ^ 2 = ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ ^ 2 := fun x =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq]
    have h1 := cgo_fin_rem_grad_L2_le_of_sum_3D ξ hL F₁ c₁ hg1_sum
    calc Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b j ψ₁ x‖ ^ 2)
        ≤ Real.sqrt ((2 * L) ^ 3 * (R0 * s ^ (1 - α)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hG2_L2 : Real.sqrt (∫ x in boxSetND b3 L, G2 x ^ 2) ≤
      Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α)) := by
    have hsq : ∀ x : R3, G2 x ^ 2 = ∑ j : Fin 3, ‖dirDeriv b j ψ₂ x‖ ^ 2 := fun x =>
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    simp_rw [hsq]
    have h1 := cgo_fin_rem_grad_L2_le_of_sum_3D ξ hL F₂ c₂ hg2_sum
    calc Real.sqrt (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b j ψ₂ x‖ ^ 2)
        ≤ Real.sqrt ((2 * L) ^ 3 * (R0 * s ^ (1 - α)) ^ 2) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hsqrt1 : Real.sqrt (∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2) ≤ Real.sqrt ((2 * L) ^ 3) :=
    Real.sqrt_le_sqrt hvol_le
  have hmul_sq : Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3) = (2 * L) ^ 3 :=
    Real.mul_self_sqrt (by positivity)
  have hI_1 : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by simpa using hvol_le
  have hI_ψ1 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ ≤ (2 * L) ^ 3 * R0 := by
    have h := hcs_box continuous_const hψ₁_c2.continuous.norm (fun _ => zero_le_one)
      (fun _ => norm_nonneg _)
    simp only [one_mul] at h
    calc _ ≤ Real.sqrt ((2 * L) ^ 3) * (Real.sqrt ((2 * L) ^ 3) * R0) :=
          h.trans (mul_le_mul hsqrt1 hψ1_L2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (2 * L) ^ 3 * R0 := by rw [← mul_assoc, hmul_sq]
  have hI_ψ2 : ∫ x in boxSetND b3 L, ‖ψ₂ x‖ ≤ (2 * L) ^ 3 * R0 := by
    have h := hcs_box continuous_const hψ₂_c2.continuous.norm (fun _ => zero_le_one)
      (fun _ => norm_nonneg _)
    simp only [one_mul] at h
    calc _ ≤ Real.sqrt ((2 * L) ^ 3) * (Real.sqrt ((2 * L) ^ 3) * R0) :=
          h.trans (mul_le_mul hsqrt1 hψ2_L2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (2 * L) ^ 3 * R0 := by rw [← mul_assoc, hmul_sq]
  have hI_ψ12 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖ ≤ (2 * L) ^ 3 * R0 ^ 2 := by
    have h := hcs_box hψ₁_c2.continuous.norm hψ₂_c2.continuous.norm (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)
    calc _ ≤ (Real.sqrt ((2 * L) ^ 3) * R0) * (Real.sqrt ((2 * L) ^ 3) * R0) :=
          h.trans (mul_le_mul hψ1_L2 hψ2_L2 (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * L) ^ 3 * R0 ^ 2 := by
          rw [show (Real.sqrt ((2 * L) ^ 3) * R0) * (Real.sqrt ((2 * L) ^ 3) * R0) =
            (Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3)) * R0 ^ 2 by ring, hmul_sq]
  have hI_G2 : ∫ x in boxSetND b3 L, G2 x ≤ (2 * L) ^ 3 * (R0 * s ^ (1 - α)) := by
    have h := hcs_box continuous_const hG2_c (fun _ => zero_le_one) (fun _ => Real.sqrt_nonneg _)
    simp only [one_mul] at h
    calc _ ≤ Real.sqrt ((2 * L) ^ 3) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) :=
          h.trans (mul_le_mul hsqrt1 hG2_L2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (2 * L) ^ 3 * (R0 * s ^ (1 - α)) := by rw [← mul_assoc, hmul_sq]
  have hI_ψ1G2 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * G2 x ≤ (2 * L) ^ 3 * (R0 ^ 2 * s ^ (1 - α)) := by
    have h := hcs_box hψ₁_c2.continuous.norm hG2_c (fun _ => norm_nonneg _)
      (fun _ => Real.sqrt_nonneg _)
    calc _ ≤ (Real.sqrt ((2 * L) ^ 3) * R0) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) :=
          h.trans (mul_le_mul hψ1_L2 hG2_L2 (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * L) ^ 3 * (R0 ^ 2 * s ^ (1 - α)) := by
          rw [show (Real.sqrt ((2 * L) ^ 3) * R0) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) =
            (Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3)) * (R0 ^ 2 * s ^ (1 - α)) by ring,
            hmul_sq]
  have hI_G1 : ∫ x in boxSetND b3 L, G1 x ≤ (2 * L) ^ 3 * (R0 * s ^ (1 - α)) := by
    have h := hcs_box continuous_const hG1_c (fun _ => zero_le_one) (fun _ => Real.sqrt_nonneg _)
    simp only [one_mul] at h
    calc _ ≤ Real.sqrt ((2 * L) ^ 3) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) :=
          h.trans (mul_le_mul hsqrt1 hG1_L2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (2 * L) ^ 3 * (R0 * s ^ (1 - α)) := by rw [← mul_assoc, hmul_sq]
  have hI_ψ2G1 : ∫ x in boxSetND b3 L, ‖ψ₂ x‖ * G1 x ≤ (2 * L) ^ 3 * (R0 ^ 2 * s ^ (1 - α)) := by
    have h := hcs_box hψ₂_c2.continuous.norm hG1_c (fun _ => norm_nonneg _)
      (fun _ => Real.sqrt_nonneg _)
    calc _ ≤ (Real.sqrt ((2 * L) ^ 3) * R0) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) :=
          h.trans (mul_le_mul hψ2_L2 hG1_L2 (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * L) ^ 3 * (R0 ^ 2 * s ^ (1 - α)) := by
          rw [show (Real.sqrt ((2 * L) ^ 3) * R0) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) =
            (Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3)) * (R0 ^ 2 * s ^ (1 - α)) by ring,
            hmul_sq]
  have hI_G12 : ∫ x in boxSetND b3 L, G1 x * G2 x ≤ (2 * L) ^ 3 * (R0 ^ 2 * s ^ (2 - 2 * α)) := by
    have h := hcs_box hG1_c hG2_c (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
    have hspow : s ^ (1 - α) * s ^ (1 - α) = s ^ (2 - 2 * α) := by
      rw [← Real.rpow_add hs]; congr 1; ring
    calc _ ≤ (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) *
            (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) :=
          h.trans (mul_le_mul hG1_L2 hG2_L2 (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * L) ^ 3 * (R0 ^ 2 * s ^ (2 - 2 * α)) := by
          rw [show (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) *
              (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (1 - α))) =
            (Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3)) *
              (R0 ^ 2 * (s ^ (1 - α) * s ^ (1 - α))) by ring, hmul_sq, hspow]
  -- Assemble integral bound and simplify powers of s
  have hi_rc : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) volume := fun hf =>
    (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re
  have hcont_lhs : Continuous (fun x =>
      ((γ x - γ_h x : ℝ) : ℂ) * ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k u₂ x) :=
    (Complex.continuous_ofReal.comp (hγ.continuous.sub hγh_c2.continuous)).mul
      (continuous_finsetSum _ fun k _ =>
        (continuous_dirDeriv b3 k hu₁_c2).mul (continuous_dirDeriv b3 k hu₂_c2))
  have hi1 : IntegrableOn (fun x => 1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖)
      (boxSetND b3 L) volume :=
    hi_rc (((continuous_const.add hψ₁_c2.continuous.norm).add hψ₂_c2.continuous.norm).add
      (hψ₁_c2.continuous.norm.mul hψ₂_c2.continuous.norm))
  have hi2 : IntegrableOn (fun x => G2 x + ‖ψ₁ x‖ * G2 x) (boxSetND b3 L) volume :=
    hi_rc (hG2_c.add (hψ₁_c2.continuous.norm.mul hG2_c))
  have hi3 : IntegrableOn (fun x => G1 x + ‖ψ₂ x‖ * G1 x) (boxSetND b3 L) volume :=
    hi_rc (hG1_c.add (hψ₂_c2.continuous.norm.mul hG1_c))
  have hi4 : IntegrableOn (fun x => G1 x * G2 x) (boxSetND b3 L) volume := hi_rc (hG1_c.mul hG2_c)
  have hI_int : ‖∫ x in boxSetND b3 L, ((γ x - γ_h x : ℝ) : ℂ) *
        ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k u₂ x‖ ≤
      C_η * s ^ (-(1 + α)) *
        (K_A * ((2 * L) ^ 3 * (1 + R0) ^ 2) +
          2 * K_B * ((2 * L) ^ 3 * (1 + R0) * R0 * s ^ (1 - α)) +
          (2 * L) ^ 3 * R0 ^ 2 * s ^ (2 - 2 * α)) := by
    have hk1 : IntegrableOn (fun x => K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖))
        (boxSetND b3 L) volume := hi1.const_mul K_A
    have hk2 : IntegrableOn (fun x => K_B * (G2 x + ‖ψ₁ x‖ * G2 x))
        (boxSetND b3 L) volume := hi2.const_mul K_B
    have hk3 : IntegrableOn (fun x => K_B * (G1 x + ‖ψ₂ x‖ * G1 x))
        (boxSetND b3 L) volume := hi3.const_mul K_B
    have hk12 : IntegrableOn (fun x => K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) +
        K_B * (G2 x + ‖ψ₁ x‖ * G2 x)) (boxSetND b3 L) volume := hk1.add hk2
    have hk123 : IntegrableOn (fun x => K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) +
        K_B * (G2 x + ‖ψ₁ x‖ * G2 x) + K_B * (G1 x + ‖ψ₂ x‖ * G1 x))
        (boxSetND b3 L) volume := hk12.add hk3
    have hk1234 : IntegrableOn (fun x => K_A * (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) +
        K_B * (G2 x + ‖ψ₁ x‖ * G2 x) + K_B * (G1 x + ‖ψ₂ x‖ * G1 x) + G1 x * G2 x)
        (boxSetND b3 L) volume := hk123.add hi4
    have hmono := setIntegral_mono_on (integrableOn_boxSetND_of_continuous b3 L hcont_lhs).norm
      (hk1234.const_mul (C_η * s ^ (-(1 + α))))
      (measurableSet_boxSetND b3 L) hpt
    refine (norm_integral_le_integral_norm _).trans (hmono.trans ?_)
    rw [integral_const_mul, integral_add hk123 hi4, integral_add hk12 hk3, integral_add hk1 hk2,
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hA_int : ∫ x in boxSetND b3 L, (1 + ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) ≤
        (2 * L) ^ 3 * (1 + R0) ^ 2 := by
      have ha1 := hi_rc (continuous_const : Continuous fun _ : R3 => (1 : ℝ))
      have ha2 := hi_rc hψ₁_c2.continuous.norm
      have ha3 := hi_rc hψ₂_c2.continuous.norm
      have ha4 : IntegrableOn (fun x => ‖ψ₁ x‖ * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
        hi_rc (hψ₁_c2.continuous.norm.mul hψ₂_c2.continuous.norm)
      have ha12 : IntegrableOn (fun x => 1 + ‖ψ₁ x‖) (boxSetND b3 L) volume := ha1.add ha2
      have ha123 : IntegrableOn (fun x => 1 + ‖ψ₁ x‖ + ‖ψ₂ x‖) (boxSetND b3 L) volume :=
        ha12.add ha3
      rw [integral_add ha123 ha4, integral_add ha12 ha3, integral_add ha1 ha2]
      nlinarith only [hI_1, hI_ψ1, hI_ψ2, hI_ψ12]
    have hB_int : ∫ x in boxSetND b3 L, (G2 x + ‖ψ₁ x‖ * G2 x) ≤
        (2 * L) ^ 3 * (1 + R0) * R0 * s ^ (1 - α) := by
      have hb1 : IntegrableOn (fun x => G2 x) (boxSetND b3 L) volume := hi_rc hG2_c
      have hb2 : IntegrableOn (fun x => ‖ψ₁ x‖ * G2 x) (boxSetND b3 L) volume :=
        hi_rc (hψ₁_c2.continuous.norm.mul hG2_c)
      rw [integral_add hb1 hb2]
      nlinarith only [hI_G2, hI_ψ1G2]
    have hC_int : ∫ x in boxSetND b3 L, (G1 x + ‖ψ₂ x‖ * G1 x) ≤
        (2 * L) ^ 3 * (1 + R0) * R0 * s ^ (1 - α) := by
      have hc1 : IntegrableOn (fun x => G1 x) (boxSetND b3 L) volume := hi_rc hG1_c
      have hc2 : IntegrableOn (fun x => ‖ψ₂ x‖ * G1 x) (boxSetND b3 L) volume :=
        hi_rc (hψ₂_c2.continuous.norm.mul hG1_c)
      rw [integral_add hc1 hc2]
      nlinarith only [hI_G1, hI_ψ2G1]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hA_int hKA_nn
    have h2 := mul_le_mul_of_nonneg_left hB_int hKB_nn
    have h3 := mul_le_mul_of_nonneg_left hC_int hKB_nn
    linarith only [h1, h2, h3, hI_G12]
  refine hI_int.trans ?_
  have hpA : s ^ (-(1 + α)) ≤ s ^ (1 - 2 * α) :=
    Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have hpB : s ^ (-(1 + α)) * (s * s ^ (1 - α)) = s ^ (1 - 2 * α) := by
    calc s ^ (-(1 + α)) * (s * s ^ (1 - α))
        = s ^ (-(1 + α)) * (s ^ (1 : ℝ) * s ^ (1 - α)) := by rw [Real.rpow_one]
      _ = s ^ (-(1 + α) + (1 + (1 - α))) := by rw [← Real.rpow_add hs, ← Real.rpow_add hs]
      _ = s ^ (1 - 2 * α) := by congr 1; ring
  have hpD : s ^ (-(1 + α)) * s ^ (2 - 2 * α) ≤ s ^ (1 - 2 * α) := by
    rw [← Real.rpow_add hs]
    exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
  have h1ξ : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have hE1 : C_η * s ^ (-(1 + α)) * (K_A * ((2 * L) ^ 3 * (1 + R0) ^ 2)) ≤
      C_η * (2 * L) ^ 3 * ((1 / 2 + 3 * C_a + 3 * C_a ^ 2) * (1 + R0) ^ 2) *
        (1 + ‖ξ‖ ^ 2) * s ^ (1 - 2 * α) := by
    have h := mul_le_mul_of_nonneg_left hpA
      (by positivity : 0 ≤ C_η * K_A * ((2 * L) ^ 3 * (1 + R0) ^ 2))
    exact h.trans_eq (by dsimp only [K_A]; ring) |>.trans' (le_of_eq (by ring))
  have hE2 : C_η * s ^ (-(1 + α)) * (2 * K_B * ((2 * L) ^ 3 * (1 + R0) * R0 * s ^ (1 - α))) ≤
      C_η * (2 * L) ^ 3 * (2 * Real.sqrt 3 * (2 * Real.sqrt 2 + C_a) * (1 + R0) * R0) *
        (1 + ‖ξ‖ ^ 2) * s ^ (1 - 2 * α) := by
    have heq : C_η * s ^ (-(1 + α)) * (2 * K_B * ((2 * L) ^ 3 * (1 + R0) * R0 * s ^ (1 - α))) =
        C_η * (2 * L) ^ 3 * (2 * Real.sqrt 3 * (2 * Real.sqrt 2 + C_a) * (1 + R0) * R0) *
          (s ^ (-(1 + α)) * (s * s ^ (1 - α))) := by dsimp only [K_B]; ring
    rw [heq, hpB]
    have hcoeff : 0 ≤ C_η * (2 * L) ^ 3 *
        (2 * Real.sqrt 3 * (2 * Real.sqrt 2 + C_a) * (1 + R0) * R0) := by positivity
    have h1 := mul_le_mul_of_nonneg_left h1ξ hcoeff
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.le _)
  have hE3 : C_η * s ^ (-(1 + α)) * ((2 * L) ^ 3 * R0 ^ 2 * s ^ (2 - 2 * α)) ≤
      C_η * (2 * L) ^ 3 * R0 ^ 2 * (1 + ‖ξ‖ ^ 2) * s ^ (1 - 2 * α) := by
    have heq : C_η * s ^ (-(1 + α)) * ((2 * L) ^ 3 * R0 ^ 2 * s ^ (2 - 2 * α)) =
        C_η * (2 * L) ^ 3 * R0 ^ 2 * (s ^ (-(1 + α)) * s ^ (2 - 2 * α)) := by ring
    rw [heq]
    have hcoeff : 0 ≤ C_η * (2 * L) ^ 3 * R0 ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hpD hcoeff
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ξ hcoeff)
      (Real.rpow_nonneg hs.le (1 - 2 * α))
    rw [mul_one] at h2
    exact h1.trans h2
  unfold roughBilinPerturbConst3D
  dsimp only [C_η, C_a, R0] at hE1 hE2 hE3 ⊢
  linarith

/-- Explicit `H¹(Q_L)` trace factor constant for rough `C^{1,α}` CGO waves
(`h1NormSqC ≤ C s² e^{√3 L β}`). -/
noncomputable def roughCgoH1FactorConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let R0 := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  (c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + R0 ^ 2)) +
    (2 / c_min) * (2 * (2 * L) ^ 3 * (16 * (1 + R0 ^ 2) + R0 ^ 2))

lemma roughCgoH1FactorConst3D_nonneg {L c_min M₁ L₁ α : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) : 0 ≤ roughCgoH1FactorConst3D L c_min M₁ L₁ α := by
  unfold roughCgoH1FactorConst3D
  have hR0 : 0 ≤ 2 * roughCgoSrcConst3D L c_min M₁ L₁ α :=
    mul_nonneg zero_le_two (roughCgoSrcConst3D_nonneg hc hM₁ hL₁)
  positivity

/-- Explicit remainder constant in the rough `C^{1,α}` weak `H¹` DtN-to-Fourier inequality. -/
noncomputable def roughDtNRemConst3D (L c_min M₁ L₁ α : ℝ) : ℝ :=
  let C_q := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  let R0 := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) +
    8 * Real.pi ^ 2 * roughBilinPerturbConst3D L c_min M₁ L₁ α +
    4 * distMollDiffConst3D L c_min M₁ L₁ α

lemma roughDtNRemConst3D_nonneg {L c_min M₁ L₁ α : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) : 0 ≤ roughDtNRemConst3D L c_min M₁ L₁ α := by
  unfold roughDtNRemConst3D
  have hR0 : 0 ≤ 2 * roughCgoSrcConst3D L c_min M₁ L₁ α :=
    mul_nonneg zero_le_two (roughCgoSrcConst3D_nonneg hc hM₁ hL₁)
  have hCq : 0 ≤ (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2) :=
    by positivity
  have hbp := roughBilinPerturbConst3D_nonneg hL hc hM₁ hL₁ (α := α)
  have hdm := distMollDiffConst3D_nonneg hL hc hM₁ hL₁ (α := α)
  positivity

private lemma rough_cgo_u_h1NormSqC_le {L c_min C_max M₁ L₁ α s : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁) (hα : 0 < α)
    (hs1 : 1 ≤ s) (ξ : R3) (hξs : ‖ξ‖ ≤ 2 * s)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hp : ∀ x, 0 < g x)
    (hb : ∀ x, c_min ≤ g x ∧ g x ≤ C_max)
    (hgr : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ g x (b3 j)| ≤ M₁)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hc_s : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α)) ^ 2)
    (hg_s : ∑ n ∈ F, ‖shiftedFreqVec3D ξ (2 * L) n‖ ^ 2 * ‖c n‖ ^ 2 ≤
      (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (1 - α)) ^ 2)
    (hu : ContDiff ℝ 2 (fun x => (realCondSqrt g x)⁻¹ * cgoFinWave3D ξ s (2 * L) σ F c x)) :
    h1NormSqC L (embH1C L hL (fun x => (realCondSqrt g x)⁻¹ * cgoFinWave3D ξ s (2 * L) σ F c x)
      (hu.of_le (by norm_num))) ≤
      roughCgoH1FactorConst3D L c_min M₁ L₁ α * s ^ 2 *
        Real.exp (Real.sqrt 3 * L * cgoBetaND ξ s) := by
  have hs : 0 < s := by linarith
  set β : ℝ := cgoBetaND ξ s
  have hβ_le : β ≤ 2 * s := by
    dsimp only [β]; unfold cgoBetaND
    rw [Real.sqrt_le_left (by positivity)]
    have h1 : ‖ξ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξs 2
    nlinarith
  set R0 : ℝ := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  have hR0_nn : 0 ≤ R0 := mul_nonneg zero_le_two (roughCgoSrcConst3D_nonneg hc_min hM₁ hL₁)
  have hraw := rough_cgo_trace_h1NormSqC_le hL hc_min hs (sq_nonneg _) (sq_nonneg _) ξ hg hp hb
    hgr hσ hc_s hg_s
  refine hraw.trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have hρ_le : (R0 * s ^ (-α)) ^ 2 ≤ R0 ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right hR0_nn (Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith))) 2
  have hG_le : (R0 * s ^ (1 - α)) ^ 2 ≤ R0 ^ 2 * s ^ 2 := by
    have h1 : s ^ (1 - α) ≤ s := by
      calc s ^ (1 - α) ≤ s ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
        _ = s := Real.rpow_one s
    calc (R0 * s ^ (1 - α)) ^ 2 ≤ (R0 * s) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h1 hR0_nn) 2
      _ = R0 ^ 2 * s ^ 2 := mul_pow R0 s 2
  have hβ2 : 4 * β ^ 2 * (1 + (R0 * s ^ (-α)) ^ 2) ≤ 16 * (1 + R0 ^ 2) * s ^ 2 := by
    have hb2 : β ^ 2 ≤ 4 * s ^ 2 := by
      calc β ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (cgoBetaND_pos ξ hs).le hβ_le 2
        _ = 4 * s ^ 2 := by ring
    have h1 : 4 * β ^ 2 ≤ 16 * s ^ 2 := by linarith
    have h2 : 1 + (R0 * s ^ (-α)) ^ 2 ≤ 1 + R0 ^ 2 := by linarith
    exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq (by ring)
  have h1s2 : (1 : ℝ) ≤ s ^ 2 := by nlinarith
  have hT1 : 2 * (2 * L) ^ 3 * (1 + (R0 * s ^ (-α)) ^ 2) ≤
      2 * (2 * L) ^ 3 * (1 + R0 ^ 2) * s ^ 2 := by
    have h1 : 2 * (2 * L) ^ 3 * (1 + (R0 * s ^ (-α)) ^ 2) ≤ 2 * (2 * L) ^ 3 * (1 + R0 ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact h1.trans (le_mul_of_one_le_right (by positivity) h1s2)
  have hT2 : 2 * (2 * L) ^ 3 * (4 * β ^ 2 * (1 + (R0 * s ^ (-α)) ^ 2) +
        (R0 * s ^ (1 - α)) ^ 2) ≤
      2 * (2 * L) ^ 3 * (16 * (1 + R0 ^ 2) + R0 ^ 2) * s ^ 2 := by
    have hsum : 4 * β ^ 2 * (1 + (R0 * s ^ (-α)) ^ 2) + (R0 * s ^ (1 - α)) ^ 2 ≤
        (16 * (1 + R0 ^ 2) + R0 ^ 2) * s ^ 2 := by linarith
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
  have ha := mul_le_mul_of_nonneg_left hT1
    (by positivity : 0 ≤ c_min⁻¹ + 3 * M₁ ^ 2 / (2 * c_min ^ 3))
  have hb := mul_le_mul_of_nonneg_left hT2 (by positivity : 0 ≤ 2 / c_min)
  unfold roughCgoH1FactorConst3D
  dsimp only [R0] at ha hb ⊢
  linarith

private lemma weakIsoDtNPairingC_eq_bilin_swap_right {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγc : Continuous γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    {u₁ u₂ w₂ : R3 → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (hw₂ : ContDiff ℝ 2 w₂)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u₂ (boxPoint b3 j (L / 2) y) = w₂ (boxPoint b3 j (L / 2) y) ∧
      u₂ (boxPoint b3 j (-L / 2) y) = w₂ (boxPoint b3 j (-L / 2) y)) :
    weakIsoDtNPairingC hL hc_min hγc hbnd
        (embH1C L hL u₁ (hu₁.of_le (by norm_num)))
        (embH1C L hL u₂ (hu₂.of_le (by norm_num))) =
      h1AnisoBilinC L (isoMat3 γ)
        (weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγc)
          (isAnisoElliptic_isoMat3 hbnd) (embH1C L hL u₁ (hu₁.of_le (by norm_num))))
        (embH1C L hL w₂ (hw₂.of_le (by norm_num))) := by
  set g1 := embH1C L hL u₁ (hu₁.of_le (by norm_num))
  set g2 := embH1C L hL u₂ (hu₂.of_le (by norm_num))
  set W2 := embH1C L hL w₂ (hw₂.of_le (by norm_num))
  set U1 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγc)
    (isAnisoElliptic_isoMat3 hbnd) g1
  have hmem_re : g2.1 - W2.1 ∈ H10Box3 L hL :=
    embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.reCLM.contDiff.comp hu₂)
      (Complex.reCLM.contDiff.comp hw₂) fun j y hy =>
      ⟨congrArg Complex.re (hbdry j y hy).1, congrArg Complex.re (hbdry j y hy).2⟩
  have hmem_im : g2.2 - W2.2 ∈ H10Box3 L hL :=
    embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.imCLM.contDiff.comp hu₂)
      (Complex.imCLM.contDiff.comp hw₂) fun j y hy =>
      ⟨congrArg Complex.im (hbdry j y hy).1, congrArg Complex.im (hbdry j y hy).2⟩
  have hsub_zero : ∀ (a : H1Box3 L),
      (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ) a φ = 0) →
      ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
        h1AnisoBilin L (isoMat3 γ) a b₁ = h1AnisoBilin L (isoMat3 γ) a b₂ := by
    intro a ha b₁ b₂ hbm
    have h0 := ha (b₁ - b₂) hbm
    rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγc) (isAnisoElliptic_isoMat3 hbnd)] at h0
    linarith
  have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγc)
    (isAnisoElliptic_isoMat3 hbnd) g1.1
  have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγc)
    (isAnisoElliptic_isoMat3 hbnd) g1.2
  unfold weakIsoDtNPairingC h1AnisoBilinC
  rw [hsub_zero U1.1 hhar1 g2.1 W2.1 hmem_re, hsub_zero U1.2 hhar2 g2.2 W2.2 hmem_im,
    hsub_zero U1.1 hhar1 g2.2 W2.2 hmem_im, hsub_zero U1.2 hhar2 g2.1 W2.1 hmem_re]

private lemma weakIsoDtNPairingC_eq_bilin_swap_left {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγc : Continuous γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    {u₁ u₂ w₁ : R3 → ℂ} (hu₁ : ContDiff ℝ 2 u₁) (hu₂ : ContDiff ℝ 2 u₂) (hw₁ : ContDiff ℝ 2 w₁)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      u₁ (boxPoint b3 j (L / 2) y) = w₁ (boxPoint b3 j (L / 2) y) ∧
      u₁ (boxPoint b3 j (-L / 2) y) = w₁ (boxPoint b3 j (-L / 2) y)) :
    weakIsoDtNPairingC hL hc_min hγc hbnd
        (embH1C L hL u₁ (hu₁.of_le (by norm_num)))
        (embH1C L hL u₂ (hu₂.of_le (by norm_num))) =
      h1AnisoBilinC L (isoMat3 γ)
        (embH1C L hL w₁ (hw₁.of_le (by norm_num)))
        (weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγc)
          (isAnisoElliptic_isoMat3 hbnd) (embH1C L hL u₂ (hu₂.of_le (by norm_num)))) := by
  set g1 := embH1C L hL u₁ (hu₁.of_le (by norm_num))
  set g2 := embH1C L hL u₂ (hu₂.of_le (by norm_num))
  set W1 := embH1C L hL w₁ (hw₁.of_le (by norm_num))
  set U2 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγc)
    (isAnisoElliptic_isoMat3 hbnd) g2
  rw [weakIsoDtNPairingC_symm hL hc_min hγc hbnd g1 g2,
    weakIsoDtNPairingC_eq_bilin_swap_right hL hc_min hγc hbnd hu₂ hu₁ hw₁ hbdry]
  have hsym := fun a b => h1AnisoBilin_symm (L := L) (A := isoMat3 γ)
    (fun x => (isAnisoElliptic_isoMat3 hbnd x).1) a b
  unfold h1AnisoBilinC
  rw [hsym U2.1 W1.1, hsym U2.2 W1.2, hsym U2.1 W1.2, hsym U2.2 W1.1]
  exact congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) rfl (add_comm _ _)

private lemma rough_liouville_bilin_split_one {L : ℝ} (hL : 0 < L)
    {γ g : R3 → ℝ} (hγc : Continuous γ) (hgc : ContDiff ℝ 2 g) (hgpos : ∀ x, 0 < g x)
    (hds : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv b3 j (realCondSqrt g) (boxPoint b3 j (L / 2) y) = 0 ∧
      dirDeriv b3 j (realCondSqrt g) (boxPoint b3 j (-L / 2) y) = 0)
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂)
    (ha₁ : ContDiff ℝ 2 (fun x => (realCondSqrt g x)⁻¹ * v₁ x))
    (ha₂ : ContDiff ℝ 2 (fun x => (realCondSqrt g x)⁻¹ * v₂ x)) :
    h1AnisoBilinC L (isoMat3 γ)
        (embH1C L hL (fun x => (realCondSqrt g x)⁻¹ * v₁ x) (ha₁.of_le (by norm_num)))
        (embH1C L hL (fun x => (realCondSqrt g x)⁻¹ * v₂ x) (ha₂.of_le (by norm_num))) =
      (∫ x in boxSetND b3 L, ∑ k : Fin 3, dirDeriv b3 k v₁ x * dirDeriv b3 k v₂ x) +
      (∫ x in boxSetND b3 L, liouvillePotentialReal g x * v₁ x * v₂ x) +
      ∫ x in boxSetND b3 L, ((γ x - g x : ℝ) : ℂ) *
        ∑ k : Fin 3, dirDeriv b3 k (fun z => (realCondSqrt g z)⁻¹ * v₁ z) x *
          dirDeriv b3 k (fun z => (realCondSqrt g z)⁻¹ * v₂ z) x := by
  let a₁ := fun x => (realCondSqrt g x)⁻¹ * v₁ x
  let a₂ := fun x => (realCondSqrt g x)⁻¹ * v₂ x
  rw [h1AnisoBilinC_embH1C hL (continuous_isoMat3 hγc) (ha₁.of_le (by norm_num))
      (ha₂.of_le (by norm_num))]
  have hliouv := liouville_bilin_identity_C hL hgc hgpos hds hv₁ hv₂
  have hi_g : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      anisoRealToC (isoMat3 g) x i j * dirDeriv b3 i a₁ x * dirDeriv b3 j a₂ x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        ((Complex.continuous_ofReal.comp (continuous_isoMat3 hgc.continuous i j)).mul
          (continuous_dirDeriv b3 i ha₁)).mul (continuous_dirDeriv b3 j ha₂))
  have hi_p : IntegrableOn (fun x => ((γ x - g x : ℝ) : ℂ) *
      ∑ k : Fin 3, dirDeriv b3 k a₁ x * dirDeriv b3 k a₂ x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      ((Complex.continuous_ofReal.comp (hγc.sub hgc.continuous)).mul
        (continuous_finsetSum _ fun k _ =>
          (continuous_dirDeriv b3 k ha₁).mul (continuous_dirDeriv b3 k ha₂)))
  rw [← hliouv, ← integral_add hi_g hi_p]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  have hdiag : ∀ (f : R3 → ℝ),
      (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC (isoMat3 f) x i j * dirDeriv b3 i a₁ x * dirDeriv b3 j a₂ x) =
        (f x : ℂ) * ∑ k : Fin 3, dirDeriv b3 k a₁ x * dirDeriv b3 k a₂ x := fun f => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have ht : ∀ j : Fin 3,
        anisoRealToC (isoMat3 f) x i j * dirDeriv b3 i a₁ x * dirDeriv b3 j a₂ x =
          if j = i then (f x : ℂ) * (dirDeriv b3 i a₁ x * dirDeriv b3 i a₂ x) else 0 :=
      fun j => by
        by_cases hji : j = i
        · subst hji; simp [anisoRealToC, isoMat3_apply]; ring
        · have hij : i ≠ j := Ne.symm hji; simp [anisoRealToC, isoMat3_apply, hji, hij]
    simp only [ht, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hdiag γ, hdiag g]; push_cast; ring

private lemma rough_cgo_liouville_rem_bound {X : Set R3}
    {R L c_min C_max M₁ L₁ α s : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hL : 0 < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα : 0 < α) (hα_hi : α ≤ 1) (hs1 : 1 ≤ s) (hRh : R + Real.sqrt 3 * s⁻¹ < L / 2)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁)
    (hhol₁ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (ζ : R3) (F₁ F₂ : Finset (Fin 3 → ℤ)) (c₁ c₂ : (Fin 3 → ℤ) → ℂ)
    (hc₁ : ∑ n ∈ F₁, ‖c₁ n‖ ^ 2 ≤ (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α)) ^ 2)
    (hc₂ : ∑ n ∈ F₂, ‖c₂ n‖ ^ 2 ≤ (2 * roughCgoSrcConst3D L c_min M₁ L₁ α * s ^ (-α)) ^ 2) :
    let ξ : R3 := (2 * Real.pi) • ζ
    let γ₁_h := mollify3D s⁻¹ γ₁
    let γ₂_h := mollify3D s⁻¹ γ₂
    let v₁ := cgoFinWave3D ξ s (2 * L) 1 F₁ c₁
    let v₂ := cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂
    let R0 := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
    let C_q := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
    ‖(∫ x in boxSetND b3 L,
        (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) * v₁ x * v₂ x) -
      (distLiouvilleFourier3D L γ₁_h ζ - distLiouvilleFourier3D L γ₂_h ζ)‖ ≤
      2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) * s ^ (1 - 2 * α) := by
  intro ξ γ₁_h γ₂_h v₁ v₂ R0 C_q
  have hs : 0 < s := by linarith
  have hh : 0 < s⁻¹ := inv_pos.mpr hs
  have hh1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hγ₁_abs : ∀ z, |γ₁ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₁ z).1], (hbnd₁ z).2⟩
  have hγ₂_abs : ∀ z, |γ₂ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₂ z).1], (hbnd₂ z).2⟩
  have hγ₁h_c2 : ContDiff ℝ 2 γ₁_h :=
    (contDiff_mollify3D_two hh hC_pos.le hγ₁.continuous.aestronglyMeasurable hγ₁_abs).1
  have hγ₂h_c2 : ContDiff ℝ 2 γ₂_h :=
    (contDiff_mollify3D_two hh hC_pos.le hγ₂.continuous.aestronglyMeasurable hγ₂_abs).1
  have hγ₁h_pos : ∀ z, 0 < γ₁_h z := fun z =>
    lt_of_lt_of_le hc_min (mollify3D_bounds hh hγ₁.continuous.aestronglyMeasurable hbnd₁ z).1
  have hγ₂h_pos : ∀ z, 0 < γ₂_h z := fun z =>
    lt_of_lt_of_le hc_min (mollify3D_bounds hh hγ₂.continuous.aestronglyMeasurable hbnd₂ z).1
  have hγ₁h_supp : tsupport (fun z => γ₁_h z - 1) ⊆ Metric.closedBall 0 (R + Real.sqrt 3 * s⁻¹) :=
    tsupport_mollify3D_sub_one_subset hh hXsub hsupp₁
  have hγ₂h_supp : tsupport (fun z => γ₂_h z - 1) ⊆ Metric.closedBall 0 (R + Real.sqrt 3 * s⁻¹) :=
    tsupport_mollify3D_sub_one_subset hh hXsub hsupp₂
  have hR0_nn : 0 ≤ R0 := mul_nonneg zero_le_two (roughCgoSrcConst3D_nonneg hc_min hM₁ hL₁)
  have hCq_nn : 0 ≤ C_q := by positivity
  have hv₁_c : Continuous v₁ := (contDiff_cgoFinWave3D ξ s (2 * L) 1 F₁ c₁).continuous
  have hv₂_c : Continuous v₂ := (contDiff_cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂).continuous
  let ψ₁ := cgoFinRem3D ξ (2 * L) F₁ c₁
  let ψ₂ := cgoFinRem3D ξ (2 * L) F₂ c₂
  have hψ₁_c : Continuous ψ₁ := (contDiff_cgoFinRem3D ξ (2 * L) F₁ c₁).continuous
  have hψ₂_c : Continuous ψ₂ := (contDiff_cgoFinRem3D ξ (2 * L) F₂ c₂).continuous
  have hq_c : ∀ {g : R3 → ℝ}, ContDiff ℝ 2 g → (∀ x, 0 < g x) →
      Continuous (liouvillePotentialReal g) := fun {g} hg hp => by
    have hsr := contDiff_realCondSqrt hg hp
    have hl : Continuous (laplacian (realCondSqrt g)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt g))]
      exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hsr
    exact hl.div hsr.continuous (realCondSqrt_ne_zero hp)
  have hqd_c : Continuous
      (fun x => liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) :=
    (hq_c hγ₁h_c2 hγ₁h_pos).sub (hq_c hγ₂h_c2 hγ₂h_pos)
  have hexp_c : Continuous (fun x : R3 => Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)))
  have hIh_eq : distLiouvilleFourier3D L γ₁_h ζ - distLiouvilleFourier3D L γ₂_h ζ =
      ∫ x in boxSetND b3 L,
        (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
    have hi_q1 : IntegrableOn
        (fun x => liouvillePotentialReal γ₁_h x * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((hq_c hγ₁h_c2 hγ₁h_pos).mul hexp_c)
    have hi_q2 : IntegrableOn
        (fun x => liouvillePotentialReal γ₂_h x * Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((hq_c hγ₂h_c2 hγ₂h_pos).mul hexp_c)
    rw [← fourier_liouvillePotentialReal_eq_distLiouvilleFourier3D hL (by linarith : 2 * (R +
          Real.sqrt 3 * s⁻¹) < L) hγ₁h_c2 hγ₁h_pos hγ₁h_supp ζ,
      ← fourier_liouvillePotentialReal_eq_distLiouvilleFourier3D hL (by linarith : 2 * (R +
          Real.sqrt 3 * s⁻¹) < L) hγ₂h_c2 hγ₂h_pos hγ₂h_supp ζ]
    change (∫ x in boxSetND b3 L, liouvillePotentialReal γ₁_h x *
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) -
      (∫ x in boxSetND b3 L, liouvillePotentialReal γ₂_h x *
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) = _
    rw [← integral_sub hi_q1 hi_q2]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
  have hi_v12 : IntegrableOn
      (fun x => (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) * v₁ x * v₂ x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L ((hqd_c.mul hv₁_c).mul hv₂_c)
  have hi_ve : IntegrableOn
      (fun x => (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) *
        Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (hqd_c.mul hexp_c)
  rw [hIh_eq, ← integral_sub hi_v12 hi_ve]
  have hpow_h : (s⁻¹) ^ (α - 1) = s ^ (1 - α) := by
    rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]; congr 1; ring
  have hqd_bd : ∀ x : R3,
      ‖liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x‖ ≤ 2 * C_q * s ^ (1 - α) :=
    fun x => by
      have h1 := norm_liouvillePotentialReal_mollify3D_le_C1_alpha hh hh1 hα hα_hi hL₁ hc_min hM₁
        hγ₁ hbnd₁ hgrad₁ hhol₁ x
      have h2 := norm_liouvillePotentialReal_mollify3D_le_C1_alpha hh hh1 hα hα_hi hL₁ hc_min hM₁
        hγ₂ hbnd₂ hgrad₂ hhol₂ x
      rw [hpow_h] at h1 h2
      calc _ ≤ ‖liouvillePotentialReal γ₁_h x‖ + ‖liouvillePotentialReal γ₂_h x‖ := norm_sub_le _ _
        _ ≤ C_q * s ^ (1 - α) + C_q * s ^ (1 - α) := add_le_add h1 h2
        _ = 2 * C_q * s ^ (1 - α) := by ring
  have hpt_r : ∀ x ∈ boxSetND b3 L,
      ‖(liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) * v₁ x * v₂ x -
        (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ ≤
      2 * C_q * s ^ (1 - α) * (‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) := fun x _ => by
    have hv12 : v₁ x * v₂ x = Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (1 + ψ₁ x) * (1 + ψ₂ x) :=
      by
      dsimp only [v₁, v₂, ψ₁, ψ₂]; unfold cgoFinWave3D
      calc _ = (cgoPlaneWaveND (cgoSignedVec3D ξ s 1) x *
              cgoPlaneWaveND (cgoSignedVec3D ξ s (-1)) x) *
              (1 + cgoFinRem3D ξ (2 * L) F₁ c₁ x) * (1 + cgoFinRem3D ξ (2 * L) F₂ c₂ x) := by ring
        _ = _ := by rw [cgoPlaneWaveND_signed_mul]
    have hfac : (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) * v₁ x * v₂ x -
        (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) =
        (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) *
          Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := by
      rw [mul_assoc, hv12]; ring
    rw [hfac, norm_mul, norm_mul]
    have hexp1 : ‖Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ = 1 := by
      rw [show -Complex.I * (⟪ξ, x⟫ : ℂ) = ((-⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    rw [hexp1, mul_one]
    have htri : ‖ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x‖ ≤ ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (by rw [norm_mul]))
    exact mul_le_mul (hqd_bd x) htri (norm_nonneg _) (by positivity)
  have hcs_box : ∀ {f g : R3 → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∫ x in boxSetND b3 L, f x * g x ≤
        Real.sqrt (∫ x in boxSetND b3 L, f x ^ 2) *
          Real.sqrt (∫ x in boxSetND b3 L, g x ^ 2) := by
    intro f g hf hg hf0 hg0
    have h1 := sq_integral_mul_le_boxSetND b3 L hf hg
    have hnn : 0 ≤ ∫ x in boxSetND b3 L, f x * g x :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => mul_nonneg (hf0 x) (hg0 x)
    have hsq := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_sq hnn, Real.sqrt_mul
      (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => sq_nonneg _)] at hsq
    exact hsq
  have hvol_le : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus ξ hL (continuous_const : Continuous fun _ : R3 =>
      (1 : ℝ) ^ 2) (fun _ => by positivity)
    simpa [Measure.real] using h1
  have hmul_sq : Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3) = (2 * L) ^ 3 :=
    Real.mul_self_sqrt (by positivity)
  have hψ1_L2 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₁ x‖ ^ 2) ≤
      Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α)) := by
    calc _ ≤ Real.sqrt ((2 * L) ^ 3 * (R0 * s ^ (-α)) ^ 2) :=
          Real.sqrt_le_sqrt (cgo_fin_rem_L2_le_of_sum_3D ξ hL F₁ c₁ hc₁)
      _ = Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hψ2_L2 : Real.sqrt (∫ x in boxSetND b3 L, ‖ψ₂ x‖ ^ 2) ≤
      Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α)) := by
    calc _ ≤ Real.sqrt ((2 * L) ^ 3 * (R0 * s ^ (-α)) ^ 2) :=
          Real.sqrt_le_sqrt (cgo_fin_rem_L2_le_of_sum_3D ξ hL F₂ c₂ hc₂)
      _ = Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α)) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hI1 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ ≤ (2 * L) ^ 3 * (R0 * s ^ (-α)) := by
    have h := hcs_box continuous_const hψ₁_c.norm (fun _ => zero_le_one) (fun _ => norm_nonneg _)
    simp only [one_mul] at h
    calc _ ≤ Real.sqrt ((2 * L) ^ 3) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α))) :=
          h.trans (mul_le_mul (Real.sqrt_le_sqrt hvol_le) hψ1_L2 (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _))
      _ = (2 * L) ^ 3 * (R0 * s ^ (-α)) := by rw [← mul_assoc, hmul_sq]
  have hI2 : ∫ x in boxSetND b3 L, ‖ψ₂ x‖ ≤ (2 * L) ^ 3 * (R0 * s ^ (-α)) := by
    have h := hcs_box continuous_const hψ₂_c.norm (fun _ => zero_le_one) (fun _ => norm_nonneg _)
    simp only [one_mul] at h
    calc _ ≤ Real.sqrt ((2 * L) ^ 3) * (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α))) :=
          h.trans (mul_le_mul (Real.sqrt_le_sqrt hvol_le) hψ2_L2 (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _))
      _ = (2 * L) ^ 3 * (R0 * s ^ (-α)) := by rw [← mul_assoc, hmul_sq]
  have hI12 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖ ≤ (2 * L) ^ 3 * (R0 ^ 2 * s ^ (-α)) := by
    have h := hcs_box hψ₁_c.norm hψ₂_c.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hsq_le : (s ^ (-α)) ^ 2 ≤ s ^ (-α) := by
      rw [sq]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hs.le _)
        (Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith))
    calc _ ≤ (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α))) *
            (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α))) :=
          h.trans (mul_le_mul hψ1_L2 hψ2_L2 (Real.sqrt_nonneg _) (by positivity))
      _ = (2 * L) ^ 3 * (R0 ^ 2 * (s ^ (-α)) ^ 2) := by
          rw [show (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α))) *
              (Real.sqrt ((2 * L) ^ 3) * (R0 * s ^ (-α))) =
            (Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3)) *
              (R0 ^ 2 * (s ^ (-α)) ^ 2) by ring, hmul_sq]
      _ ≤ (2 * L) ^ 3 * (R0 ^ 2 * s ^ (-α)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg R0))
            (by positivity)
  have hi_rc : ∀ {f : R3 → ℝ}, Continuous f → IntegrableOn f (boxSetND b3 L) volume := fun hf =>
    (integrableOn_boxSetND_of_continuous b3 L (Complex.continuous_ofReal.comp hf)).re
  have hi1 := hi_rc hψ₁_c.norm
  have hi2 := hi_rc hψ₂_c.norm
  have hi3 : IntegrableOn (fun x => ‖ψ₁ x‖ * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
    hi_rc (hψ₁_c.norm.mul hψ₂_c.norm)
  have hi12 : IntegrableOn (fun x => ‖ψ₁ x‖ + ‖ψ₂ x‖) (boxSetND b3 L) volume := hi1.add hi2
  have hi123 : IntegrableOn (fun x => ‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖)
      (boxSetND b3 L) volume := hi12.add hi3
  have hspow : s ^ (1 - α) * s ^ (-α) = s ^ (1 - 2 * α) := by
    rw [← Real.rpow_add hs]; congr 1; ring
  calc ‖∫ x in boxSetND b3 L, _‖
      ≤ ∫ x in boxSetND b3 L, ‖(liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) *
          v₁ x * v₂ x - (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) *
            Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in boxSetND b3 L, 2 * C_q * s ^ (1 - α) * (‖ψ₁ x‖ + ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) :=
        setIntegral_mono_on
          (hi_rc (((hqd_c.mul hv₁_c).mul hv₂_c).sub (hqd_c.mul hexp_c)).norm)
          (hi123.const_mul (2 * C_q * s ^ (1 - α))) (measurableSet_boxSetND b3 L) hpt_r
    _ = 2 * C_q * s ^ (1 - α) * ((∫ x in boxSetND b3 L, ‖ψ₁ x‖) +
          (∫ x in boxSetND b3 L, ‖ψ₂ x‖) + ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖) := by
        rw [integral_const_mul, integral_add hi12 hi3, integral_add hi1 hi2]
    _ ≤ 2 * C_q * s ^ (1 - α) * ((2 * L) ^ 3 * (2 * R0 + R0 ^ 2) * s ^ (-α)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hI1, hI2, hI12]) (by positivity)
    _ = 2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) * s ^ (1 - 2 * α) := by
        rw [← hspow]; ring

/-- **End-to-End Rough `C^{1,α}` Weak `H¹` DtN-to-Distributional-Fourier Bridge (3D):**
For ANY pair of `C^{1,α}` conductivities `γ₁, γ₂` (`1/2 < α ≤ 1`, ZERO second derivatives!)
with `γ_j = 1` outside `X ⊆ closedBall 0 R` (`2 R < L`), `c_min ≤ γ_j ≤ C_max`, `‖Dγ_j‖ ≤ M₁`,
`‖Dγ_j(x) - Dγ_j(y)‖ ≤ L₁ ‖x - y‖^α`, weak `H¹` DtN difference `≤ δ`, and any `ζ : R3`, `s ≥ 1`
with `π ‖ζ‖ ≤ s`, `R + √3 s⁻¹ < L / 2`, and `roughCgoContrConst3D * s^{-α} ≤ 1/2`:
`‖distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ‖ ≤
  δ * roughCgoH1FactorConst3D * s² * exp (√3 L β) + roughDtNRemConst3D * (1 + ‖ζ‖²) * s^{1 - 2α}`.
-/
theorem rough_weak_dtn_to_dist_fourier_3D {X : Set R3}
    {R L c_min C_max M₁ L₁ α δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1) (hδ : 0 ≤ δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁)
    (hhol₁ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn_δ : ∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
      ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
        δ * Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
            Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))))
    (ζ : R3) {s : ℝ} (hs1 : 1 ≤ s) (hζs : Real.pi * ‖ζ‖ ≤ s)
    (hRh : R + Real.sqrt 3 * s⁻¹ < L / 2)
    (hcontr : roughCgoContrConst3D L c_min M₁ L₁ α * s ^ (-α) ≤ 1 / 2) :
    ‖distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ‖ ≤
      δ * roughCgoH1FactorConst3D L c_min M₁ L₁ α * s ^ 2 *
          Real.exp (Real.sqrt 3 * L * cgoBetaND ((2 * Real.pi) • ζ) s) +
        roughDtNRemConst3D L c_min M₁ L₁ α * (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) := by
  have hL : 0 < L := by linarith
  have hs : 0 < s := by linarith
  have hh : 0 < s⁻¹ := inv_pos.mpr hs
  have hh1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have hα : 0 < α := by linarith
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hγ₁_abs : ∀ z, |γ₁ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₁ z).1], (hbnd₁ z).2⟩
  have hγ₂_abs : ∀ z, |γ₂ z| ≤ C_max := fun z => abs_le.mpr ⟨by linarith [(hbnd₂ z).1], (hbnd₂ z).2⟩
  set ξ : R3 := (2 * Real.pi) • ζ
  have hξs : ‖ξ‖ ≤ 2 * s := by
    dsimp only [ξ]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
  set β : ℝ := cgoBetaND ξ s
  set γ₁_h : R3 → ℝ := mollify3D s⁻¹ γ₁
  set γ₂_h : R3 → ℝ := mollify3D s⁻¹ γ₂
  have hγ₁h_c2 : ContDiff ℝ 2 γ₁_h :=
    (contDiff_mollify3D_two hh hC_pos.le hγ₁.continuous.aestronglyMeasurable hγ₁_abs).1
  have hγ₂h_c2 : ContDiff ℝ 2 γ₂_h :=
    (contDiff_mollify3D_two hh hC_pos.le hγ₂.continuous.aestronglyMeasurable hγ₂_abs).1
  have hγ₁h_bnd : ∀ z, c_min ≤ γ₁_h z ∧ γ₁_h z ≤ C_max :=
    fun z => mollify3D_bounds hh hγ₁.continuous.aestronglyMeasurable hbnd₁ z
  have hγ₂h_bnd : ∀ z, c_min ≤ γ₂_h z ∧ γ₂_h z ≤ C_max :=
    fun z => mollify3D_bounds hh hγ₂.continuous.aestronglyMeasurable hbnd₂ z
  have hγ₁h_pos : ∀ z, 0 < γ₁_h z := fun z => lt_of_lt_of_le hc_min (hγ₁h_bnd z).1
  have hγ₂h_pos : ∀ z, 0 < γ₂_h z := fun z => lt_of_lt_of_le hc_min (hγ₂h_bnd z).1
  have hds₁ := mollify3D_bdry_dirDeriv_zero hL hh hXsub hRh hsupp₁
  have hds₂ := mollify3D_bdry_dirDeriv_zero hL hh hXsub hRh hsupp₂
  have hbdry_one : ∀ x : R3, (∃ j : Fin 3, |⟪b3 j, x⟫| = L / 2) →
      realCondSqrt γ₁_h x = 1 ∧ realCondSqrt γ₂_h x = 1 := by
    rintro x ⟨j, hj⟩
    have hx_gt : R + Real.sqrt 3 * s⁻¹ < ‖x‖ := by
      have hcs : |⟪b3 j, x⟫| ≤ ‖x‖ := by
        calc |⟪b3 j, x⟫| ≤ ‖b3 j‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [b3.orthonormal.1 j, one_mul]
      linarith
    exact ⟨by simp [realCondSqrt, γ₁_h, mollify3D_eq_one_outside hh hXsub hsupp₁ hx_gt],
      by simp [realCondSqrt, γ₂_h, mollify3D_eq_one_outside hh hXsub hsupp₂ hx_gt]⟩
  refine le_of_forall_pos_le_add fun η hη => ?_
  set H1_bd : ℝ := roughCgoH1FactorConst3D L c_min M₁ L₁ α * s ^ 2 *
    Real.exp (Real.sqrt 3 * L * β)
  have hH1_nn : 0 ≤ H1_bd :=
    mul_nonneg (mul_nonneg (roughCgoH1FactorConst3D_nonneg hL hc_min hM₁ hL₁) (sq_nonneg s))
      (Real.exp_nonneg _)
  set K_err : ℝ := 4 * C_max * Real.sqrt H1_bd + 1
  have hK_err_pos : 0 < K_err := by positivity
  set ε : ℝ := (η / K_err) ^ 2
  have hε : 0 < ε := pow_pos (div_pos hη hK_err_pos) 2
  obtain ⟨F₁, c₁, hres₁, hc₁, hg₁⟩ := rough_cgo_fin_quasimode_exists_3D hR hXsub hRL hc_min hM₁ hL₁
    hα_lo hα_hi hγ₁ hsupp₁ hbnd₁ hgrad₁ hhol₁ ξ hs1 hξs hRh hcontr 1 (by norm_num) hε
  obtain ⟨F₂, c₂, hres₂, hc₂, hg₂⟩ := rough_cgo_fin_quasimode_exists_3D hR hXsub hRL hc_min hM₁ hL₁
    hα_lo hα_hi hγ₂ hsupp₂ hbnd₂ hgrad₂ hhol₂ ξ hs1 hξs hRh hcontr (-1) (by norm_num) hε
  let v₁ := cgoFinWave3D ξ s (2 * L) 1 F₁ c₁
  let v₂ := cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂
  let u₁ := fun x => (realCondSqrt γ₁_h x)⁻¹ * v₁ x
  let u₂ := fun x => (realCondSqrt γ₂_h x)⁻¹ * v₂ x
  let w₁ := fun x => (realCondSqrt γ₂_h x)⁻¹ * v₁ x
  let w₂ := fun x => (realCondSqrt γ₁_h x)⁻¹ * v₂ x
  have hv₁_sm : ContDiff ℝ 2 v₁ := (contDiff_cgoFinWave3D ξ s (2 * L) 1 F₁ c₁).of_le (by simp)
  have hv₂_sm : ContDiff ℝ 2 v₂ := (contDiff_cgoFinWave3D ξ s (2 * L) (-1) F₂ c₂).of_le (by simp)
  have hsinv_sm : ∀ {g : R3 → ℝ}, ContDiff ℝ 2 g → (∀ x, 0 < g x) →
      ContDiff ℝ 2 (fun z => (realCondSqrt g z)⁻¹) := fun hg hp => by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hp z)).comp z
      (contDiff_realCondSqrt hg hp).contDiffAt
  have hu₁_sm : ContDiff ℝ 2 u₁ := (hsinv_sm hγ₁h_c2 hγ₁h_pos).mul hv₁_sm
  have hu₂_sm : ContDiff ℝ 2 u₂ := (hsinv_sm hγ₂h_c2 hγ₂h_pos).mul hv₂_sm
  have hw₁_sm : ContDiff ℝ 2 w₁ := (hsinv_sm hγ₂h_c2 hγ₂h_pos).mul hv₁_sm
  have hw₂_sm : ContDiff ℝ 2 w₂ := (hsinv_sm hγ₁h_c2 hγ₁h_pos).mul hv₂_sm
  have hgr₁ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁_h x (b3 j)| ≤ M₁ := fun x _ j =>
    abs_fderiv_mollify3D_le_C1 hh hC_pos.le hM₁ hγ₁ hγ₁_abs hgrad₁ j x
  have hgr₂ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂_h x (b3 j)| ≤ M₁ := fun x _ j =>
    abs_fderiv_mollify3D_le_C1 hh hC_pos.le hM₁ hγ₂ hγ₂_abs hgrad₂ j x
  have hH1_u1 : h1NormSqC L (embH1C L hL u₁ (hu₁_sm.of_le (by norm_num))) ≤ H1_bd :=
    rough_cgo_u_h1NormSqC_le hL hc_min hM₁ hL₁ hα hs1 ξ hξs hγ₁h_c2 hγ₁h_pos hγ₁h_bnd hgr₁
      1 (by norm_num) hc₁ hg₁ hu₁_sm
  have hH1_u2 : h1NormSqC L (embH1C L hL u₂ (hu₂_sm.of_le (by norm_num))) ≤ H1_bd :=
    rough_cgo_u_h1NormSqC_le hL hc_min hM₁ hL₁ hα hs1 ξ hξs hγ₂h_c2 hγ₂h_pos hγ₂h_bnd hgr₂
      (-1) (by norm_num) hc₂ hg₂ hu₂_sm
  have hH1_w1 : h1NormSqC L (embH1C L hL w₁ (hw₁_sm.of_le (by norm_num))) ≤ H1_bd :=
    rough_cgo_u_h1NormSqC_le hL hc_min hM₁ hL₁ hα hs1 ξ hξs hγ₂h_c2 hγ₂h_pos hγ₂h_bnd hgr₂
      1 (by norm_num) hc₁ hg₁ hw₁_sm
  have hH1_w2 : h1NormSqC L (embH1C L hL w₂ (hw₂_sm.of_le (by norm_num))) ≤ H1_bd :=
    rough_cgo_u_h1NormSqC_le hL hc_min hM₁ hL₁ hα hs1 ξ hξs hγ₁h_c2 hγ₁h_pos hγ₁h_bnd hgr₁
      (-1) (by norm_num) hc₂ hg₂ hw₂_sm
  set g1 := embH1C L hL u₁ (hu₁_sm.of_le (by norm_num))
  set g2 := embH1C L hL u₂ (hu₂_sm.of_le (by norm_num))
  set W1 := embH1C L hL w₁ (hw₁_sm.of_le (by norm_num))
  set W2 := embH1C L hL w₂ (hw₂_sm.of_le (by norm_num))
  set U1 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) g1
  set U2 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) g2
  have hpair1_eq : weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 =
      h1AnisoBilinC L (isoMat3 γ₁) U1 W2 :=
    weakIsoDtNPairingC_eq_bilin_swap_right hL hc_min hγ₁.continuous hbnd₁ hu₁_sm hu₂_sm hw₂_sm
      fun j y _ =>
        ⟨by
          have h1 := hbdry_one (boxPoint b3 j (L / 2) y)
            ⟨j, by rw [boxPoint_inner_same, abs_of_pos (by linarith)]⟩
          dsimp only [u₂, w₂]; rw [h1.1, h1.2],
         by
          have h1 := hbdry_one (boxPoint b3 j (-L / 2) y)
            ⟨j, by rw [boxPoint_inner_same, neg_div, abs_neg, abs_of_pos (by linarith)]⟩
          dsimp only [u₂, w₂]; rw [h1.1, h1.2]⟩
  have hpair2_eq : weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2 =
      h1AnisoBilinC L (isoMat3 γ₂) W1 U2 :=
    weakIsoDtNPairingC_eq_bilin_swap_left hL hc_min hγ₂.continuous hbnd₂ hu₁_sm hu₂_sm hw₁_sm
      fun j y _ =>
        ⟨by
          have h1 := hbdry_one (boxPoint b3 j (L / 2) y)
            ⟨j, by rw [boxPoint_inner_same, abs_of_pos (by linarith)]⟩
          dsimp only [u₁, w₁]; rw [h1.1, h1.2],
         by
          have h1 := hbdry_one (boxPoint b3 j (-L / 2) y)
            ⟨j, by rw [boxPoint_inner_same, neg_div, abs_neg, abs_of_pos (by linarith)]⟩
          dsimp only [u₁, w₁]; rw [h1.1, h1.2]⟩
  set P₁ : ℂ := ∫ x in boxSetND b3 L, ((γ₁ x - γ₁_h x : ℝ) : ℂ) *
    ∑ k : Fin 3, dirDeriv b3 k u₁ x * dirDeriv b3 k w₂ x
  set P₂ : ℂ := ∫ x in boxSetND b3 L, ((γ₂ x - γ₂_h x : ℝ) : ℂ) *
    ∑ k : Fin 3, dirDeriv b3 k w₁ x * dirDeriv b3 k u₂ x
  set I_cgo : ℂ := ∫ x in boxSetND b3 L,
    (liouvillePotentialReal γ₁_h x - liouvillePotentialReal γ₂_h x) * v₁ x * v₂ x
  have hcl_diff : h1AnisoBilinC L (isoMat3 γ₁) g1 W2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2 =
      I_cgo + P₁ - P₂ := by
    have h1 := rough_liouville_bilin_split_one hL hγ₁.continuous hγ₁h_c2 hγ₁h_pos hds₁
      hv₁_sm hv₂_sm hu₁_sm hw₂_sm
    have h2 := rough_liouville_bilin_split_one hL hγ₂.continuous hγ₂h_c2 hγ₂h_pos hds₂
      hv₁_sm hv₂_sm hw₁_sm hu₂_sm
    rw [h1, h2]
    have hq_cont : ∀ {g : R3 → ℝ}, ContDiff ℝ 2 g → (∀ x, 0 < g x) →
        Continuous (liouvillePotentialReal g) := fun {g} hg hp => by
      have hsr := contDiff_realCondSqrt hg hp
      have hl : Continuous (laplacian (realCondSqrt g)) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt g))]
        exact continuous_finsetSum _ fun j _ => continuous_dirDeriv2 b3 j hsr
      exact hl.div hsr.continuous (realCondSqrt_ne_zero hp)
    have hi1 : IntegrableOn (fun x => liouvillePotentialReal γ₁_h x * v₁ x * v₂ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((hq_cont hγ₁h_c2 hγ₁h_pos).mul hv₁_sm.continuous).mul hv₂_sm.continuous)
    have hi2 : IntegrableOn (fun x => liouvillePotentialReal γ₂_h x * v₁ x * v₂ x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((hq_cont hγ₂h_c2 hγ₂h_pos).mul hv₁_sm.continuous).mul hv₂_sm.continuous)
    have hq_sub : (∫ x in boxSetND b3 L, liouvillePotentialReal γ₁_h x * v₁ x * v₂ x) -
        (∫ x in boxSetND b3 L, liouvillePotentialReal γ₂_h x * v₁ x * v₂ x) = I_cgo := by
      rw [← integral_sub hi1 hi2]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
    linear_combination hq_sub
  have herr1 : ‖h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2‖ ≤
      2 * C_max * Real.sqrt ε * Real.sqrt H1_bd := by
    rw [norm_sub_rev]
    have hsub : h1AnisoBilinC L (isoMat3 γ₁) g1 W2 - h1AnisoBilinC L (isoMat3 γ₁) U1 W2 =
        h1AnisoBilinC L (isoMat3 γ₁) (g1.1 - U1.1, g1.2 - U1.2) W2 := by
      unfold h1AnisoBilinC
      simp only [h1AnisoBilin_sub_left hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁)]
      push_cast; ring
    rw [hsub]
    have hb := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (g1.1 - U1.1, g1.2 - U1.2) W2
    have hW2_g : h1GradNormSqC L W2 ≤ H1_bd := by
      refine le_trans ?_ hH1_w2
      unfold h1GradNormSqC h1NormSqC h1ValNormSq
      linarith only [sq_nonneg ‖h1ValLp L W2.1‖, sq_nonneg ‖h1ValLp L W2.2‖]
    exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hres₁) (by positivity))
      (Real.sqrt_le_sqrt hW2_g) (Real.sqrt_nonneg _) (by positivity))
  have herr2 : ‖h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2‖ ≤
      2 * C_max * Real.sqrt ε * Real.sqrt H1_bd := by
    rw [norm_sub_rev]
    have hsub : h1AnisoBilinC L (isoMat3 γ₂) W1 g2 - h1AnisoBilinC L (isoMat3 γ₂) W1 U2 =
        h1AnisoBilinC L (isoMat3 γ₂) W1 (g2.1 - U2.1, g2.2 - U2.2) := by
      unfold h1AnisoBilinC
      simp only [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂)]
      push_cast; ring
    rw [hsub]
    have hb := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) W1 (g2.1 - U2.1, g2.2 - U2.2)
    have hW1_g : h1GradNormSqC L W1 ≤ H1_bd := by
      refine le_trans ?_ hH1_w1
      unfold h1GradNormSqC h1NormSqC h1ValNormSq
      linarith only [sq_nonneg ‖h1ValLp L W1.1‖, sq_nonneg ‖h1ValLp L W1.2‖]
    calc _ ≤ 2 * C_max * Real.sqrt H1_bd * Real.sqrt ε :=
          hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW1_g) (by positivity))
            (Real.sqrt_le_sqrt hres₂) (Real.sqrt_nonneg _) (by positivity))
      _ = 2 * C_max * Real.sqrt ε * Real.sqrt H1_bd := by ring
  set I_h : ℂ := distLiouvilleFourier3D L γ₁_h ζ - distLiouvilleFourier3D L γ₂_h ζ
  set R0 : ℝ := 2 * roughCgoSrcConst3D L c_min M₁ L₁ α
  set C_q : ℝ := (105 / (32 * c_min)) * L₁ * (Real.sqrt 3) ^ α + 3 * M₁ ^ 2 / (4 * c_min ^ 2)
  have hR0_nn : 0 ≤ R0 := mul_nonneg zero_le_two (roughCgoSrcConst3D_nonneg hc_min hM₁ hL₁)
  have hCq_nn : 0 ≤ C_q := by positivity
  have hrem_int : ‖I_cgo - I_h‖ ≤ 2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) * s ^ (1 - 2 * α) :=
    rough_cgo_liouville_rem_bound hXsub hL hc_min hM₁ hL₁ hα hα_hi hs1 hRh hγ₁ hγ₂ hsupp₁ hsupp₂
      hbnd₁ hbnd₂ hgrad₁ hgrad₂ hhol₁ hhol₂ ζ F₁ F₂ c₁ c₂ hc₁ hc₂
  have hξ2 : 1 + ‖ξ‖ ^ 2 ≤ 4 * Real.pi ^ 2 * (1 + ‖ζ‖ ^ 2) := by
    dsimp only [ξ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow]
    have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith only [Real.pi_gt_three]
    nlinarith only [hpi, sq_nonneg ‖ζ‖]
  have hP1_bd : ‖P₁‖ ≤ 4 * Real.pi ^ 2 * roughBilinPerturbConst3D L c_min M₁ L₁ α *
      (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) :=
    (rough_bilin_perturb_bound_3D hL hc_min hM₁ hL₁ hα hα_hi hγ₁ hbnd₁ hgrad₁ hhol₁
      ξ hs1 hξs F₁ F₂ c₁ c₂ hc₁ hg₁ hc₂ hg₂).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2
        (roughBilinPerturbConst3D_nonneg hL hc_min hM₁ hL₁)) (Real.rpow_nonneg hs.le _)).trans_eq
        (by ring))
  have hP2_bd : ‖P₂‖ ≤ 4 * Real.pi ^ 2 * roughBilinPerturbConst3D L c_min M₁ L₁ α *
      (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) :=
    (rough_bilin_perturb_bound_3D hL hc_min hM₁ hL₁ hα hα_hi hγ₂ hbnd₂ hgrad₂ hhol₂
      ξ hs1 hξs F₁ F₂ c₁ c₂ hc₁ hg₁ hc₂ hg₂).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hξ2
        (roughBilinPerturbConst3D_nonneg hL hc_min hM₁ hL₁)) (Real.rpow_nonneg hs.le _)).trans_eq
        (by ring))
  have hmoll_bd : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hb : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
      (hgr : ∀ z, ‖fderiv ℝ γ z‖ ≤ M₁)
      (hhl : ∀ x y, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α),
      ‖distLiouvilleFourier3D L (mollify3D s⁻¹ γ) ζ - distLiouvilleFourier3D L γ ζ‖ ≤
        2 * distMollDiffConst3D L c_min M₁ L₁ α * (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) :=
    fun hγ hb hgr hhl => by
      have h1 := norm_distLiouvilleFourier3D_mollify_sub_le hL hh hh1 hc_min hM₁ hL₁ hα hα_hi
        hγ hb hgr hhl ζ
      have hpow : (s⁻¹) ^ α ≤ s ^ (1 - 2 * α) := by
        rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le]
        exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith only [hα_hi])
      have hζ1 : 1 + ‖ζ‖ ≤ 2 * (1 + ‖ζ‖ ^ 2) := by nlinarith only [sq_nonneg (‖ζ‖ - 1 / 2)]
      have hdm : 0 ≤ distMollDiffConst3D L c_min M₁ L₁ α :=
        distMollDiffConst3D_nonneg hL hc_min hM₁ hL₁
      exact h1.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hζ1 hdm) hpow
        (Real.rpow_nonneg hh.le _) (by positivity)).trans_eq (by ring))
  have hm1_bd := hmoll_bd hγ₁ hbnd₁ hgrad₁ hhol₁
  have hm2_bd := hmoll_bd hγ₂ hbnd₂ hgrad₂ hhol₂
  have hdtn_bd : ‖weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
      weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2‖ ≤ δ * H1_bd := by
    have h := hdtn_δ hu₁_sm hu₂_sm
    calc _ ≤ δ * Real.sqrt H1_bd * Real.sqrt H1_bd :=
          h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH1_u1) hδ)
            (Real.sqrt_le_sqrt hH1_u2) (Real.sqrt_nonneg _) (by positivity))
      _ = δ * (Real.sqrt H1_bd * Real.sqrt H1_bd) := by ring
      _ = δ * H1_bd := by rw [Real.mul_self_sqrt hH1_nn]
  have hε_bound : 4 * C_max * Real.sqrt ε * Real.sqrt H1_bd ≤ η := by
    have hsq : Real.sqrt ε = η / K_err := Real.sqrt_sq (div_pos hη hK_err_pos).le
    rw [hsq]
    have h1 : 4 * C_max * Real.sqrt H1_bd ≤ K_err := by dsimp only [K_err]; linarith only []
    calc 4 * C_max * (η / K_err) * Real.sqrt H1_bd
        = (4 * C_max * Real.sqrt H1_bd) * (η / K_err) := by ring
      _ ≤ K_err * (η / K_err) := mul_le_mul_of_nonneg_right h1 (div_pos hη hK_err_pos).le
      _ = η := mul_div_cancel₀ η hK_err_pos.ne'
  have hdecomp : distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ =
      (weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
        weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2) -
      (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2) +
      (h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2) -
      (I_cgo - I_h) - P₁ + P₂ -
      (distLiouvilleFourier3D L γ₁_h ζ - distLiouvilleFourier3D L γ₁ ζ) +
      (distLiouvilleFourier3D L γ₂_h ζ - distLiouvilleFourier3D L γ₂ ζ) := by
    rw [hpair1_eq, hpair2_eq]; dsimp only [I_h]; linear_combination -hcl_diff
  rw [hdecomp]
  have htri : ∀ a b c d e f g h : ℂ,
      ‖a - b + c - d - e + f - g + h‖ ≤
        ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ + ‖f‖ + ‖g‖ + ‖h‖ := fun a b c d e f g h => by
    have h1 := norm_add_le (a - b + c - d - e + f - g) h
    have h2 := norm_sub_le (a - b + c - d - e + f) g
    have h3 := norm_add_le (a - b + c - d - e) f
    have h4 := norm_sub_le (a - b + c - d) e
    have h5 := norm_sub_le (a - b + c) d
    have h6 := norm_add_le (a - b) c
    have h7 := norm_sub_le a b
    linarith only [h1, h2, h3, h4, h5, h6, h7]
  refine (htri _ _ _ _ _ _ _ _).trans ?_
  have h1ζ : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by linarith only [sq_nonneg ‖ζ‖]
  have hrem_scaled : 2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) * s ^ (1 - 2 * α) ≤
      2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) * (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) := by
    have hc : 0 ≤ 2 * C_q * (2 * L) ^ 3 * (2 * R0 + R0 ^ 2) := by positivity
    have h1 := mul_le_mul_of_nonneg_left h1ζ hc
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.le _)
  unfold roughDtNRemConst3D
  dsimp only [H1_bd, C_q, R0, β, ξ] at hdtn_bd herr1 herr2 hrem_int hrem_scaled hP1_bd hP2_bd
  dsimp only [H1_bd, C_q, R0, β, ξ, γ₁_h, γ₂_h] at hm1_bd hm2_bd hε_bound ⊢
  linarith only [hdtn_bd, herr1, herr2, hrem_int, hrem_scaled, hP1_bd, hP2_bd,
    hm1_bd, hm2_bd, hε_bound]

end RoughWeakDtNToDistFourier3D

/-! ## Section 4: `C¹` Plancherel Energy Identity, Rough `C^{1,α}` Uniqueness & Log-Stability -/

section RoughCalderonUniquenessAndStability3D

private lemma volume_real_boxSetND_b3 {L : ℝ} (hL : 0 < L) :
    volume.real (boxSetND b3 L) = L ^ 3 := by
  let e := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  have hpre : boxSetND b3 L = e '' boxCube 3 L := by
    ext x; constructor
    · intro hx; refine ⟨fun j => x j, fun j _ => ?_, rfl⟩
      have hxj := hx j
      simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left] using hxj
    · rintro ⟨y, hy, rfl⟩ j
      have hyj := hy j (Set.mem_univ j)
      simpa [b3, boxSetND, boxCube, EuclideanSpace.basisFun_apply,
        EuclideanSpace.inner_single_left, e] using hyj
  rw [Measure.real, hpre, e.image_eq_preimage_symm,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).measure_preimage_emb
      e.symm.measurableEmbedding]
  unfold boxCube
  rw [MeasureTheory.volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp only [Real.volume_Ioc, ENNReal.toReal_pow]
  rw [show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL.le]

private lemma integrableOn_boxSetND_real_3D (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_subset_closedBox3 L)

private lemma setIntegral_real_eq_iterated_box_3D {L : ℝ} (hL : 0 < L)
    (j : Fin 3) {f : R3 → ℝ} (hf : Continuous f) :
    ∫ x in boxSetND b3 L, f x =
      ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) := by
  have hc := integral_boxSetND_eq_iterated b3 hL j (Complex.continuous_ofReal.comp hf)
  have h1 := congrArg Complex.re hc
  change (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)).re =
    (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), ((f (boxPoint b3 j t y) : ℝ) : ℂ)).re at h1
  simp_rw [intervalIntegral.integral_ofReal] at h1
  have hl : (∫ x in boxSetND b3 L, ((f x : ℝ) : ℂ)) =
      ((∫ x in boxSetND b3 L, f x : ℝ) : ℂ) := integral_ofReal
  have hr : (∫ y in boxCube 2 L, ((∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ)) =
      ((∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), f (boxPoint b3 j t y) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hl, hr, Complex.ofReal_re, Complex.ofReal_re] at h1
  exact h1

/-- **Exact 3D `C¹` Box Poincaré Inequality:** for `C¹` real `h` vanishing on all 6 faces of
`∂Q_L`, `∫_{Q_L} h² ≤ (L² / 12) ∫_{Q_L} |∇h|²`. -/
theorem box_poincare_ineq_C1_3D {L : ℝ} (hL : 0 < L) {h : R3 → ℝ} (hh : ContDiff ℝ 1 h)
    (hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      h (boxPoint b3 j (L / 2) y) = 0 ∧ h (boxPoint b3 j (-L / 2) y) = 0) :
    ∫ x in boxSetND b3 L, (h x) ^ 2 ≤
      (L ^ 2 / 12) * ∫ x in boxSetND b3 L, ∑ j : Fin 3, (fderiv ℝ h x (b3 j)) ^ 2 := by
  have haxis : ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, (h x) ^ 2 ≤
        (L ^ 2 / 4) * ∫ x in boxSetND b3 L, (fderiv ℝ h x (b3 j)) ^ 2 := fun j => by
    have hdf_cont : Continuous (fun x => fderiv ℝ h x (b3 j)) :=
      (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hh.continuous_fderiv one_ne_zero)
    have hh2_cont : Continuous (fun x => (h x) ^ 2) := hh.continuous.pow 2
    have hdf2_cont : Continuous (fun x => (fderiv ℝ h x (b3 j)) ^ 2) := hdf_cont.pow 2
    rw [setIntegral_real_eq_iterated_box_3D hL j hh2_cont,
      setIntegral_real_eq_iterated_box_3D hL j hdf2_cont, ← integral_const_mul]
    have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hbp : Continuous (fun p : (Fin 2 → ℝ) × ℝ => boxPoint b3 j p.2 p.1) := by
      have h1 : Continuous (fun p : (Fin 2 → ℝ) × ℝ =>
          j.insertNth (α := fun _ => ℝ) p.2 p.1) := by
        refine continuous_pi fun i => ?_
        refine Fin.succAboveCases j ?_ ?_ i
        · simp only [Fin.insertNth_apply_same]; exact continuous_snd
        · intro k; simp only [Fin.insertNth_apply_succAbove]
          exact (continuous_apply k).comp continuous_fst
      exact b3.repr.symm.continuous.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp h1)
    have hint_lhs : IntegrableOn
        (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), (h (boxPoint b3 j t y)) ^ 2)
        (boxCube 2 L) volume := by
      have hci : Continuous (fun y : Fin 2 → ℝ =>
          ∫ t in (-L / 2)..(L / 2), (h (boxPoint b3 j t y)) ^ 2) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          ((hh.continuous.comp hbp).pow 2) _ _
      exact (hci.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
    have hint_rhs : IntegrableOn
        (fun y : Fin 2 → ℝ =>
          (L ^ 2 / 4) * ∫ t in (-L / 2)..(L / 2), (fderiv ℝ h (boxPoint b3 j t y) (b3 j)) ^ 2)
        (boxCube 2 L) volume := by
      have hci : Continuous (fun y : Fin 2 → ℝ =>
          (L ^ 2 / 4) * ∫ t in (-L / 2)..(L / 2), (fderiv ℝ h (boxPoint b3 j t y) (b3 j)) ^ 2) :=
        continuous_const.mul
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            ((hdf_cont.comp hbp).pow 2) _ _)
      exact (hci.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub
    refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_boxCube 2 L) fun y hy => ?_
    have hbp_c : Continuous (fun t : ℝ => boxPoint b3 j t y) := by
      have hfun : (fun t : ℝ => boxPoint b3 j t y) = fun t => boxPoint b3 j 0 y + t • b3 j :=
        funext fun t => boxPoint_eq_add_smul b3 j t y
      rw [hfun]; fun_prop
    refine intervalIntegral_sq_le_of_vanish hL (hdf_cont.comp hbp_c) ?_
      (hbdry j y hy).2 (hbdry j y hy).1
    intro t _
    exact ((hh.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t
      (hasDerivAt_boxPoint b3 j y t)
  have hsum : ∑ _j : Fin 3, ∫ x in boxSetND b3 L, (h x) ^ 2 ≤
      ∑ j : Fin 3, (L ^ 2 / 4) * ∫ x in boxSetND b3 L, (fderiv ℝ h x (b3 j)) ^ 2 :=
    Finset.sum_le_sum fun j _ => haxis j
  have hint_d : ∀ j : Fin 3,
      IntegrableOn (fun x => (fderiv ℝ h x (b3 j)) ^ 2) (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_real_3D L (((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
      (hh.continuous_fderiv one_ne_zero)).pow 2)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, ← integral_finsetSum _ fun j _ => hint_d j] at hsum
  push_cast at hsum
  linarith

/-- Fourier transform of a directional derivative of a compactly supported `C¹` function:
`𝓕 (dirDeriv b3 k f) ζ = (2π i ⟨b3 k, ζ⟩) * 𝓕 f ζ`. -/
theorem fourier_dirDeriv_eq_mul_of_supp {R L : ℝ} (hL : 0 < L) (hRL : 2 * R < L)
    {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) (hsupp : tsupport f ⊆ Metric.closedBall (0 : R3) R)
    (k : Fin 3) (ζ : R3) :
    𝓕 (dirDeriv b3 k f) ζ = (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * 𝓕 f ζ := by
  let e : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ))
  let M : R3 →L[ℝ] ℂ := (-2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ))
  have he_M : e = fun x => Complex.exp (M x) := funext fun x => by
    dsimp only [e, M]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ x]
  have he_c1 : ContDiff ℝ 1 e := by rw [he_M]; exact Complex.contDiff_exp.comp M.contDiff
  have hde : ∀ x : R3, dirDeriv b3 k e x = (-2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * e x :=
    fun x => by
      have hfd : HasFDerivAt (fun y => Complex.exp (M y)) (Complex.exp (M x) • M) x := by
        have h1 := (Complex.hasDerivAt_exp (M x)).hasFDerivAt.restrictScalars ℝ
        exact (h1.comp x M.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp [mul_comm])
      unfold dirDeriv
      rw [he_M, hfd.fderiv, smul_apply, smul_eq_mul]
      simp only [M, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ (b3 k)]
      ring
  have hf_zero_out : ∀ x, x ∉ boxSetND b3 L → f x = 0 ∧ dirDeriv b3 k f x = 0 := fun x hx => by
    have hnot : x ∉ tsupport f := fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp h))
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    refine ⟨image_eq_zero_of_notMem_tsupport hnot, ?_⟩
    unfold dirDeriv; rw [hev.fderiv_eq]; simp
  have hf_bdry : ∀ (m : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      f (boxPoint b3 m (L / 2) y) = 0 ∧ f (boxPoint b3 m (-L / 2) y) = 0 := fun m y _ => by
    have hloc : ∀ t : ℝ, |t| = L / 2 → f (boxPoint b3 m t y) = 0 := fun t ht => by
      have hnot : boxPoint b3 m t y ∉ tsupport f := fun hx => by
        have hb := hsupp hx
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have hcs : |⟪b3 m, boxPoint b3 m t y⟫| ≤ R := by
          calc |⟪b3 m, boxPoint b3 m t y⟫| ≤ ‖b3 m‖ * ‖boxPoint b3 m t y‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖boxPoint b3 m t y‖ := by rw [b3.orthonormal.1 m, one_mul]
            _ ≤ R := hb
        rw [boxPoint_inner_same, ht] at hcs; linarith
      exact image_eq_zero_of_notMem_tsupport hnot
    exact ⟨hloc (L / 2) (abs_of_pos (by linarith)),
      hloc (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  have hF_eq : ∀ g : R3 → ℂ, (∀ x, x ∉ boxSetND b3 L → g x = 0) →
      𝓕 g ζ = ∫ x in boxSetND b3 L, e x * g x := fun g hg => by
    rw [Real.fourier_eq', ← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, e]
      congr 2; push_cast; ring
    · simp [hx, hg x hx]
  rw [hF_eq (dirDeriv b3 k f) (fun x hx => (hf_zero_out x hx).2),
    hF_eq f (fun x hx => (hf_zero_out x hx).1), box_ibp_C1_3D hL k he_c1 hf hf_bdry]
  have hrew : ∫ x in boxSetND b3 L, dirDeriv b3 k e x * f x =
      (-2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * ∫ x in boxSetND b3 L, e x * f x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hde x]; ring
  rw [hrew]; ring

private lemma plancherel_inner_fourier_3D {f g : R3 → ℂ}
    (hf1 : Integrable f volume) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    Integrable (fun ζ : R3 => conj (𝓕 f ζ) * 𝓕 g ζ) volume ∧
      ∫ ζ : R3, conj (𝓕 f ζ) * 𝓕 g ζ = ∫ x : R3, conj (f x) * g x := by
  let fL : L2R 3 := hf2.toLp f
  let gL : L2R 3 := hg2.toLp g
  have hFf := fourier_ae_eq_L2_Rd hf1 hf2
  have hFg := fourier_ae_eq_L2_Rd hg1 hg2
  have hint : Integrable (fun ζ : R3 => conj (𝓕 f ζ) * 𝓕 g ζ) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (𝓕 fL : L2R 3) (𝓕 gL : L2R 3)).congr ?_
    filter_upwards [hFf, hFg] with ζ h1 h2
    rw [RCLike.inner_apply, mul_comm, ← h1, ← h2]
  refine ⟨hint, ?_⟩
  have h1 : inner ℂ (𝓕 fL : L2R 3) (𝓕 gL : L2R 3) = inner ℂ fL gL :=
    (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map fL gL
  have eL : ∫ ζ : R3, conj (𝓕 f ζ) * 𝓕 g ζ = inner ℂ (𝓕 fL : L2R 3) (𝓕 gL : L2R 3) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hFf, hFg] with ζ h1 h2
    rw [RCLike.inner_apply, mul_comm, ← h1, ← h2]
  have eR : ∫ x : R3, conj (f x) * g x = inner ℂ fL gL := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp, hg2.coeFn_toLp] with x h1 h2
    rw [RCLike.inner_apply, mul_comm, h1, h2]
  rw [eL, eR, h1]

private lemma integrable_and_memLp_of_cont_supp_box {L : ℝ} {f : R3 → ℂ} (hf : Continuous f)
    (hzero : ∀ x, x ∉ boxSetND b3 L → f x = 0) :
    Integrable f volume ∧ MemLp f 2 volume := by
  have heq : f = (boxSetND b3 L).indicator f := funext fun x => by
    by_cases hx : x ∈ boxSetND b3 L
    · simp [hx]
    · simp [hx, hzero x hx]
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (integrableOn_boxSetND_of_continuous b3 L hf).integrable_indicator
      (measurableSet_boxSetND b3 L)
  · rw [heq]
    exact (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
      (memLp_two_μBox3_of_continuous L hf)

private lemma dist_liouville_diff_fourier_decomp {R L c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (ζ : R3) :
    let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
    let σ : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
    let φ : R3 → ℂ := fun x => ((σ x * ℓ x : ℝ) : ℂ)
    let da : Fin 3 → R3 → ℂ := fun k x =>
      ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) : ℝ) : ℂ)
    let da_sq : R3 → ℂ := fun x =>
      ((∑ k : Fin 3, ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 -
        (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2) : ℝ) : ℂ)
    conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ) =
      (∑ k : Fin 3, -(conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (da k) ζ)) +
        conj (𝓕 φ ζ) * 𝓕 da_sq ζ := by
  intro ℓ σ φ da da_sq
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hℓ_c1 : ContDiff ℝ 1 ℓ :=
    contDiff_const.mul ((hγ₁.log fun x => (hγ₁_pos x).ne').sub (hγ₂.log fun x => (hγ₂_pos x).ne'))
  have hσ_c1 : ContDiff ℝ 1 σ := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).ne').comp x
      (hγ₁.mul hγ₂).contDiffAt
  have hφ_c1 : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (hσ_c1.mul hℓ_c1)
  have hφ_supp : tsupport φ ⊆ Metric.closedBall (0 : R3) R := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra hnot
    have h1 : γ₁ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) (fun h => hnot (hsupp₁ h))
    have h2 : γ₂ x - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) (fun h => hnot (hsupp₂ h))
    have h0 : φ x = 0 := by dsimp only [φ, ℓ]; rw [show γ₁ x = 1 by linarith,
      show γ₂ x = 1 by linarith]; simp
    exact hx h0
  have hfd_zero_out : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∀ x, x ∉ boxSetND b3 L → fderiv ℝ γ x = 0 := fun {γ} hsp x hx => by
    have hnot : x ∉ tsupport (fun z => γ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsp h))
    have hev : γ =ᶠ[𝓝 x] Function.const R3 (1 : ℝ) := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
      have h0 : γ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ w - 1) hz
      dsimp only [Function.const]; linarith
    rw [hev.fderiv_eq, fderiv_const]; rfl
  let e : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ⟫ : ℂ))
  have he_c : Continuous e :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have ha_c : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ → (∀ x, 0 < γ x) → ∀ k : Fin 3,
      Continuous (fun x => ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ)) := fun hγ hp k =>
    Complex.continuous_ofReal.comp
      (((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
        (hγ.continuous_fderiv one_ne_zero)).div
        (continuous_const.mul hγ.continuous) fun x => (mul_pos zero_lt_two (hp x)).ne')
  have hF_box : ∀ g : R3 → ℂ, (∀ x, x ∉ boxSetND b3 L → g x = 0) →
      𝓕 g ζ = ∫ x in boxSetND b3 L, g x * e x := fun g hg => by
    rw [Real.fourier_eq', ← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [Set.indicator_of_mem hx, smul_eq_mul, e]
      rw [mul_comm]; congr 2; push_cast; ring
    · simp [hx, hg x hx]
  have hF_da : ∀ k : Fin 3, 𝓕 (da k) ζ =
      (∫ x in boxSetND b3 L, ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) : ℝ) : ℂ) * e x) -
        ∫ x in boxSetND b3 L, ((fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) : ℝ) : ℂ) * e x := fun k => by
    have hi1 : IntegrableOn
        (fun x => ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) : ℝ) : ℂ) * e x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((ha_c hγ₁ hγ₁_pos k).mul he_c)
    have hi2 : IntegrableOn
        (fun x => ((fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) : ℝ) : ℂ) * e x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((ha_c hγ₂ hγ₂_pos k).mul he_c)
    rw [hF_box (da k) (fun x hx => by
      dsimp only [da]; rw [hfd_zero_out hsupp₁ x hx, hfd_zero_out hsupp₂ x hx]; simp),
      ← integral_sub hi1 hi2]
    exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
      dsimp only [da]; push_cast; ring
  have hF_dasq : 𝓕 da_sq ζ =
      (∫ x in boxSetND b3 L,
          ((∑ k : Fin 3, (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 : ℝ) : ℂ) * e x) -
        ∫ x in boxSetND b3 L,
          ((∑ k : Fin 3, (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2 : ℝ) : ℂ) * e x := by
    have hsq_c : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ → (∀ x, 0 < γ x) →
        Continuous (fun x => ((∑ k : Fin 3, (fderiv ℝ γ x (b3 k) / (2 * γ x)) ^ 2 : ℝ) : ℂ)) :=
      fun {γ} hγ hp => by
        have hf : (fun x => ((∑ k : Fin 3, (fderiv ℝ γ x (b3 k) / (2 * γ x)) ^ 2 : ℝ) : ℂ)) =
            fun x => ∑ k : Fin 3, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) ^ 2 :=
          funext fun x => by push_cast; rfl
        rw [hf]; exact continuous_finsetSum _ fun k _ => (ha_c hγ hp k).pow 2
    have hi1 : IntegrableOn
        (fun x => ((∑ k : Fin 3, (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 : ℝ) : ℂ) * e x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((hsq_c hγ₁ hγ₁_pos).mul he_c)
    have hi2 : IntegrableOn
        (fun x => ((∑ k : Fin 3, (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2 : ℝ) : ℂ) * e x)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((hsq_c hγ₂ hγ₂_pos).mul he_c)
    rw [hF_box da_sq (fun x hx => by
      dsimp only [da_sq]; rw [hfd_zero_out hsupp₁ x hx, hfd_zero_out hsupp₂ x hx]; simp),
      ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    dsimp only [da_sq]
    rw [Finset.sum_sub_distrib]; push_cast; ring
  have hD_diff : distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ =
      (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * 𝓕 (da k) ζ) + 𝓕 da_sq ζ := by
    unfold distLiouvilleFourier3D
    rw [hF_dasq]
    have hsum : (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) * 𝓕 (da k) ζ) =
        (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) : ℝ) : ℂ) * e x) -
        (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) : ℝ) : ℂ) * e x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by rw [hF_da k, mul_sub]
    rw [hsum]; dsimp only [e]; ring
  rw [hD_diff, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [fourier_dirDeriv_eq_mul_of_supp hL hRL hφ_c1 hφ_supp k ζ, map_mul]
  have hconj_c : conj (2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) =
      -(2 * Real.pi * Complex.I * (⟪b3 k, ζ⟫ : ℂ)) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  rw [hconj_c]; ring

/-- **`C¹` Distributional Plancherel Energy Identity (ZERO Second Derivatives on `γ₁, γ₂`!):**
For any positive `C¹` conductivities `γ₁, γ₂` with `γ_j = 1` outside `closedBall 0 R` (`2 R < L`),
setting `ℓ = (1/2) (log γ₁ - log γ₂)`, `σ = √(γ₁ γ₂)`, and `φ = (σ ℓ : ℂ)`:
1. `ζ ↦ conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)` is
   integrable on `ℝ³`, and
2. `∫_{ℝ³} conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ) dζ =
   - ∫_{Q_L} √(γ₁ γ₂) |∇ℓ|² dx`. -/
theorem dist_liouville_plancherel_energy_identity_C1 {R L c_min C_max : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) :
    let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
    let σ : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
    let φ : R3 → ℂ := fun x => ((σ x * ℓ x : ℝ) : ℂ)
    Integrable (fun ζ : R3 => conj (𝓕 φ ζ) *
      (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)) volume ∧
    ∫ ζ : R3, conj (𝓕 φ ζ) *
        (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ) =
      -((∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 : ℝ) : ℂ) := by
  intro ℓ σ φ
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hℓ_c1 : ContDiff ℝ 1 ℓ :=
    contDiff_const.mul ((hγ₁.log fun x => (hγ₁_pos x).ne').sub (hγ₂.log fun x => (hγ₂_pos x).ne'))
  have hσ_c1 : ContDiff ℝ 1 σ := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).ne').comp x
      (hγ₁.mul hγ₂).contDiffAt
  have hφ_c1 : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (hσ_c1.mul hℓ_c1)
  let da : Fin 3 → R3 → ℂ := fun k x =>
    ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) : ℝ) : ℂ)
  let da_sq : R3 → ℂ := fun x =>
    ((∑ k : Fin 3, ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 -
      (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2) : ℝ) : ℂ)
  have hfd_zero_out : ∀ {γ : R3 → ℝ}, tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∀ x, x ∉ boxSetND b3 L → fderiv ℝ γ x = 0 := fun {γ} hsp x hx => by
    have hnot : x ∉ tsupport (fun z => γ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsp h))
    have hev : γ =ᶠ[𝓝 x] Function.const R3 (1 : ℝ) := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
      have h0 : γ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ w - 1) hz
      dsimp only [Function.const]; linarith
    rw [hev.fderiv_eq, fderiv_const]; rfl
  have hφ_zero_out : ∀ x, x ∉ boxSetND b3 L → φ x = 0 ∧ ∀ k, dirDeriv b3 k φ x = 0 := fun x hx => by
    have h1 : x ∉ tsupport (fun z => γ₁ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₁ h))
    have h2 : x ∉ tsupport (fun z => γ₂ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₂ h))
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1,
        (isClosed_tsupport _).isOpen_compl.mem_nhds h2] with z hz1 hz2
      have e1 : γ₁ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) hz1
      have e2 : γ₂ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) hz2
      dsimp only [φ, ℓ]; rw [show γ₁ z = 1 by linarith, show γ₂ z = 1 by linarith]; simp
    refine ⟨hev.self_of_nhds, fun k => ?_⟩
    unfold dirDeriv; rw [hev.fderiv_eq]; simp
  have ha_c : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ → (∀ x, 0 < γ x) → ∀ k : Fin 3,
      Continuous (fun x => ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ)) := fun hγ hp k =>
    Complex.continuous_ofReal.comp
      (((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
        (hγ.continuous_fderiv one_ne_zero)).div
        (continuous_const.mul hγ.continuous) fun x => (mul_pos zero_lt_two (hp x)).ne')
  have hda_c : ∀ k : Fin 3, Continuous (da k) := fun k => by
    have hf : da k = fun x => ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) : ℝ) : ℂ) -
        ((fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) : ℝ) : ℂ) := funext fun x => by
      dsimp only [da]; push_cast; rfl
    rw [hf]; exact (ha_c hγ₁ hγ₁_pos k).sub (ha_c hγ₂ hγ₂_pos k)
  have hdasq_c : Continuous da_sq := by
    have hf : da_sq = fun x => ∑ k : Fin 3, (((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) : ℝ) : ℂ) ^ 2 -
        ((fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) : ℝ) : ℂ) ^ 2) := funext fun x => by
      dsimp only [da_sq]; push_cast; rfl
    rw [hf]
    exact continuous_finsetSum _ fun k _ => ((ha_c hγ₁ hγ₁_pos k).pow 2).sub
      ((ha_c hγ₂ hγ₂_pos k).pow 2)
  have hφ_im := integrable_and_memLp_of_cont_supp_box hφ_c1.continuous
    (fun x hx => (hφ_zero_out x hx).1)
  have hdφ_im : ∀ k : Fin 3,
      Integrable (dirDeriv b3 k φ) volume ∧ MemLp (dirDeriv b3 k φ) 2 volume :=
    fun k => integrable_and_memLp_of_cont_supp_box
      ((ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp (hφ_c1.continuous_fderiv one_ne_zero))
      (fun x hx => (hφ_zero_out x hx).2 k)
  have hda_im : ∀ k : Fin 3, Integrable (da k) volume ∧ MemLp (da k) 2 volume := fun k =>
    integrable_and_memLp_of_cont_supp_box (hda_c k) (fun x hx => by
      dsimp only [da]; rw [hfd_zero_out hsupp₁ x hx, hfd_zero_out hsupp₂ x hx]; simp)
  have hdasq_im := integrable_and_memLp_of_cont_supp_box hdasq_c (fun x hx => by
    dsimp only [da_sq]; rw [hfd_zero_out hsupp₁ x hx, hfd_zero_out hsupp₂ x hx]; simp)
  have hp_k : ∀ k : Fin 3, Integrable (fun ζ => -(conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (da k) ζ))
      volume ∧ ∫ ζ, -(conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (da k) ζ) =
        -∫ x in boxSetND b3 L, conj (dirDeriv b3 k φ x) * da k x := fun k => by
    obtain ⟨hi, heq⟩ := plancherel_inner_fourier_3D
      (hdφ_im k).1 (hdφ_im k).2 (hda_im k).1 (hda_im k).2
    refine ⟨hi.neg, ?_⟩
    rw [integral_neg, heq]
    congr 1
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L
    · simp [hx]
    · simp [hx, (hφ_zero_out x hx).2 k]
  obtain ⟨hi_sq, heq_sq⟩ := plancherel_inner_fourier_3D hφ_im.1 hφ_im.2 hdasq_im.1 hdasq_im.2
  have heq_sq_box : ∫ ζ : R3, conj (𝓕 φ ζ) * 𝓕 da_sq ζ =
      ∫ x in boxSetND b3 L, conj (φ x) * da_sq x := by
    rw [heq_sq, ← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L
    · simp [hx]
    · simp [hx, (hφ_zero_out x hx).1]
  have hdecomp : (fun ζ : R3 => conj (𝓕 φ ζ) *
        (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)) =
      fun ζ => (∑ k : Fin 3, -(conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (da k) ζ)) +
        conj (𝓕 φ ζ) * 𝓕 da_sq ζ := funext fun ζ =>
    dist_liouville_diff_fourier_decomp hL hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ ζ
  have hi_sum : Integrable (fun ζ : R3 =>
      ∑ k : Fin 3, -(conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (da k) ζ)) volume :=
    integrable_finsetSum Finset.univ fun k _ => (hp_k k).1
  refine ⟨by rw [hdecomp]; exact hi_sum.add hi_sq, ?_⟩
  rw [hdecomp, integral_add hi_sum hi_sq, integral_finsetSum _ fun k _ => (hp_k k).1, heq_sq_box]
  have hsum_box : (∑ k : Fin 3, ∫ ζ, -(conj (𝓕 (dirDeriv b3 k φ) ζ) * 𝓕 (da k) ζ)) =
      ∫ x in boxSetND b3 L, ∑ k : Fin 3, -(conj (dirDeriv b3 k φ x) * da k x) := by
    have hib : ∀ k : Fin 3, IntegrableOn (fun x => -(conj (dirDeriv b3 k φ x) * da k x))
        (boxSetND b3 L) volume := fun k =>
      (integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_conj.comp
        ((ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
          (hφ_c1.continuous_fderiv one_ne_zero))).mul (hda_c k))).neg
    rw [integral_finsetSum _ fun k _ => hib k]
    refine Finset.sum_congr rfl fun k _ => by rw [(hp_k k).2, integral_neg]
  rw [hsum_box]
  have hib1 : IntegrableOn (fun x => ∑ k : Fin 3, -(conj (dirDeriv b3 k φ x) * da k x))
      (boxSetND b3 L) volume :=
    integrable_finsetSum Finset.univ fun k _ =>
      (integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_conj.comp
        ((ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
          (hφ_c1.continuous_fderiv one_ne_zero))).mul (hda_c k))).neg
  have hib2 : IntegrableOn (fun x => conj (φ x) * da_sq x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_conj.comp hφ_c1.continuous).mul
      hdasq_c)
  have hr : ((∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 : ℝ) : ℂ) =
      ∫ x in boxSetND b3 L, ((σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 : ℝ) : ℂ) :=
    integral_ofReal.symm
  rw [← integral_add hib1 hib2, hr, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  have hd_ident : ∀ k : Fin 3,
      fderiv ℝ ℓ x (b3 k) = fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) ∧
      dirDeriv b3 k φ x = ((σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) +
        fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) * ℓ x +
        σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) : ℝ) : ℂ) :=
    fun k => by
      have hl : HasDerivAt (fun t : ℝ => x + t • b3 k) (b3 k) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 k)).const_add x
      have hdγ₁ : HasDerivAt (fun t : ℝ => γ₁ (x + t • b3 k)) (fderiv ℝ γ₁ x (b3 k)) 0 := by
        have hc : HasFDerivAt γ₁ (fderiv ℝ γ₁ x) (x + (0 : ℝ) • b3 k) := by
          rw [zero_smul, add_zero]; exact (hγ₁.differentiable one_ne_zero x).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have hdγ₂ : HasDerivAt (fun t : ℝ => γ₂ (x + t • b3 k)) (fderiv ℝ γ₂ x (b3 k)) 0 := by
        have hc : HasFDerivAt γ₂ (fderiv ℝ γ₂ x) (x + (0 : ℝ) • b3 k) := by
          rw [zero_smul, add_zero]; exact (hγ₂.differentiable one_ne_zero x).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have hdℓ_a : HasDerivAt (fun t : ℝ => ℓ (x + t • b3 k)) (fderiv ℝ ℓ x (b3 k)) 0 := by
        have hc : HasFDerivAt ℓ (fderiv ℝ ℓ x) (x + (0 : ℝ) • b3 k) := by
          rw [zero_smul, add_zero]; exact (hℓ_c1.differentiable one_ne_zero x).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have hdℓ_b : HasDerivAt (fun t : ℝ => ℓ (x + t • b3 k))
          (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => Real.log (γ₁ (x + t • b3 k)))
            (fderiv ℝ γ₁ x (b3 k) / γ₁ x) 0 := by
          have hne : γ₁ (x + (0 : ℝ) • b3 k) ≠ 0 := by
            rw [zero_smul, add_zero]; exact (hγ₁_pos x).ne'
          simpa only [zero_smul, add_zero] using hdγ₁.log hne
        have h2 : HasDerivAt (fun t : ℝ => Real.log (γ₂ (x + t • b3 k)))
            (fderiv ℝ γ₂ x (b3 k) / γ₂ x) 0 := by
          have hne : γ₂ (x + (0 : ℝ) • b3 k) ≠ 0 := by
            rw [zero_smul, add_zero]; exact (hγ₂_pos x).ne'
          simpa only [zero_smul, add_zero] using hdγ₂.log hne
        exact ((h1.sub h2).const_mul (1 / 2)).congr_deriv (by
          field_simp [(hγ₁_pos x).ne', (hγ₂_pos x).ne'])
      have hℓ_eq := hdℓ_a.unique hdℓ_b
      have hdσ : HasDerivAt (fun t : ℝ => σ (x + t • b3 k))
          (σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x))) 0 := by
        have hmul : HasDerivAt (fun t : ℝ => γ₁ (x + t • b3 k) * γ₂ (x + t • b3 k))
            (fderiv ℝ γ₁ x (b3 k) * γ₂ x + γ₁ x * fderiv ℝ γ₂ x (b3 k)) 0 := by
          simpa only [zero_smul, add_zero] using hdγ₁.fun_mul hdγ₂
        have hsq := Real.hasDerivAt_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).ne'
        have h0 : γ₁ (x + (0 : ℝ) • b3 k) * γ₂ (x + (0 : ℝ) • b3 k) = γ₁ x * γ₂ x := by
          rw [zero_smul, add_zero]
        have hcomp : HasDerivAt (fun t : ℝ => Real.sqrt (γ₁ (x + t • b3 k) * γ₂ (x + t • b3 k)))
            ((1 / (2 * Real.sqrt (γ₁ x * γ₂ x))) *
              (fderiv ℝ γ₁ x (b3 k) * γ₂ x + γ₁ x * fderiv ℝ γ₂ x (b3 k))) 0 := by
          have hsq' : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (γ₁ x * γ₂ x)))
              (γ₁ (x + (0 : ℝ) • b3 k) * γ₂ (x + (0 : ℝ) • b3 k)) := by rw [h0]; exact hsq
          exact hsq'.comp 0 hmul
        refine hcomp.congr_deriv ?_
        have hσ_pos : 0 < σ x := Real.sqrt_pos.mpr (mul_pos (hγ₁_pos x) (hγ₂_pos x))
        have hσ2 : σ x ^ 2 = γ₁ x * γ₂ x := Real.sq_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).le
        dsimp only [σ] at hσ_pos hσ2 ⊢
        field_simp [hσ_pos.ne', (hγ₁_pos x).ne', (hγ₂_pos x).ne']
        rw [hσ2]
      have hdφ_a : HasDerivAt (fun t : ℝ => φ (x + t • b3 k)) (dirDeriv b3 k φ x) 0 := by
        have hc : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • b3 k) := by
          rw [zero_smul, add_zero]; exact (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
        exact hc.comp_hasDerivAt 0 hl
      have hdφ_b : HasDerivAt (fun t : ℝ => φ (x + t • b3 k))
          (((σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) * ℓ x +
            σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) -
              fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) : ℝ) : ℂ)) 0 := by
        have hp : HasDerivAt (fun t : ℝ => σ (x + t • b3 k) * ℓ (x + t • b3 k))
            (σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) * ℓ x +
              σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x))) 0 := by
          simpa only [zero_smul, add_zero] using hdσ.fun_mul hdℓ_b
        exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp
      exact ⟨hℓ_eq, hdφ_a.unique hdφ_b⟩
  have hterm : ∀ k : Fin 3, -(conj (dirDeriv b3 k φ x) * da k x) +
      conj (φ x) * (((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 -
        (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2 : ℝ) : ℂ) =
      -((σ x * (fderiv ℝ ℓ x (b3 k)) ^ 2 : ℝ) : ℂ) := fun k => by
    obtain ⟨hℓk, hdφk⟩ := hd_ident k
    rw [hℓk, hdφk]
    dsimp only [φ, da]
    simp only [Complex.conj_ofReal]
    push_cast; ring
  have hdasq_split : conj (φ x) * da_sq x =
      ∑ k : Fin 3, conj (φ x) * (((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 -
        (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2 : ℝ) : ℂ) := by
    dsimp only [da_sq]; rw [Complex.ofReal_sum, Finset.mul_sum]
  rw [hdasq_split, ← Finset.sum_add_distrib]
  simp_rw [hterm]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => by push_cast; ring

/-- **End-to-End Rough `C^{1,α}` 3D Calderón Uniqueness Directly from Weak `H¹(Q_L)` Conormal DtN
Data (`1 / 2 < α ≤ 1`, ZERO Second Derivatives, ZERO `hdata` Assumption, ZERO `C²` Solver
Assumption):**
If two `C^{1,α}` conductivities `γ₁, γ₂ : ℝ³ → ℝ` (`1/2 < α ≤ 1`) agree with `1` outside
`X ⊆ closedBall 0 R` (`2 R < L`), satisfy `c_min ≤ γ_j ≤ C_max`, and have equal weak `H¹(Q_L)`
conormal Dirichlet-to-Neumann pairings (`HasEqualWeakH1AnisoDtN`), then **`γ₁ = γ₂` everywhere on
`ℝ³`**! -/
theorem rough_c1_alpha_calderon_uniqueness_3D_H1 {X : Set R3}
    {R L c_min C_max L₁ α : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hL₁ : 0 ≤ L₁)
    (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hhol₁ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn : HasEqualWeakH1AnisoDtN (by linarith : 0 < L) hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ := by
  have hL : 0 < L := by linarith
  have hα : 0 < α := by linarith
  have hsupp₁' : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R := hsupp₁.trans hXsub
  have hsupp₂' : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R := hsupp₂.trans hXsub
  -- Global gradient bound M₁ from compactness of closedBox3 L + support inside closedBall 0 R
  have hgrad_glob : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ →
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M := fun {γ} hγ hsp => by
    obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
      (hγ.continuous_fderiv one_ne_zero).norm.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun z => ?_⟩
    by_cases hz : z ∈ closedBox3 L
    · have h := hB z hz
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
      exact h.trans (le_max_left _ _)
    · have hnot : z ∉ tsupport (fun w => γ w - 1) := fun h =>
        hz (boxSetND_subset_closedBox3 L (closedBall_subset_boxSetND hRL b3 (hsp h)))
      have hev : γ =ᶠ[𝓝 z] Function.const R3 (1 : ℝ) := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with w hw
        have h0 : γ w - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun u => γ u - 1) hw
        dsimp only [Function.const]; linarith
      rw [hev.fderiv_eq, fderiv_const, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  obtain ⟨M1a, hM1a, hgr1⟩ := hgrad_glob hγ₁ hsupp₁'
  obtain ⟨M1b, hM1b, hgr2⟩ := hgrad_glob hγ₂ hsupp₂'
  set M₁ : ℝ := max M1a M1b
  have hM₁ : 0 ≤ M₁ := hM1a.trans (le_max_left _ _)
  have hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁ := fun z => (hgr1 z).trans (le_max_left _ _)
  have hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁ := fun z => (hgr2 z).trans (le_max_right _ _)
  have hD_eq : ∀ ζ : R3, distLiouvilleFourier3D L γ₁ ζ = distLiouvilleFourier3D L γ₂ ζ := by
    intro ζ
    by_contra hne
    set N₀ : ℝ := ‖distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ‖
    have hN₀ : 0 < N₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    set C_c : ℝ := roughCgoContrConst3D L c_min M₁ L₁ α
    have hCc_nn : 0 ≤ C_c := roughCgoContrConst3D_nonneg hc_min hM₁ hL₁
    set C_r : ℝ := roughDtNRemConst3D L c_min M₁ L₁ α
    set A_r : ℝ := 2 * C_r * (1 + ‖ζ‖ ^ 2) / N₀
    have hCr_nn : 0 ≤ C_r := roughDtNRemConst3D_nonneg hL hc_min hM₁ hL₁
    have hAr_nn : 0 ≤ A_r := by positivity
    set s : ℝ := max (max 1 (Real.pi * ‖ζ‖))
      (max (4 * Real.sqrt 3 / (L - 2 * R))
        (max ((2 * C_c) ^ (1 / α)) (A_r ^ (1 / (2 * α - 1)))))
    have hs1 : 1 ≤ s := (le_max_left _ _).trans (le_max_left _ _)
    have hs : 0 < s := by linarith
    have hζs : Real.pi * ‖ζ‖ ≤ s := (le_max_right _ _).trans (le_max_left _ _)
    have hRh : R + Real.sqrt 3 * s⁻¹ < L / 2 := by
      have h1 : 4 * Real.sqrt 3 / (L - 2 * R) ≤ s := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : 4 * Real.sqrt 3 ≤ s * (L - 2 * R) := (div_le_iff₀ (by linarith)).mp h1
      have h3 : Real.sqrt 3 * s⁻¹ ≤ (L - 2 * R) / 4 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hs (by norm_num : (0 : ℝ) < 4)]; linarith
      linarith
    have hcontr : C_c * s ^ (-α) ≤ 1 / 2 := by
      by_cases hC0 : C_c = 0
      · rw [hC0, zero_mul]; norm_num
      · have h2c : 0 ≤ 2 * C_c := mul_nonneg zero_le_two hCc_nn
        have h1 : (2 * C_c) ^ (1 / α) ≤ s :=
          ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have h2 : 2 * C_c ≤ s ^ α := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg h2c _) h1 hα.le
          rw [← Real.rpow_mul h2c, one_div_mul_cancel hα.ne', Real.rpow_one] at this
          exact this
        rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hs α)]
        linarith
    have hbd := rough_weak_dtn_to_dist_fourier_3D hR hXsub hRL hc_min hM₁ hL₁ hα_lo hα_hi le_rfl
      hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hhol₁ hhol₂
      (fun hg₁ hg₂ => by
        rw [weakIsoDtNPairingC_eq_of_hasEqualWeakH1 hL hc_min hγ₁.continuous hγ₂.continuous
          hbnd₁ hbnd₂ hdtn hg₁ hg₂, sub_self, norm_zero, zero_mul, zero_mul])
      ζ hs1 hζs hRh hcontr
    simp only [zero_mul, zero_add] at hbd
    have hsmall : C_r * (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) ≤ N₀ / 2 := by
      by_cases hCr0 : C_r = 0
      · rw [hCr0, zero_mul, zero_mul]; linarith
      · have h2α : 0 < 2 * α - 1 := by linarith
        have h1 : A_r ^ (1 / (2 * α - 1)) ≤ s :=
          ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
        have h2 : A_r ≤ s ^ (2 * α - 1) := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg hAr_nn _) h1 h2α.le
          rw [← Real.rpow_mul hAr_nn, one_div_mul_cancel h2α.ne', Real.rpow_one] at this
          exact this
        have hsp : s ^ (1 - 2 * α) = (s ^ (2 * α - 1))⁻¹ := by
          rw [← Real.rpow_neg hs.le]; congr 1; ring
        rw [hsp, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hs _)]
        have hmul := mul_le_mul_of_nonneg_left h2 (show 0 ≤ N₀ / 2 by linarith)
        have hsimp : (N₀ / 2) * A_r = C_r * (1 + ‖ζ‖ ^ 2) := by
          dsimp only [A_r]; field_simp [hN₀.ne']
        linarith
    linarith
  let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
  let σ : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hℓ_c1 : ContDiff ℝ 1 ℓ :=
    contDiff_const.mul ((hγ₁.log fun x => (hγ₁_pos x).ne').sub (hγ₂.log fun x => (hγ₂_pos x).ne'))
  have hσ_c : Continuous σ := (hγ₁.continuous.mul hγ₂.continuous).sqrt
  have hpl := (dist_liouville_plancherel_energy_identity_C1 hL hRL hc_min hγ₁ hγ₂ hsupp₁' hsupp₂'
    hbnd₁ hbnd₂).2
  have hzero_L : ∫ ζ : R3, conj (𝓕 (fun x => ((σ x * ℓ x : ℝ) : ℂ)) ζ) *
      (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun ζ => by
      dsimp only [Pi.zero_apply]; rw [hD_eq ζ, sub_self, mul_zero])
  rw [hzero_L] at hpl
  have hE_zero : ∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 = 0 := by
    have := congrArg Complex.re hpl
    simp only [Complex.zero_re, Complex.neg_re, Complex.ofReal_re] at this
    linarith
  have hgrad_zero : ∫ x in boxSetND b3 L, ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 = 0 := by
    have hc_le_σ : ∀ x : R3, c_min ≤ σ x := fun x => by
      dsimp only [σ]
      rw [Real.le_sqrt hc_min.le (mul_pos (hγ₁_pos x) (hγ₂_pos x)).le]
      nlinarith [(hbnd₁ x).1, (hbnd₂ x).1]
    have hgrad_c : Continuous (fun x => ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2) :=
      continuous_finsetSum _ fun k _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
          (hℓ_c1.continuous_fderiv one_ne_zero)).pow 2
    have hnn : 0 ≤ ∫ x in boxSetND b3 L, ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ =>
        Finset.sum_nonneg fun k _ => sq_nonneg _
    have hle : c_min * ∫ x in boxSetND b3 L, ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 ≤ 0 := by
      rw [← integral_const_mul, ← hE_zero]
      exact setIntegral_mono_on (integrableOn_boxSetND_real_3D L (continuous_const.mul hgrad_c))
        (integrableOn_boxSetND_real_3D L (hσ_c.mul hgrad_c)) (measurableSet_boxSetND b3 L)
        fun x _ => mul_le_mul_of_nonneg_right (hc_le_σ x)
          (Finset.sum_nonneg fun k _ => sq_nonneg _)
    nlinarith
  have hℓ_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ℓ (boxPoint b3 j (L / 2) y) = 0 ∧ ℓ (boxPoint b3 j (-L / 2) y) = 0 := fun j y _ => by
    have hloc : ∀ t : ℝ, |t| = L / 2 → ℓ (boxPoint b3 j t y) = 0 := fun t ht => by
      have hnot : boxPoint b3 j t y ∉ Metric.closedBall (0 : R3) R := fun hb => by
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have hcs : |⟪b3 j, boxPoint b3 j t y⟫| ≤ R := by
          calc |⟪b3 j, boxPoint b3 j t y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j t y‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖boxPoint b3 j t y‖ := by rw [b3.orthonormal.1 j, one_mul]
            _ ≤ R := hb
        rw [boxPoint_inner_same, ht] at hcs; linarith
      have e1 : γ₁ (boxPoint b3 j t y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) (fun h => hnot (hsupp₁' h))
      have e2 : γ₂ (boxPoint b3 j t y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) (fun h => hnot (hsupp₂' h))
      dsimp only [ℓ]; rw [show γ₁ (boxPoint b3 j t y) = 1 by linarith,
        show γ₂ (boxPoint b3 j t y) = 1 by linarith]; simp
    exact ⟨hloc (L / 2) (abs_of_pos (by linarith)),
      hloc (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  have hℓ2_box : ∫ x in boxSetND b3 L, (ℓ x) ^ 2 = 0 := by
    have hp := box_poincare_ineq_C1_3D hL hℓ_c1 hℓ_bdry
    rw [hgrad_zero, mul_zero] at hp
    exact le_antisymm hp (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _)
  have hℓ_out : ∀ x, x ∉ boxSetND b3 L → ℓ x = 0 := fun x hx => by
    have e1 : γ₁ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) fun h =>
      hx (closedBall_subset_boxSetND hRL b3 (hsupp₁' h))
    have e2 : γ₂ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) fun h =>
      hx (closedBall_subset_boxSetND hRL b3 (hsupp₂' h))
    dsimp only [ℓ]; rw [show γ₁ x = 1 by linarith, show γ₂ x = 1 by linarith]; simp
  have hℓ2_all : ∫ x : R3, (ℓ x) ^ 2 = 0 := by
    rw [← hℓ2_box, ← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ boxSetND b3 L
    · simp [hx]
    · simp [hx, hℓ_out x hx]
  have hℓ2_int : Integrable (fun x : R3 => (ℓ x) ^ 2) volume := by
    have heq : (fun x : R3 => (ℓ x) ^ 2) = (boxSetND b3 L).indicator (fun x => (ℓ x) ^ 2) :=
      funext fun x => by
        by_cases hx : x ∈ boxSetND b3 L
        · simp [hx]
        · simp [hx, hℓ_out x hx]
    rw [heq]
    exact (integrableOn_boxSetND_real_3D L (hℓ_c1.continuous.pow 2)).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hae : (fun x : R3 => (ℓ x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hℓ2_int).mp hℓ2_all
  have hℓ2_eq : (fun x : R3 => (ℓ x) ^ 2) = 0 :=
    (hℓ_c1.continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  funext x
  have hx0 : (ℓ x) ^ 2 = 0 := congrFun hℓ2_eq x
  have hℓx : ℓ x = 0 := sq_eq_zero_iff.mp hx0
  have hlog : Real.log (γ₁ x) = Real.log (γ₂ x) := by dsimp only [ℓ] at hℓx; linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (hγ₁_pos x)) (Set.mem_Ioi.mpr (hγ₂_pos x)) hlog

private lemma abs_sub_le_mul_abs_log_sub {a b C_max : ℝ} (ha : 0 < a) (hb : 0 < b)
    (haC : a ≤ C_max) (hbC : b ≤ C_max) :
    |a - b| ≤ C_max * |Real.log a - Real.log b| := by
  have h1 : ∀ {u v : ℝ}, 0 < v → v ≤ u → u ≤ C_max →
      u - v ≤ C_max * (Real.log u - Real.log v) := fun {u v} hv hvu huC => by
    have hu : 0 < u := lt_of_lt_of_le hv hvu
    have hl := Real.log_le_sub_one_of_pos (div_pos hv hu)
    rw [Real.log_div hv.ne' hu.ne'] at hl
    have h2 : 1 - v / u ≤ Real.log u - Real.log v := by linarith
    have h3 : u - v ≤ u * (Real.log u - Real.log v) := by
      have hm := mul_le_mul_of_nonneg_left h2 hu.le
      have hsimp : u * (1 - v / u) = u - v := by field_simp [hu.ne']
      linarith
    exact h3.trans (mul_le_mul_of_nonneg_right huC (by linarith [Real.log_le_log hv hvu]))
  rcases le_total b a with hba | hab
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Real.log_le_log hb hba])]
    exact h1 hb hba haC
  · rw [abs_sub_comm a b, abs_sub_comm (Real.log a) (Real.log b),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [Real.log_le_log ha hab])]
    exact h1 ha hab hbC

private lemma integral_mul_le_sqrt_mul_sqrt_of_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} (_hf0 : ∀ x, 0 ≤ f x) (_hg0 : ∀ x, 0 ≤ g x)
    (hf2 : Integrable (fun x => f x ^ 2) μ) (hg2 : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  set A := Real.sqrt (∫ x, f x ^ 2 ∂μ)
  set B := Real.sqrt (∫ x, g x ^ 2 ∂μ)
  have hI1_nn : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (f x)
  have hI2_nn : 0 ≤ ∫ x, g x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg (g x)
  by_cases hA : A = 0
  · have hI0 : ∫ x, f x ^ 2 ∂μ = 0 := (Real.sqrt_eq_zero hI1_nn).mp hA
    have hae : (fun x => f x ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hf2).mp hI0
    have hfg0 : (fun x => f x * g x) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hae] with x hx
      have : f x = 0 := sq_eq_zero_iff.mp hx
      simp [this]
    rw [integral_congr_ae hfg0, integral_zero, hA, zero_mul]
  · by_cases hB : B = 0
    · have hI0 : ∫ x, g x ^ 2 ∂μ = 0 := (Real.sqrt_eq_zero hI2_nn).mp hB
      have hae : (fun x => g x ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hg2).mp hI0
      have hfg0 : (fun x => f x * g x) =ᵐ[μ] fun _ => (0 : ℝ) := by
        filter_upwards [hae] with x hx
        have : g x = 0 := sq_eq_zero_iff.mp hx
        simp [this]
      rw [integral_congr_ae hfg0, integral_zero, hB, mul_zero]
    · have hAp : 0 < A := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hA)
      have hBp : 0 < B := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hB)
      have hpt : ∀ x, f x * g x ≤ (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2 := fun x => by
        have hsq : 0 ≤ (B * f x - A * g x) ^ 2 := sq_nonneg _
        have h1 : 2 * A * B * (f x * g x) ≤ B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2 := by nlinarith
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr (by positivity : 0 < 2 * A * B)).le
        have hL : (2 * A * B)⁻¹ * (2 * A * B * (f x * g x)) = f x * g x := by
          field_simp [hAp.ne', hBp.ne']
        have hR : (2 * A * B)⁻¹ * (B ^ 2 * f x ^ 2 + A ^ 2 * g x ^ 2) =
            (B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2 := by
          field_simp [hAp.ne', hBp.ne']
        linarith
      have hA2 : A ^ 2 = ∫ x, f x ^ 2 ∂μ := Real.sq_sqrt hI1_nn
      have hB2 : B ^ 2 = ∫ x, g x ^ 2 ∂μ := Real.sq_sqrt hI2_nn
      calc ∫ x, f x * g x ∂μ
          ≤ ∫ x, ((B / (2 * A)) * f x ^ 2 + (A / (2 * B)) * g x ^ 2) ∂μ :=
            integral_mono hfg ((hf2.const_mul _).add (hg2.const_mul _)) hpt
        _ = (B / (2 * A)) * (∫ x, f x ^ 2 ∂μ) + (A / (2 * B)) * (∫ x, g x ^ 2 ∂μ) := by
            rw [integral_add (hf2.const_mul _) (hg2.const_mul _), integral_const_mul,
              integral_const_mul]
        _ = (B / (2 * A)) * A ^ 2 + (A / (2 * B)) * B ^ 2 := by rw [← hA2, ← hB2]
        _ = A * B := by field_simp [hAp.ne', hBp.ne']; ring

private lemma mollify3D_eq_zero_outside {r R : ℝ} (hr : 0 < r) {g : R3 → ℝ}
    (hsupp : tsupport g ⊆ Metric.closedBall (0 : R3) R) {x : R3} (hx : R + Real.sqrt 3 * r < ‖x‖) :
    mollify3D r g x = 0 := by
  unfold mollify3D
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.zero_apply]
  by_cases hy : Real.sqrt 3 * r < ‖y‖
  · rw [polyMollifier3D_eq_zero_of_norm_gt hr hy, zero_mul]
  · push Not at hy
    have hgt : R < ‖x - y‖ := by
      have h1 : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
        calc ‖x‖ = ‖(x - y) + y‖ := by abel_nf
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      linarith
    have hnot : x - y ∉ tsupport g := fun h => by
      have hb := hsupp h; rw [Metric.mem_closedBall, dist_zero_right] at hb; linarith
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]

/-- **Self-Contained High-Frequency `L²` Fourier Tail Bound for Compactly Supported `C^{0,α}`
Functions (ZERO Extra `H^α` Sobolev Hypothesis!):**
For any continuous `g : ℝ³ → ℝ` supported in `closedBall 0 R` (`2 R < L`) with `|g| ≤ M_g` and
`|g x - g y| ≤ L_g ‖x - y‖^α` (`0 < α ≤ 1`), and any `ρ ≥ 1`:
`√(∫_{‖ζ‖ > ρ} ‖𝓕 g ζ‖² dζ) ≤ 2 (1 + 35 √3 / (32 π)) (L + 4)^{3/2} L_g (√3)^α ρ^{-α}`. -/
theorem fourier_tail_holder_bound_3D {R L M_g L_g α ρ : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hMg : 0 ≤ M_g) (hLg : 0 ≤ L_g)
    (hα : 0 < α) (hρ1 : 1 ≤ ρ) {g : R3 → ℝ} (hg : Continuous g)
    (hsupp : tsupport g ⊆ Metric.closedBall (0 : R3) R)
    (hgb : ∀ x, |g x| ≤ M_g) (hhol : ∀ x y : R3, |g x - g y| ≤ L_g * ‖x - y‖ ^ α) :
    let gC : R3 → ℂ := fun x => (g x : ℂ)
    Integrable (fun ζ : R3 => ‖𝓕 gC ζ‖ ^ 2) volume ∧
    Real.sqrt (∫ ζ in (Metric.closedBall (0 : R3) ρ)ᶜ, ‖𝓕 gC ζ‖ ^ 2) ≤
      2 * (1 + 35 * Real.sqrt 3 / (32 * Real.pi)) * (L + 4) ^ (3 / 2 : ℝ) *
        L_g * (Real.sqrt 3) ^ α * ρ ^ (-α) := by
  intro gC
  have hρ : 0 < ρ := by linarith
  set r : ℝ := ρ⁻¹
  have hr : 0 < r := inv_pos.mpr hρ
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ hρ1
  set R_big : ℝ := R + Real.sqrt 3 * r
  set L_big : ℝ := L + 4
  have hLbig : 0 < L_big := by dsimp only [L_big]; linarith
  have hRL_big : 2 * R_big < L_big := by
    have hsq3 : Real.sqrt 3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    dsimp only [R_big, L_big]; nlinarith
  set g_r : R3 → ℝ := mollify3D r g
  have hgr_c2 : ContDiff ℝ 2 g_r :=
    (contDiff_mollify3D_two hr hMg hg.aestronglyMeasurable hgb).1
  let grC : R3 → ℂ := fun x => (g_r x : ℂ)
  let dC : R3 → ℂ := fun x => ((g x - g_r x : ℝ) : ℂ)
  have hgrC_c1 : ContDiff ℝ 1 grC := Complex.ofRealCLM.contDiff.comp (hgr_c2.of_le (by norm_num))
  have hgrC_supp : tsupport grC ⊆ Metric.closedBall (0 : R3) R_big := by
    refine closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall
    by_contra hnot
    rw [Metric.mem_closedBall, dist_zero_right] at hnot; push Not at hnot
    exact hx (by dsimp only [grC, g_r]; rw [mollify3D_eq_zero_outside hr hsupp hnot]; simp)
  have hgC_zero : ∀ x, x ∉ boxSetND b3 L_big → gC x = 0 := fun x hx => by
    have hR_le : R ≤ R_big := by
      dsimp only [R_big]; linarith [mul_nonneg (Real.sqrt_nonneg 3) hr.le]
    have hnot : x ∉ tsupport g := fun h =>
      hx (closedBall_subset_boxSetND hRL_big b3
        (Metric.closedBall_subset_closedBall hR_le (hsupp h)))
    dsimp only [gC]; rw [image_eq_zero_of_notMem_tsupport hnot]; simp
  have hgrC_zero : ∀ x, x ∉ boxSetND b3 L_big → grC x = 0 := fun x hx => by
    have hnot : x ∉ tsupport grC :=
      fun h => hx (closedBall_subset_boxSetND hRL_big b3 (hgrC_supp h))
    exact image_eq_zero_of_notMem_tsupport hnot
  have hdC_zero : ∀ x, x ∉ boxSetND b3 L_big → dC x = 0 := fun x hx => by
    have h1 := hgC_zero x hx
    have h2 := hgrC_zero x hx
    dsimp only [dC, gC, grC] at h1 h2 ⊢
    rw [Complex.ofReal_eq_zero.mp h1, Complex.ofReal_eq_zero.mp h2]; simp
  have hdgrC_zero : ∀ (k : Fin 3) (x : R3), x ∉ boxSetND b3 L_big → dirDeriv b3 k grC x = 0 :=
    fun k x hx => by
      have hnot : x ∉ tsupport grC :=
        fun h => hx (closedBall_subset_boxSetND hRL_big b3 (hgrC_supp h))
      have hev : grC =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport grC).isOpen_compl.mem_nhds hnot] with z hz
        exact image_eq_zero_of_notMem_tsupport hz
      unfold dirDeriv; rw [hev.fderiv_eq]; simp
  have hgC_im : Integrable gC volume ∧ MemLp gC 2 volume :=
    integrable_and_memLp_of_cont_supp_box (Complex.continuous_ofReal.comp hg) hgC_zero
  have hgrC_im : Integrable grC volume ∧ MemLp grC 2 volume :=
    integrable_and_memLp_of_cont_supp_box hgrC_c1.continuous hgrC_zero
  have hdC_im : Integrable dC volume ∧ MemLp dC 2 volume :=
    integrable_and_memLp_of_cont_supp_box
      (Complex.continuous_ofReal.comp (hg.sub hgr_c2.continuous)) hdC_zero
  have hdgrC_im : ∀ k : Fin 3, Integrable (dirDeriv b3 k grC) volume ∧
      MemLp (dirDeriv b3 k grC) 2 volume := fun k =>
    integrable_and_memLp_of_cont_supp_box
      ((ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
        (hgrC_c1.continuous_fderiv one_ne_zero))
      (hdgrC_zero k)
  have hpl_norm : ∀ {f : R3 → ℂ}, Integrable f volume → MemLp f 2 volume →
      (∀ x, x ∉ boxSetND b3 L_big → f x = 0) →
      Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume ∧
        ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 = ∫ x in boxSetND b3 L_big, ‖f x‖ ^ 2 := fun {f} hf1 hf2 hf0 => by
    obtain ⟨hi, heq⟩ := plancherel_inner_fourier_3D hf1 hf2 hf1 hf2
    have hre_F : (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) = fun ζ => (conj (𝓕 f ζ) * 𝓕 f ζ).re :=
      funext fun ζ => by rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hre_X : (fun x : R3 => ‖f x‖ ^ 2) = fun x => (conj (f x) * f x).re :=
      funext fun x => by rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    refine ⟨by rw [hre_F]; exact hi.re, ?_⟩
    rw [hre_F]
    change ∫ ζ : R3, RCLike.re (conj (𝓕 f ζ) * 𝓕 f ζ) = _
    rw [integral_re hi, heq, ← integral_re]
    · change ∫ x : R3, (conj (f x) * f x).re = _
      rw [← hre_X, ← integral_indicator (measurableSet_boxSetND b3 L_big)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ boxSetND b3 L_big
      · simp [hx]
      · simp [hx, hf0 x hx]
    · refine (L2.integrable_inner (𝕜 := ℂ) (hf2.toLp f) (hf2.toLp f)).congr ?_
      filter_upwards [hf2.coeFn_toLp] with x hx
      rw [RCLike.inner_apply, mul_comm, hx]
  obtain ⟨hi_Fg, _⟩ := hpl_norm hgC_im.1 hgC_im.2 hgC_zero
  obtain ⟨hi_Fd, heq_Fd⟩ := hpl_norm hdC_im.1 hdC_im.2 hdC_zero
  obtain ⟨hi_Fgr, _⟩ := hpl_norm hgrC_im.1 hgrC_im.2 hgrC_zero
  have hpl_dk := fun k => hpl_norm (hdgrC_im k).1 (hdgrC_im k).2 (hdgrC_zero k)
  refine ⟨hi_Fg, ?_⟩
  have hFg_add : ∀ ζ : R3, 𝓕 gC ζ = 𝓕 dC ζ + 𝓕 grC ζ := fun ζ => by
    have h1 : gC = dC + grC := funext fun x => by
      dsimp only [gC, dC, grC, Pi.add_apply]; push_cast; ring
    rw [h1, Real.fourier_eq', Real.fourier_eq', Real.fourier_eq']
    have hm1 : Integrable (fun x : R3 =>
        Complex.exp (((-2 * Real.pi * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I) • dC x) volume :=
      hdC_im.1.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).aestronglyMeasurable.smul hdC_im.1.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hm2 : Integrable (fun x : R3 =>
        Complex.exp (((-2 * Real.pi * ⟪x, ζ⟫ : ℝ) : ℂ) * Complex.I) • grC x) volume :=
      hgrC_im.1.norm.mono' ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).aestronglyMeasurable.smul hgrC_im.1.aestronglyMeasurable)
        (Eventually.of_forall fun x => by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    rw [← integral_add hm1 hm2]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      dsimp only [Pi.add_apply]; rw [smul_add])
  set Bc : Set R3 := (Metric.closedBall (0 : R3) ρ)ᶜ
  have hBc_meas : MeasurableSet Bc := Metric.isClosed_closedBall.measurableSet.compl
  have hpart1 : ∫ ζ in Bc, ‖𝓕 dC ζ‖ ^ 2 ≤ L_big ^ 3 * (L_g * (Real.sqrt 3) ^ α * ρ ^ (-α)) ^ 2 := by
    have h1 : ∫ ζ in Bc, ‖𝓕 dC ζ‖ ^ 2 ≤ ∫ ζ : R3, ‖𝓕 dC ζ‖ ^ 2 :=
      setIntegral_le_integral hi_Fd (Eventually.of_forall fun _ => sq_nonneg _)
    rw [heq_Fd] at h1
    refine h1.trans ?_
    have hpt : ∀ x ∈ boxSetND b3 L_big,
        ‖dC x‖ ^ 2 ≤ (L_g * (Real.sqrt 3) ^ α * ρ ^ (-α)) ^ 2 := fun x _ => by
      have ha := abs_mollify3D_sub_le_holder hr hα hLg hg.aestronglyMeasurable hhol x
      rw [abs_sub_comm] at ha
      have hrw : (Real.sqrt 3 * r) ^ α = (Real.sqrt 3) ^ α * ρ ^ (-α) := by
        rw [Real.mul_rpow (Real.sqrt_nonneg 3) hr.le, Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le]
      rw [hrw] at ha
      have hn : ‖dC x‖ = |g x - g_r x| := by
        dsimp only [dC]; rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn]
      exact pow_le_pow_left₀ (abs_nonneg _) (ha.trans_eq (by ring)) 2
    have h2 := setIntegral_mono_on
      (integrableOn_boxSetND_real_3D L_big ((Complex.continuous_ofReal.comp
        (hg.sub hgr_c2.continuous)).norm.pow 2))
      (integrableOn_boxSetND_real_3D L_big continuous_const)
      (measurableSet_boxSetND b3 L_big) hpt
    refine h2.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, volume_real_boxSetND_b3 hLbig]
  have hpart2 : ∫ ζ in Bc, ‖𝓕 grC ζ‖ ^ 2 ≤
      L_big ^ 3 * ((35 * Real.sqrt 3 / (32 * Real.pi)) * L_g * (Real.sqrt 3) ^ α * ρ ^ (-α)) ^ 2 :=
    by
    have hpt_freq : ∀ ζ ∈ Bc, ‖𝓕 grC ζ‖ ^ 2 ≤
        (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ * ∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k grC) ζ‖ ^ 2 := fun ζ hζ => by
      have hgt : ρ < ‖ζ‖ := by
        have : ¬dist ζ (0 : R3) ≤ ρ := by simpa [Bc, Metric.mem_closedBall] using hζ
        rw [dist_zero_right] at this; linarith
      have hsum_k : ∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k grC) ζ‖ ^ 2 =
          (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) * ‖𝓕 grC ζ‖ ^ 2 := by
        have hterm : ∀ k : Fin 3, ‖𝓕 (dirDeriv b3 k grC) ζ‖ ^ 2 =
            (4 * Real.pi ^ 2 * ⟪b3 k, ζ⟫ ^ 2) * ‖𝓕 grC ζ‖ ^ 2 := fun k => by
          rw [fourier_dirDeriv_eq_mul_of_supp hLbig hRL_big hgrC_c1 hgrC_supp k ζ, norm_mul,
            mul_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_pos Real.pi_pos]
          ring_nf; rw [sq_abs]; ring
        simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum]
        have hnorm : ∑ k : Fin 3, ⟪b3 k, ζ⟫ ^ 2 = ‖ζ‖ ^ 2 := by
          have h := (b3.repr.norm_map ζ).symm
          have hsq : ‖ζ‖ ^ 2 = ‖b3.repr ζ‖ ^ 2 := by rw [h]
          rw [hsq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ => by
            rw [b3.repr_apply_apply, Real.norm_eq_abs, sq_abs]
        rw [hnorm]
      rw [hsum_k, ← mul_assoc]
      have hge : 1 ≤ (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ * (4 * Real.pi ^ 2 * ‖ζ‖ ^ 2) := by
        rw [← div_eq_inv_mul, one_le_div (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hgt.le 2) (by positivity)
      exact le_mul_of_one_le_left (sq_nonneg _) hge
    have hi_sum_dk : Integrable (fun ζ : R3 => ∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k grC) ζ‖ ^ 2) volume :=
      integrable_finsetSum Finset.univ fun k _ => (hpl_dk k).1
    have hstep1 : ∫ ζ in Bc, ‖𝓕 grC ζ‖ ^ 2 ≤
        (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ * ∑ k : Fin 3, ∫ x in boxSetND b3 L_big,
          ‖dirDeriv b3 k grC x‖ ^ 2 := by
      calc ∫ ζ in Bc, ‖𝓕 grC ζ‖ ^ 2
          ≤ ∫ ζ in Bc, (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ *
              ∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k grC) ζ‖ ^ 2 :=
            setIntegral_mono_on hi_Fgr.integrableOn (hi_sum_dk.const_mul _).integrableOn
              hBc_meas hpt_freq
        _ = (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ *
              ∫ ζ in Bc, ∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k grC) ζ‖ ^ 2 := integral_const_mul _ _
        _ ≤ (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ *
              ∫ ζ : R3, ∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k grC) ζ‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral hi_sum_dk
              (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
              (by positivity)
        _ = (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ * ∑ k : Fin 3, ∫ x in boxSetND b3 L_big,
              ‖dirDeriv b3 k grC x‖ ^ 2 := by
            rw [integral_finsetSum _ fun k _ => (hpl_dk k).1]
            congr 1; exact Finset.sum_congr rfl fun k _ => (hpl_dk k).2
    refine hstep1.trans ?_
    have hdk_bd : ∀ k : Fin 3, ∫ x in boxSetND b3 L_big, ‖dirDeriv b3 k grC x‖ ^ 2 ≤
        L_big ^ 3 * ((35 / 16 : ℝ) * L_g * (Real.sqrt 3) ^ α * ρ ^ (1 - α)) ^ 2 := fun k => by
      have hpt : ∀ x ∈ boxSetND b3 L_big, ‖dirDeriv b3 k grC x‖ ^ 2 ≤
          ((35 / 16 : ℝ) * L_g * (Real.sqrt 3) ^ α * ρ ^ (1 - α)) ^ 2 := fun x _ => by
        have hdd : dirDeriv b3 k grC x = ((fderiv ℝ g_r x (b3 k) : ℝ) : ℂ) := by
          unfold dirDeriv
          have hc : HasFDerivAt grC (Complex.ofRealCLM.comp (fderiv ℝ g_r x)) x :=
            Complex.ofRealCLM.hasFDerivAt.comp x
              (hgr_c2.differentiable (by norm_num) x).hasFDerivAt
          rw [hc.fderiv]; rfl
        rw [hdd, Complex.norm_real, Real.norm_eq_abs]
        have hb := abs_fderiv_mollify3D_le_holder hr hα hLg hMg hg.aestronglyMeasurable hgb hhol k x
        have hpow : r ^ (α - 1) = ρ ^ (1 - α) := by
          rw [Real.inv_rpow hρ.le, ← Real.rpow_neg hρ.le]; congr 1; ring
        rw [hpow] at hb
        exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      have h1 := setIntegral_mono_on
        (integrableOn_boxSetND_real_3D L_big
          (((ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
          (hgrC_c1.continuous_fderiv one_ne_zero)).norm.pow 2))
        (integrableOn_boxSetND_real_3D L_big continuous_const)
        (measurableSet_boxSetND b3 L_big) hpt
      refine h1.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul, volume_real_boxSetND_b3 hLbig]
    have hsum_le : ∑ k : Fin 3, ∫ x in boxSetND b3 L_big, ‖dirDeriv b3 k grC x‖ ^ 2 ≤
        3 * (L_big ^ 3 * ((35 / 16 : ℝ) * L_g * (Real.sqrt 3) ^ α * ρ ^ (1 - α)) ^ 2) := by
      calc _ ≤ ∑ _k : Fin 3, (L_big ^ 3 * ((35 / 16 : ℝ) * L_g * (Real.sqrt 3) ^ α *
              ρ ^ (1 - α)) ^ 2) := Finset.sum_le_sum fun k _ => hdk_bd k
        _ = _ := by simp
    refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq ?_
    have hρ_pow : (ρ ^ 2)⁻¹ * (ρ ^ (1 - α)) ^ 2 = (ρ ^ (-α)) ^ 2 := by
      rw [← Real.rpow_natCast ρ 2, ← Real.rpow_neg hρ.le, ← Real.rpow_natCast (ρ ^ (1 - α)) 2,
        ← Real.rpow_mul hρ.le, ← Real.rpow_add hρ, ← Real.rpow_natCast (ρ ^ (-α)) 2,
        ← Real.rpow_mul hρ.le]
      congr 1; push_cast; ring
    have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (4 * Real.pi ^ 2 * ρ ^ 2)⁻¹ *
          (3 * (L_big ^ 3 * ((35 / 16 : ℝ) * L_g * (Real.sqrt 3) ^ α * ρ ^ (1 - α)) ^ 2))
        = (3 / (4 * Real.pi ^ 2)) * (35 / 16 : ℝ) ^ 2 * L_big ^ 3 *
            (L_g * (Real.sqrt 3) ^ α) ^ 2 * ((ρ ^ 2)⁻¹ * (ρ ^ (1 - α)) ^ 2) := by
          rw [mul_inv, div_eq_mul_inv (3 : ℝ)]; ring
      _ = (3 / (4 * Real.pi ^ 2)) * (35 / 16 : ℝ) ^ 2 * L_big ^ 3 *
            (L_g * (Real.sqrt 3) ^ α) ^ 2 * (ρ ^ (-α)) ^ 2 := by rw [hρ_pow]
      _ = L_big ^ 3 * ((35 * Real.sqrt 3 / (32 * Real.pi)) * L_g * (Real.sqrt 3) ^ α *
            ρ ^ (-α)) ^ 2 := by
          have hcoef : (3 / (4 * Real.pi ^ 2)) * (35 / 16 : ℝ) ^ 2 =
              (35 * Real.sqrt 3 / (32 * Real.pi)) ^ 2 := by
            rw [div_pow, div_pow, mul_pow, mul_pow, hsq3, div_mul_div_comm]
            congr 1 <;> ring
          rw [hcoef]; ring
  have hcomb : ∫ ζ in Bc, ‖𝓕 gC ζ‖ ^ 2 ≤
      (2 * (1 + 35 * Real.sqrt 3 / (32 * Real.pi)) * L_big ^ (3 / 2 : ℝ) *
        L_g * (Real.sqrt 3) ^ α * ρ ^ (-α)) ^ 2 := by
    have hpt : ∀ ζ ∈ Bc, ‖𝓕 gC ζ‖ ^ 2 ≤ 2 * ‖𝓕 dC ζ‖ ^ 2 + 2 * ‖𝓕 grC ζ‖ ^ 2 := fun ζ _ => by
      rw [hFg_add ζ]
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (𝓕 dC ζ) (𝓕 grC ζ)) 2
      nlinarith [sq_nonneg (‖𝓕 dC ζ‖ - ‖𝓕 grC ζ‖)]
    have h1 : ∫ ζ in Bc, ‖𝓕 gC ζ‖ ^ 2 ≤
        2 * (∫ ζ in Bc, ‖𝓕 dC ζ‖ ^ 2) + 2 * (∫ ζ in Bc, ‖𝓕 grC ζ‖ ^ 2) := by
      have h2d : IntegrableOn (fun ζ : R3 => 2 * ‖𝓕 dC ζ‖ ^ 2) Bc volume :=
        (hi_Fd.const_mul 2).integrableOn
      have h2gr : IntegrableOn (fun ζ : R3 => 2 * ‖𝓕 grC ζ‖ ^ 2) Bc volume :=
        (hi_Fgr.const_mul 2).integrableOn
      have h2s : IntegrableOn (fun ζ : R3 => 2 * ‖𝓕 dC ζ‖ ^ 2 + 2 * ‖𝓕 grC ζ‖ ^ 2) Bc volume :=
        h2d.add h2gr
      have hm := setIntegral_mono_on hi_Fg.integrableOn h2s hBc_meas hpt
      rw [integral_add h2d h2gr, integral_const_mul, integral_const_mul] at hm
      exact hm
    have hL3 : (L_big ^ (3 / 2 : ℝ)) ^ 2 = L_big ^ 3 := by
      rw [← Real.rpow_natCast (L_big ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hLbig.le,
        ← Real.rpow_natCast L_big 3]
      norm_num
    set c : ℝ := 35 * Real.sqrt 3 / (32 * Real.pi)
    have hc_nn : 0 ≤ c := by positivity
    set S : ℝ := L_g * (Real.sqrt 3) ^ α * ρ ^ (-α)
    calc ∫ ζ in Bc, ‖𝓕 gC ζ‖ ^ 2
        ≤ 2 * (L_big ^ 3 * S ^ 2) + 2 * (L_big ^ 3 * (c * S) ^ 2) := by
          linarith [h1, hpart1, hpart2]
      _ = L_big ^ 3 * S ^ 2 * (2 + 2 * c ^ 2) := by ring
      _ ≤ L_big ^ 3 * S ^ 2 * (4 * (1 + c) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith [hc_nn]
      _ = (2 * (1 + c) * L_big ^ (3 / 2 : ℝ) * S) ^ 2 := by
          rw [show (2 * (1 + c) * L_big ^ (3 / 2 : ℝ) * S) ^ 2 =
            (2 * (1 + c)) ^ 2 * (L_big ^ (3 / 2 : ℝ)) ^ 2 * S ^ 2 by ring, hL3]; ring
      _ = _ := by dsimp only [c, S]; ring
  exact (Real.sqrt_le_sqrt hcomb).trans_eq (Real.sqrt_sq (by positivity))

private lemma abs_sub_le_holder_of_C1_bounded {C_max M₁ α : ℝ} (hC : 0 ≤ C_max) (hM₁ : 0 ≤ M₁)
    (hα : 0 < α) (hα1 : α ≤ 1) {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hγ_nn : ∀ x, 0 ≤ γ x ∧ γ x ≤ C_max) (hgrad : ∀ z : R3, ‖fderiv ℝ γ z‖ ≤ M₁)
    (x y : R3) : |γ x - γ y| ≤ (M₁ + C_max) * ‖x - y‖ ^ α := by
  by_cases hxy : x = y
  · subst hxy; rw [sub_self, sub_self, abs_zero, norm_zero, Real.zero_rpow hα.ne', mul_zero]
  · have hnorm_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    by_cases hle1 : ‖x - y‖ ≤ 1
    · -- MVT on [0, 1] gives |γ x - γ y| ≤ M₁ ‖x - y‖ ≤ M₁ ‖x - y‖^α
      let F : ℝ → ℝ := fun t => γ (y + t • (x - y))
      let F' : ℝ → ℝ := fun t => fderiv ℝ γ (y + t • (x - y)) (x - y)
      have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (F' t) t := fun t _ => by
        have hl : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) t := by
          simpa using ((hasDerivAt_id t).smul_const (x - y)).const_add y
        exact (hγ.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hl
      have hcont : ContinuousOn F (Set.Icc 0 1) :=
        (hγ.continuous.comp
          (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope F F' zero_lt_one hcont hderiv
      have hF0 : F 0 = γ y := by dsimp only [F]; simp
      have hF1 : F 1 = γ x := by dsimp only [F]; simp
      rw [hF1, hF0, sub_zero, div_one] at hc
      have hmvt : |γ x - γ y| ≤ M₁ * ‖x - y‖ := by
        rw [← hc, ← Real.norm_eq_abs]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hgrad _) (norm_nonneg _))
      have hpow : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hnorm_pos hle1 hα1
      calc |γ x - γ y| ≤ M₁ * ‖x - y‖ := hmvt
        _ ≤ M₁ * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left hpow hM₁
        _ ≤ (M₁ + C_max) * ‖x - y‖ ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnorm_pos.le _)
    · push Not at hle1
      have h1le : 1 ≤ ‖x - y‖ ^ α := Real.one_le_rpow hle1.le hα.le
      have hdiff : |γ x - γ y| ≤ C_max := abs_le.mpr
        ⟨by linarith [(hγ_nn x).1, (hγ_nn y).2], by linarith [(hγ_nn x).2, (hγ_nn y).1]⟩
      calc |γ x - γ y| ≤ C_max * 1 := by linarith
        _ ≤ C_max * ‖x - y‖ ^ α := mul_le_mul_of_nonneg_left h1le hC
        _ ≤ (M₁ + C_max) * ‖x - y‖ ^ α :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hnorm_pos.le _)

private lemma rough_exp_decay_s2_le_inv_W {L δ W β : ℝ} (hL : 0 < L) (hδ0 : 0 < δ)
    (hW_eq : W = Real.log (1 / δ)) (hW_pos : 0 < W) (hβ_nn : 0 ≤ β)
    (hβ_le : β ≤ 2 * (W / (8 * L))) :
    δ * (W / (8 * L)) ^ 2 * Real.exp (Real.sqrt 3 * L * β) ≤ (3 / (4 * L ^ 2)) * W⁻¹ := by
  have h1δ_pos : 0 < 1 / δ := div_pos zero_lt_one hδ0
  have hsq3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have harg : Real.sqrt 3 * L * β ≤ W / 2 := by
    have h1 : Real.sqrt 3 * L * β ≤ 2 * L * (2 * (W / (8 * L))) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hsq3 hL.le) hβ_le hβ_nn (by positivity)
    have h2 : 2 * L * (2 * (W / (8 * L))) = W / 2 := by field_simp [hL.ne']; ring
    linarith
  have hδ_exp : δ = Real.exp (-W) := by
    rw [hW_eq, Real.exp_neg, Real.exp_log h1δ_pos]; field_simp [hδ0.ne']
  have hexp_prod : δ * Real.exp (Real.sqrt 3 * L * β) ≤ Real.exp (-(W / 2)) := by
    rw [hδ_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have htaylor : (W / 2) ^ 3 / 6 ≤ Real.exp (W / 2) := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ W / 2 by positivity) 4
    have hterm : (W / 2) ^ 3 / (Nat.factorial 3 : ℝ) ≤
        ∑ i ∈ Finset.range 4, (W / 2) ^ i / (Nat.factorial i : ℝ) :=
      Finset.single_le_sum (f := fun i => (W / 2) ^ i / (Nat.factorial i : ℝ))
        (fun i _ => by positivity) (by simp : 3 ∈ Finset.range 4)
    have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac] at hterm
    exact hterm.trans hsum
  have hexp_inv : Real.exp (-(W / 2)) ≤ 48 / W ^ 3 := by
    rw [Real.exp_neg]
    have hpos : 0 < (W / 2) ^ 3 / 6 := by positivity
    calc (Real.exp (W / 2))⁻¹ ≤ ((W / 2) ^ 3 / 6)⁻¹ := inv_anti₀ hpos htaylor
      _ = 48 / W ^ 3 := by field_simp [hW_pos.ne']; ring
  calc δ * (W / (8 * L)) ^ 2 * Real.exp (Real.sqrt 3 * L * β)
      = (W / (8 * L)) ^ 2 * (δ * Real.exp (Real.sqrt 3 * L * β)) := by ring
    _ ≤ (W / (8 * L)) ^ 2 * (48 / W ^ 3) :=
        mul_le_mul_of_nonneg_left (hexp_prod.trans hexp_inv) (sq_nonneg _)
    _ = (3 / (4 * L ^ 2)) * W⁻¹ := by field_simp [hL.ne', hW_pos.ne']; ring

/-- Explicit closed-form constant for end-to-end rough `C^{1,α}` 3D Calderón logarithmic stability
directly from weak `H¹(Q_L)` conormal DtN operator norm `‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ`. -/
noncomputable def roughCalderonEndToEndLogConst3D (L c_min C_max M₁ L₁ α : ℝ) : ℝ :=
  let C_h1 := roughCgoH1FactorConst3D L c_min M₁ L₁ α
  let C_rem := roughDtNRemConst3D L c_min M₁ L₁ α
  let A_low := (3 / (32 * L ^ 3)) * C_h1 + 2 * C_rem
  let M_φ := L ^ (3 / 2 : ℝ) * (C_max ^ 2 / (2 * c_min))
  let M_dφ := L ^ (3 / 2 : ℝ) * (M₁ * C_max / c_min) * (1 + C_max / (2 * c_min))
  let L_a := L₁ / (2 * c_min) + M₁ * (M₁ + C_max) / (2 * c_min ^ 2)
  let K_tail := 2 * (1 + 35 * Real.sqrt 3 / (32 * Real.pi)) * (L + 4) ^ (3 / 2 : ℝ) *
    (Real.sqrt 3) ^ α
  let C_E := M_φ * Real.sqrt (unitBallVol 3) * A_low +
    6 * M_dφ * K_tail * L_a + 6 * M_φ * K_tail * (M₁ / c_min) * L_a
  let θ := α * (2 * α - 1) / (2 * α + 7)
  Real.sqrt ((L ^ 2 * C_max ^ 2 / (3 * c_min)) * C_E) * (8 * L) ^ θ

private lemma rough_phi_L2_bounds_3D {R L c_min C_max M₁ : ℝ}
    (hL : 0 < L) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁) :
    let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
    let σ : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
    let φ : R3 → ℂ := fun x => ((σ x * ℓ x : ℝ) : ℂ)
    Integrable (fun ζ : R3 => ‖𝓕 φ ζ‖ ^ 2) volume ∧
    Real.sqrt (∫ ζ : R3, ‖𝓕 φ ζ‖ ^ 2) ≤ L ^ (3 / 2 : ℝ) * (C_max ^ 2 / (2 * c_min)) ∧
    ∀ k : Fin 3,
      Integrable (fun ζ : R3 => ‖𝓕 (dirDeriv b3 k φ) ζ‖ ^ 2) volume ∧
      Real.sqrt (∫ ζ : R3, ‖𝓕 (dirDeriv b3 k φ) ζ‖ ^ 2) ≤
        L ^ (3 / 2 : ℝ) * (M₁ * C_max / c_min) * (1 + C_max / (2 * c_min)) := by
  intro ℓ σ φ
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hℓ_c1 : ContDiff ℝ 1 ℓ :=
    contDiff_const.mul ((hγ₁.log fun x => (hγ₁_pos x).ne').sub (hγ₂.log fun x => (hγ₂_pos x).ne'))
  have hσ_c1 : ContDiff ℝ 1 σ := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).ne').comp x
      (hγ₁.mul hγ₂).contDiffAt
  have hφ_c1 : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (hσ_c1.mul hℓ_c1)
  have hφ_zero : ∀ x, x ∉ boxSetND b3 L → φ x = 0 ∧ ∀ k, dirDeriv b3 k φ x = 0 := fun x hx => by
    have h1 : x ∉ tsupport (fun z => γ₁ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₁ h))
    have h2 : x ∉ tsupport (fun z => γ₂ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₂ h))
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1,
        (isClosed_tsupport _).isOpen_compl.mem_nhds h2] with z hz1 hz2
      have e1 : γ₁ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) hz1
      have e2 : γ₂ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) hz2
      dsimp only [φ, ℓ]; rw [show γ₁ z = 1 by linarith, show γ₂ z = 1 by linarith]; simp
    refine ⟨hev.self_of_nhds, fun k => ?_⟩
    unfold dirDeriv; rw [hev.fderiv_eq]; simp
  have hpl_L2 : ∀ {f : R3 → ℂ} {B : ℝ}, 0 ≤ B → Continuous f →
      (∀ x, x ∉ boxSetND b3 L → f x = 0) → (∀ x, ‖f x‖ ≤ B) →
      Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume ∧
        Real.sqrt (∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2) ≤ L ^ (3 / 2 : ℝ) * B := fun {f B} hB hf hf0 hfb => by
    have him := integrable_and_memLp_of_cont_supp_box hf hf0
    obtain ⟨hi, heq⟩ := plancherel_inner_fourier_3D him.1 him.2 him.1 him.2
    have hre_F : (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) = fun ζ => (conj (𝓕 f ζ) * 𝓕 f ζ).re :=
      funext fun ζ => by rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hre_X : (fun x : R3 => ‖f x‖ ^ 2) = fun x => (conj (f x) * f x).re :=
      funext fun x => by rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hi_norm : Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume := by rw [hre_F]; exact hi.re
    refine ⟨hi_norm, ?_⟩
    have hEq : ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 = ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 := by
      rw [hre_F]
      change ∫ ζ : R3, RCLike.re (conj (𝓕 f ζ) * 𝓕 f ζ) = _
      rw [integral_re hi, heq, ← integral_re]
      · change ∫ x : R3, (conj (f x) * f x).re = _
        rw [← hre_X, ← integral_indicator (measurableSet_boxSetND b3 L)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ boxSetND b3 L
        · simp [hx]
        · simp [hx, hf0 x hx]
      · refine (L2.integrable_inner (𝕜 := ℂ) (him.2.toLp f) (him.2.toLp f)).congr ?_
        filter_upwards [him.2.coeFn_toLp] with x hx
        rw [RCLike.inner_apply, mul_comm, hx]
    rw [hEq]
    have hle : ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 ≤ (L ^ (3 / 2 : ℝ) * B) ^ 2 := by
      have hm := setIntegral_mono_on (integrableOn_boxSetND_real_3D L (hf.norm.pow 2))
        (integrableOn_boxSetND_real_3D L continuous_const) (measurableSet_boxSetND b3 L)
        fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hfb x) 2
      refine hm.trans_eq ?_
      have hL3 : (L ^ (3 / 2 : ℝ)) ^ 2 = L ^ 3 := by
        rw [← Real.rpow_natCast (L ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hL.le,
          ← Real.rpow_natCast L 3]
        norm_num
      rw [setIntegral_const, smul_eq_mul, volume_real_boxSetND_b3 hL, mul_pow, hL3]
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by positivity))
  have hℓ_bd : ∀ x : R3, |ℓ x| ≤ C_max / (2 * c_min) := fun x => by
    have h1 : Real.log (γ₁ x) - Real.log (γ₂ x) ≤ C_max / c_min := by
      rw [← Real.log_div (hγ₁_pos x).ne' (hγ₂_pos x).ne']
      have hl := Real.log_le_sub_one_of_pos (div_pos (hγ₁_pos x) (hγ₂_pos x))
      have hd : γ₁ x / γ₂ x ≤ C_max / c_min :=
        div_le_div₀ hC_pos.le (hbnd₁ x).2 hc_min (hbnd₂ x).1
      linarith
    have h2 : Real.log (γ₂ x) - Real.log (γ₁ x) ≤ C_max / c_min := by
      rw [← Real.log_div (hγ₂_pos x).ne' (hγ₁_pos x).ne']
      have hl := Real.log_le_sub_one_of_pos (div_pos (hγ₂_pos x) (hγ₁_pos x))
      have hd : γ₂ x / γ₁ x ≤ C_max / c_min :=
        div_le_div₀ hC_pos.le (hbnd₂ x).2 hc_min (hbnd₁ x).1
      linarith
    dsimp only [ℓ]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have habs : |Real.log (γ₁ x) - Real.log (γ₂ x)| ≤ C_max / c_min :=
      abs_le.mpr ⟨by linarith, h1⟩
    calc (1 / 2) * |Real.log (γ₁ x) - Real.log (γ₂ x)| ≤ (1 / 2) * (C_max / c_min) :=
          mul_le_mul_of_nonneg_left habs (by norm_num)
      _ = C_max / (2 * c_min) := by ring
  have hσ_bd : ∀ x : R3, 0 ≤ σ x ∧ σ x ≤ C_max := fun x =>
    ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left hC_pos.le).mpr
      (by nlinarith [(hbnd₁ x).1, (hbnd₁ x).2, (hbnd₂ x).1, (hbnd₂ x).2])⟩
  have hφ_pt : ∀ x : R3, ‖φ x‖ ≤ C_max ^ 2 / (2 * c_min) := fun x => by
    dsimp only [φ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hσ_bd x).1]
    calc σ x * |ℓ x| ≤ C_max * (C_max / (2 * c_min)) :=
          mul_le_mul (hσ_bd x).2 (hℓ_bd x) (abs_nonneg _) hC_pos.le
      _ = C_max ^ 2 / (2 * c_min) := by ring
  obtain ⟨hiφ, hbdφ⟩ := hpl_L2 (by positivity) hφ_c1.continuous (fun x hx => (hφ_zero x hx).1) hφ_pt
  refine ⟨hiφ, hbdφ, fun k => ?_⟩
  have hdφ_pt : ∀ x : R3, ‖dirDeriv b3 k φ x‖ ≤
      (M₁ * C_max / c_min) * (1 + C_max / (2 * c_min)) := fun x => by
    have hl : HasDerivAt (fun t : ℝ => x + t • b3 k) (b3 k) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b3 k)).const_add x
    have hdγ₁ : HasDerivAt (fun t : ℝ => γ₁ (x + t • b3 k)) (fderiv ℝ γ₁ x (b3 k)) 0 := by
      have hc : HasFDerivAt γ₁ (fderiv ℝ γ₁ x) (x + (0 : ℝ) • b3 k) := by
        rw [zero_smul, add_zero]; exact (hγ₁.differentiable one_ne_zero x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hdγ₂ : HasDerivAt (fun t : ℝ => γ₂ (x + t • b3 k)) (fderiv ℝ γ₂ x (b3 k)) 0 := by
      have hc : HasFDerivAt γ₂ (fderiv ℝ γ₂ x) (x + (0 : ℝ) • b3 k) := by
        rw [zero_smul, add_zero]; exact (hγ₂.differentiable one_ne_zero x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hdℓ : HasDerivAt (fun t : ℝ => ℓ (x + t • b3 k))
        (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => Real.log (γ₁ (x + t • b3 k)))
          (fderiv ℝ γ₁ x (b3 k) / γ₁ x) 0 := by
        have hne : γ₁ (x + (0 : ℝ) • b3 k) ≠ 0 := by
          rw [zero_smul, add_zero]; exact (hγ₁_pos x).ne'
        simpa only [zero_smul, add_zero] using hdγ₁.log hne
      have h2 : HasDerivAt (fun t : ℝ => Real.log (γ₂ (x + t • b3 k)))
          (fderiv ℝ γ₂ x (b3 k) / γ₂ x) 0 := by
        have hne : γ₂ (x + (0 : ℝ) • b3 k) ≠ 0 := by
          rw [zero_smul, add_zero]; exact (hγ₂_pos x).ne'
        simpa only [zero_smul, add_zero] using hdγ₂.log hne
      exact ((h1.sub h2).const_mul (1 / 2)).congr_deriv (by
        field_simp [(hγ₁_pos x).ne', (hγ₂_pos x).ne'])
    have hdσ : HasDerivAt (fun t : ℝ => σ (x + t • b3 k))
        (σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x))) 0 := by
      have hsq := Real.hasDerivAt_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).ne'
      have h0 : γ₁ (x + (0 : ℝ) • b3 k) * γ₂ (x + (0 : ℝ) • b3 k) = γ₁ x * γ₂ x := by
        rw [zero_smul, add_zero]
      have hmul : HasDerivAt (fun t : ℝ => γ₁ (x + t • b3 k) * γ₂ (x + t • b3 k))
          (fderiv ℝ γ₁ x (b3 k) * γ₂ x + γ₁ x * fderiv ℝ γ₂ x (b3 k)) 0 := by
        simpa only [zero_smul, add_zero] using hdγ₁.fun_mul hdγ₂
      have hcomp : HasDerivAt (fun t : ℝ => Real.sqrt (γ₁ (x + t • b3 k) * γ₂ (x + t • b3 k)))
          ((1 / (2 * Real.sqrt (γ₁ x * γ₂ x))) *
            (fderiv ℝ γ₁ x (b3 k) * γ₂ x + γ₁ x * fderiv ℝ γ₂ x (b3 k))) 0 := by
        have hsq' : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (γ₁ x * γ₂ x)))
            (γ₁ (x + (0 : ℝ) • b3 k) * γ₂ (x + (0 : ℝ) • b3 k)) := by rw [h0]; exact hsq
        exact hsq'.comp 0 hmul
      refine hcomp.congr_deriv ?_
      have hσ_pos : 0 < σ x := Real.sqrt_pos.mpr (mul_pos (hγ₁_pos x) (hγ₂_pos x))
      have hσ2 : σ x ^ 2 = γ₁ x * γ₂ x := Real.sq_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).le
      dsimp only [σ] at hσ_pos hσ2 ⊢
      field_simp [hσ_pos.ne', (hγ₁_pos x).ne', (hγ₂_pos x).ne']
      rw [hσ2]
    have hdφ_a : HasDerivAt (fun t : ℝ => φ (x + t • b3 k)) (dirDeriv b3 k φ x) 0 := by
      have hc : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • b3 k) := by
        rw [zero_smul, add_zero]; exact (hφ_c1.differentiable one_ne_zero x).hasFDerivAt
      exact hc.comp_hasDerivAt 0 hl
    have hdφ_b : HasDerivAt (fun t : ℝ => φ (x + t • b3 k))
        (((σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) * ℓ x +
          σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) -
            fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) : ℝ) : ℂ)) 0 := by
      have hp : HasDerivAt (fun t : ℝ => σ (x + t • b3 k) * ℓ (x + t • b3 k))
          (σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) * ℓ x +
            σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x))) 0 := by
        simpa only [zero_smul, add_zero] using hdσ.fun_mul hdℓ
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp
    rw [hdφ_a.unique hdφ_b, Complex.norm_real, Real.norm_eq_abs]
    have ha1 : |fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)| ≤ M₁ / (2 * c_min) := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hγ₁_pos x))]
      have hd : |fderiv ℝ γ₁ x (b3 k)| ≤ M₁ := by
        calc |fderiv ℝ γ₁ x (b3 k)| = ‖fderiv ℝ γ₁ x (b3 k)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ γ₁ x‖ * ‖b3 k‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ γ₁ x‖ := by rw [b3.orthonormal.1 k, mul_one]
          _ ≤ M₁ := hgrad₁ x
      exact div_le_div₀ hM₁ hd (by positivity) (by linarith [(hbnd₁ x).1])
    have ha2 : |fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)| ≤ M₁ / (2 * c_min) := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hγ₂_pos x))]
      have hd : |fderiv ℝ γ₂ x (b3 k)| ≤ M₁ := by
        calc |fderiv ℝ γ₂ x (b3 k)| = ‖fderiv ℝ γ₂ x (b3 k)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ γ₂ x‖ * ‖b3 k‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ γ₂ x‖ := by rw [b3.orthonormal.1 k, mul_one]
          _ ≤ M₁ := hgrad₂ x
      exact div_le_div₀ hM₁ hd (by positivity) (by linarith [(hbnd₂ x).1])
    have hsum_a : |fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)| ≤
        M₁ / c_min := (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
    have hsub_a : |fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)| ≤
        M₁ / c_min := (abs_sub _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
    have ht1 : |σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) + fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) *
        ℓ x| ≤ C_max * (M₁ / c_min) * (C_max / (2 * c_min)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (hσ_bd x).1]
      exact mul_le_mul (mul_le_mul (hσ_bd x).2 hsum_a (abs_nonneg _) hC_pos.le) (hℓ_bd x)
        (abs_nonneg _) (by positivity)
    have ht2 : |σ x * (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x))| ≤
        C_max * (M₁ / c_min) := by
      rw [abs_mul, abs_of_nonneg (hσ_bd x).1]
      exact mul_le_mul (hσ_bd x).2 hsub_a (abs_nonneg _) hC_pos.le
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hdφ_c : Continuous (dirDeriv b3 k φ) :=
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp (hφ_c1.continuous_fderiv one_ne_zero)
  have hrw := hpl_L2 (by positivity) hdφ_c (fun x hx => (hφ_zero x hx).2 k) hdφ_pt
  exact ⟨hrw.1, hrw.2.trans_eq (by ring)⟩

private lemma rough_high_freq_energy_bound_3D {R L c_min C_max M₁ L₁ α ρ : ℝ}
    (hR : 0 < R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα : 0 < α) (hα_hi : α ≤ 1) (hρ1 : 1 ≤ ρ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁)
    (hhol₁ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α) :
    let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
    let σ : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
    let φ : R3 → ℂ := fun x => ((σ x * ℓ x : ℝ) : ℂ)
    let M_φ := L ^ (3 / 2 : ℝ) * (C_max ^ 2 / (2 * c_min))
    let M_dφ := L ^ (3 / 2 : ℝ) * (M₁ * C_max / c_min) * (1 + C_max / (2 * c_min))
    let L_a := L₁ / (2 * c_min) + M₁ * (M₁ + C_max) / (2 * c_min ^ 2)
    let K_tail := 2 * (1 + 35 * Real.sqrt 3 / (32 * Real.pi)) * (L + 4) ^ (3 / 2 : ℝ) *
      (Real.sqrt 3) ^ α
    ∫ ζ in (Metric.closedBall (0 : R3) ρ)ᶜ,
        ‖conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ ≤
      (6 * M_dφ * K_tail * L_a + 6 * M_φ * K_tail * (M₁ / c_min) * L_a) * ρ ^ (-α) := by
  intro ℓ σ φ M_φ M_dφ L_a K_tail
  have hL : 0 < L := by linarith
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hMφ_nn : 0 ≤ M_φ := by positivity
  have hMdφ_nn : 0 ≤ M_dφ := by positivity
  -- Hölder bounds on a_k(γ_j) = ∂_k γ_j / (2 γ_j)
  have ha_prop : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ →
      (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) → (∀ z, ‖fderiv ℝ γ z‖ ≤ M₁) →
      (∀ x y, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) →
      ∀ k : Fin 3,
        (∀ x, |fderiv ℝ γ x (b3 k) / (2 * γ x)| ≤ M₁ / (2 * c_min)) ∧
        (∀ x y, |fderiv ℝ γ x (b3 k) / (2 * γ x) - fderiv ℝ γ y (b3 k) / (2 * γ y)| ≤
          L_a * ‖x - y‖ ^ α) := fun {γ} hγ hb hgr hhl k => by
    have hγp : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hb x).1
    have hbd_d : ∀ x, |fderiv ℝ γ x (b3 k)| ≤ M₁ := fun x => by
      calc |fderiv ℝ γ x (b3 k)| = ‖fderiv ℝ γ x (b3 k)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ x‖ * ‖b3 k‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ γ x‖ := by rw [b3.orthonormal.1 k, mul_one]
        _ ≤ M₁ := hgr x
    refine ⟨fun x => by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hγp x))]
      exact div_le_div₀ hM₁ (hbd_d x) (by positivity) (by linarith [(hb x).1]), fun x y => ?_⟩
    have hsp : fderiv ℝ γ x (b3 k) / (2 * γ x) - fderiv ℝ γ y (b3 k) / (2 * γ y) =
        (fderiv ℝ γ x (b3 k) - fderiv ℝ γ y (b3 k)) / (2 * γ x) +
          fderiv ℝ γ y (b3 k) * (γ y - γ x) / (2 * γ x * γ y) := by
      field_simp [(hγp x).ne', (hγp y).ne']; ring
    have ht1 : |(fderiv ℝ γ x (b3 k) - fderiv ℝ γ y (b3 k)) / (2 * γ x)| ≤
        (L₁ / (2 * c_min)) * ‖x - y‖ ^ α := by
      rw [abs_div, abs_of_pos (mul_pos zero_lt_two (hγp x))]
      have hd : |fderiv ℝ γ x (b3 k) - fderiv ℝ γ y (b3 k)| ≤ L₁ * ‖x - y‖ ^ α := by
        calc |fderiv ℝ γ x (b3 k) - fderiv ℝ γ y (b3 k)|
            = ‖(fderiv ℝ γ x - fderiv ℝ γ y) (b3 k)‖ := by rw [Real.norm_eq_abs]; rfl
          _ ≤ ‖fderiv ℝ γ x - fderiv ℝ γ y‖ * ‖b3 k‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ γ x - fderiv ℝ γ y‖ := by rw [b3.orthonormal.1 k, mul_one]
          _ ≤ L₁ * ‖x - y‖ ^ α := hhl x y
      exact (div_le_div₀ (by positivity) hd (mul_pos zero_lt_two hc_min)
        (by linarith [(hb x).1])).trans_eq (by ring)
    have ht2 : |fderiv ℝ γ y (b3 k) * (γ y - γ x) / (2 * γ x * γ y)| ≤
        (M₁ * (M₁ + C_max) / (2 * c_min ^ 2)) * ‖x - y‖ ^ α := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos (mul_pos zero_lt_two (hγp x)) (hγp y))]
      have hγh := abs_sub_le_holder_of_C1_bounded hC_pos.le hM₁ hα hα_hi hγ
        (fun z => ⟨(hγp z).le, (hb z).2⟩) hgr y x
      rw [norm_sub_rev] at hγh
      have hnum : |fderiv ℝ γ y (b3 k)| * |γ y - γ x| ≤ M₁ * ((M₁ + C_max) * ‖x - y‖ ^ α) :=
        mul_le_mul (hbd_d y) hγh (abs_nonneg _) hM₁
      have hden : 2 * c_min ^ 2 ≤ 2 * γ x * γ y := by
        have h := mul_le_mul (hb x).1 (hb y).1 hc_min.le (hγp x).le
        nlinarith
      exact (div_le_div₀ (by positivity) hnum (by positivity) hden).trans_eq (by ring)
    rw [hsp]
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by dsimp only [L_a]; ring))
  let da_r : Fin 3 → R3 → ℝ := fun k x =>
    fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)
  let da_sq_r : R3 → ℝ := fun x =>
    ∑ k : Fin 3, ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 -
      (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2)
  have hfd_zero_ball : ∀ {γ : R3 → ℝ},
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∀ x, x ∉ Metric.closedBall (0 : R3) R → fderiv ℝ γ x = 0 := fun {γ} hsp x hx => by
    have hnot : x ∉ tsupport (fun z => γ z - 1) := fun h => hx (hsp h)
    have hev : γ =ᶠ[𝓝 x] Function.const R3 (1 : ℝ) := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with z hz
      have h0 : γ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ w - 1) hz
      dsimp only [Function.const]; linarith
    rw [hev.fderiv_eq, fderiv_const]; rfl
  have hdar_supp : ∀ k : Fin 3, tsupport (da_r k) ⊆ Metric.closedBall (0 : R3) R := fun k =>
    closure_minimal (fun x hx => by
      by_contra hnot
      exact hx (by dsimp only [da_r]; rw [hfd_zero_ball hsupp₁ x hnot,
        hfd_zero_ball hsupp₂ x hnot]; simp)) Metric.isClosed_closedBall
  have hdasqr_supp : tsupport da_sq_r ⊆ Metric.closedBall (0 : R3) R :=
    closure_minimal (fun x hx => by
      by_contra hnot
      exact hx (by dsimp only [da_sq_r]; rw [hfd_zero_ball hsupp₁ x hnot,
        hfd_zero_ball hsupp₂ x hnot]; simp)) Metric.isClosed_closedBall
  have ha_c_r : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ → (∀ x, 0 < γ x) → ∀ k : Fin 3,
      Continuous (fun x => fderiv ℝ γ x (b3 k) / (2 * γ x)) := fun hγ hp k =>
    ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp (hγ.continuous_fderiv one_ne_zero)).div
      (continuous_const.mul hγ.continuous) fun x => (mul_pos zero_lt_two (hp x)).ne'
  have hdar_c : ∀ k : Fin 3, Continuous (da_r k) := fun k =>
    (ha_c_r hγ₁ hγ₁_pos k).sub (ha_c_r hγ₂ hγ₂_pos k)
  have hdasqr_c : Continuous da_sq_r :=
    continuous_finsetSum _ fun k _ => ((ha_c_r hγ₁ hγ₁_pos k).pow 2).sub
      ((ha_c_r hγ₂ hγ₂_pos k).pow 2)
  have htail_da : ∀ k : Fin 3,
      Integrable (fun ζ : R3 => ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖ ^ 2) volume ∧
      Real.sqrt (∫ ζ in (Metric.closedBall (0 : R3) ρ)ᶜ,
        ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖ ^ 2) ≤ K_tail * (2 * L_a) * ρ ^ (-α) := fun k => by
    have h1 := ha_prop hγ₁ hbnd₁ hgrad₁ hhol₁ k
    have h2 := ha_prop hγ₂ hbnd₂ hgrad₂ hhol₂ k
    have hbd : ∀ x, |da_r k x| ≤ M₁ / c_min := fun x =>
      (abs_sub _ _).trans ((add_le_add (h1.1 x) (h2.1 x)).trans_eq (by ring))
    have hhl : ∀ x y, |da_r k x - da_r k y| ≤ (2 * L_a) * ‖x - y‖ ^ α := fun x y => by
      have hrw : da_r k x - da_r k y =
          (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x) - fderiv ℝ γ₁ y (b3 k) / (2 * γ₁ y)) -
          (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x) - fderiv ℝ γ₂ y (b3 k) / (2 * γ₂ y)) := by
        dsimp only [da_r]; ring
      rw [hrw]
      exact (abs_sub _ _).trans ((add_le_add (h1.2 x y) (h2.2 x y)).trans_eq (by ring))
    have ht := fourier_tail_holder_bound_3D hR hRL (by positivity) (by positivity) hα hρ1
      (hdar_c k) (hdar_supp k) hbd hhl
    exact ⟨ht.1, ht.2.trans_eq (by dsimp only [K_tail]; ring)⟩
  have htail_dasq :
      Integrable (fun ζ : R3 => ‖𝓕 (fun x => (da_sq_r x : ℂ)) ζ‖ ^ 2) volume ∧
      Real.sqrt (∫ ζ in (Metric.closedBall (0 : R3) ρ)ᶜ,
        ‖𝓕 (fun x => (da_sq_r x : ℂ)) ζ‖ ^ 2) ≤ K_tail * (6 * (M₁ / c_min) * L_a) * ρ ^ (-α) := by
    have hbd : ∀ x, |da_sq_r x| ≤ 3 * (M₁ ^ 2 / (2 * c_min ^ 2)) := fun x => by
      dsimp only [da_sq_r]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ _k : Fin 3, (M₁ ^ 2 / (2 * c_min ^ 2)) := Finset.sum_le_sum fun k _ => by
            have h1 := (ha_prop hγ₁ hbnd₁ hgrad₁ hhol₁ k).1 x
            have h2 := (ha_prop hγ₂ hbnd₂ hgrad₂ hhol₂ k).1 x
            have hs1 : (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 ≤ (M₁ / (2 * c_min)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
            have hs2 : (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2 ≤ (M₁ / (2 * c_min)) ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
            have ha : |(fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 -
                (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2| ≤
                (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 +
                (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2 := by
              have h0 := abs_sub ((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2)
                ((fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2)
              rwa [abs_of_nonneg (sq_nonneg (fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x))),
                abs_of_nonneg (sq_nonneg (fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)))] at h0
            exact ha.trans ((add_le_add hs1 hs2).trans_eq (by ring))
        _ = _ := by simp
    have hhl : ∀ x y, |da_sq_r x - da_sq_r y| ≤ (6 * (M₁ / c_min) * L_a) * ‖x - y‖ ^ α :=
      fun x y => by
        have hrw : da_sq_r x - da_sq_r y = ∑ k : Fin 3,
            (((fderiv ℝ γ₁ x (b3 k) / (2 * γ₁ x)) ^ 2 - (fderiv ℝ γ₁ y (b3 k) / (2 * γ₁ y)) ^ 2) -
             ((fderiv ℝ γ₂ x (b3 k) / (2 * γ₂ x)) ^ 2 -
               (fderiv ℝ γ₂ y (b3 k) / (2 * γ₂ y)) ^ 2)) := by
          dsimp only [da_sq_r]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hrw]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hsq_hol : ∀ {γ : R3 → ℝ}, ContDiff ℝ 1 γ →
            (∀ z, c_min ≤ γ z ∧ γ z ≤ C_max) → (∀ z, ‖fderiv ℝ γ z‖ ≤ M₁) →
            (∀ u v, ‖fderiv ℝ γ u - fderiv ℝ γ v‖ ≤ L₁ * ‖u - v‖ ^ α) → ∀ k : Fin 3,
            |(fderiv ℝ γ x (b3 k) / (2 * γ x)) ^ 2 - (fderiv ℝ γ y (b3 k) / (2 * γ y)) ^ 2| ≤
              (M₁ / c_min) * L_a * ‖x - y‖ ^ α := fun {γ} hγ hb hgr hhl k => by
          have hp := ha_prop hγ hb hgr hhl k
          have hf : (fderiv ℝ γ x (b3 k) / (2 * γ x)) ^ 2 - (fderiv ℝ γ y (b3 k) / (2 * γ y)) ^ 2 =
              (fderiv ℝ γ x (b3 k) / (2 * γ x) + fderiv ℝ γ y (b3 k) / (2 * γ y)) *
              (fderiv ℝ γ x (b3 k) / (2 * γ x) - fderiv ℝ γ y (b3 k) / (2 * γ y)) := by ring
          rw [hf, abs_mul]
          have hadd : |fderiv ℝ γ x (b3 k) / (2 * γ x) + fderiv ℝ γ y (b3 k) / (2 * γ y)| ≤
              M₁ / c_min :=
            (abs_add_le _ _).trans ((add_le_add (hp.1 x) (hp.1 y)).trans_eq (by ring))
          exact (mul_le_mul hadd (hp.2 x y) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        calc _ ≤ ∑ _k : Fin 3, (2 * (M₁ / c_min) * L_a * ‖x - y‖ ^ α) :=
              Finset.sum_le_sum fun k _ => (abs_sub _ _).trans
                ((add_le_add (hsq_hol hγ₁ hbnd₁ hgrad₁ hhol₁ k)
                  (hsq_hol hγ₂ hbnd₂ hgrad₂ hhol₂ k)).trans_eq (by ring))
          _ = _ := by simp; ring
    have ht := fourier_tail_holder_bound_3D hR hRL (by positivity) (by positivity) hα hρ1
      hdasqr_c hdasqr_supp hbd hhl
    exact ⟨ht.1, ht.2.trans_eq (by dsimp only [K_tail]; ring)⟩
  obtain ⟨hi_Fφ, hL2_Fφ, hL2_Fdφ⟩ :=
    rough_phi_L2_bounds_3D hL hRL hc_min hM₁ hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂
  have hi_tot := (dist_liouville_plancherel_energy_identity_C1 hL hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂
    hbnd₁ hbnd₂).1
  set Bc : Set R3 := (Metric.closedBall (0 : R3) ρ)ᶜ
  have hBc_meas : MeasurableSet Bc := Metric.isClosed_closedBall.measurableSet.compl
  have hfd_zero_out : ∀ {γ : R3 → ℝ},
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∀ x, x ∉ boxSetND b3 L → fderiv ℝ γ x = 0 := fun hsp x hx =>
    hfd_zero_ball hsp x fun h => hx (closedBall_subset_boxSetND hRL b3 h)
  have hℓ_c1 : ContDiff ℝ 1 ℓ :=
    contDiff_const.mul ((hγ₁.log fun x => (hγ₁_pos x).ne').sub (hγ₂.log fun x => (hγ₂_pos x).ne'))
  have hσ_c1 : ContDiff ℝ 1 σ := by
    rw [contDiff_iff_contDiffAt]; intro x
    exact (Real.contDiffAt_sqrt (mul_pos (hγ₁_pos x) (hγ₂_pos x)).ne').comp x
      (hγ₁.mul hγ₂).contDiffAt
  have hφ_c1 : ContDiff ℝ 1 φ := Complex.ofRealCLM.contDiff.comp (hσ_c1.mul hℓ_c1)
  have hφ_zero : ∀ x, x ∉ boxSetND b3 L → φ x = 0 ∧ ∀ k, dirDeriv b3 k φ x = 0 := fun x hx => by
    have h1 : x ∉ tsupport (fun z => γ₁ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₁ h))
    have h2 : x ∉ tsupport (fun z => γ₂ z - 1) :=
      fun h => hx (closedBall_subset_boxSetND hRL b3 (hsupp₂ h))
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds h1,
        (isClosed_tsupport _).isOpen_compl.mem_nhds h2] with z hz1 hz2
      have e1 : γ₁ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) hz1
      have e2 : γ₂ z - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) hz2
      dsimp only [φ, ℓ]; rw [show γ₁ z = 1 by linarith, show γ₂ z = 1 by linarith]; simp
    refine ⟨hev.self_of_nhds, fun k => ?_⟩
    unfold dirDeriv; rw [hev.fderiv_eq]; simp
  have hi_term_k : ∀ k : Fin 3,
      Integrable (fun ζ : R3 => ‖𝓕 (dirDeriv b3 k φ) ζ‖ * ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖)
        volume := fun k => by
    have h1 : Integrable (dirDeriv b3 k φ) volume ∧ MemLp (dirDeriv b3 k φ) 2 volume :=
      integrable_and_memLp_of_cont_supp_box
        ((ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
          (hφ_c1.continuous_fderiv one_ne_zero))
        (fun x hx => (hφ_zero x hx).2 k)
    have h2 : Integrable (fun x => (da_r k x : ℂ)) volume ∧
        MemLp (fun x => (da_r k x : ℂ)) 2 volume :=
      integrable_and_memLp_of_cont_supp_box (Complex.continuous_ofReal.comp (hdar_c k))
        (fun x hx => by
          dsimp only [da_r]
          rw [hfd_zero_out hsupp₁ x hx, hfd_zero_out hsupp₂ x hx]; simp)
    have hi := (plancherel_inner_fourier_3D h1.1 h1.2 h2.1 h2.2).1.norm
    exact hi.congr (Eventually.of_forall fun ζ => by dsimp only; rw [norm_mul, Complex.norm_conj])
  have hi_term_sq :
      Integrable (fun ζ : R3 => ‖𝓕 φ ζ‖ * ‖𝓕 (fun x => (da_sq_r x : ℂ)) ζ‖) volume := by
    have h1 : Integrable φ volume ∧ MemLp φ 2 volume :=
      integrable_and_memLp_of_cont_supp_box hφ_c1.continuous (fun x hx => (hφ_zero x hx).1)
    have h2 : Integrable (fun x => (da_sq_r x : ℂ)) volume ∧
        MemLp (fun x => (da_sq_r x : ℂ)) 2 volume :=
      integrable_and_memLp_of_cont_supp_box (Complex.continuous_ofReal.comp hdasqr_c)
        (fun x hx => by
          dsimp only [da_sq_r]
          rw [hfd_zero_out hsupp₁ x hx, hfd_zero_out hsupp₂ x hx]; simp)
    have hi := (plancherel_inner_fourier_3D h1.1 h1.2 h2.1 h2.2).1.norm
    exact hi.congr (Eventually.of_forall fun ζ => by dsimp only; rw [norm_mul, Complex.norm_conj])
  have hpt_le : ∀ ζ ∈ Bc,
      ‖conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ ≤
        (∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k φ) ζ‖ * ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖) +
          ‖𝓕 φ ζ‖ * ‖𝓕 (fun x => (da_sq_r x : ℂ)) ζ‖ := fun ζ _ => by
    rw [dist_liouville_diff_fourier_decomp hL hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ ζ]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_neg, norm_mul, Complex.norm_conj]
    · rw [norm_mul, Complex.norm_conj]
  have hi_sum_k : IntegrableOn (fun ζ : R3 =>
      ∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k φ) ζ‖ * ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖) Bc volume :=
    integrable_finsetSum Finset.univ fun k _ => (hi_term_k k).integrableOn
  have hi_rhs : IntegrableOn (fun ζ : R3 =>
      (∑ k : Fin 3, ‖𝓕 (dirDeriv b3 k φ) ζ‖ * ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖) +
        ‖𝓕 φ ζ‖ * ‖𝓕 (fun x => (da_sq_r x : ℂ)) ζ‖) Bc volume :=
    hi_sum_k.add hi_term_sq.integrableOn
  have hmono := setIntegral_mono_on hi_tot.norm.integrableOn hi_rhs hBc_meas hpt_le
  rw [integral_add hi_sum_k hi_term_sq.integrableOn,
    integral_finsetSum _ fun k _ => (hi_term_k k).integrableOn] at hmono
  have hcs_k : ∀ k : Fin 3,
      ∫ ζ in Bc, ‖𝓕 (dirDeriv b3 k φ) ζ‖ * ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖ ≤
        2 * M_dφ * K_tail * L_a * ρ ^ (-α) := by
    intro k
    have h1_int : IntegrableOn (fun ζ : R3 => ‖𝓕 (dirDeriv b3 k φ) ζ‖ ^ 2) Bc volume :=
      (hL2_Fdφ k).1.integrableOn
    have hcs := integral_mul_le_sqrt_mul_sqrt_of_nonneg (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) h1_int (htail_da k).1.integrableOn (hi_term_k k).integrableOn
    have h1 : Real.sqrt (∫ ζ in Bc, ‖𝓕 (dirDeriv b3 k φ) ζ‖ ^ 2) ≤ M_dφ :=
      (Real.sqrt_le_sqrt (setIntegral_le_integral (hL2_Fdφ k).1
        (Eventually.of_forall fun _ => sq_nonneg _))).trans (hL2_Fdφ k).2
    exact hcs.trans
      ((mul_le_mul h1 (htail_da k).2 (Real.sqrt_nonneg _) hMdφ_nn).trans_eq (by ring))
  have hcs_sq : ∫ ζ in Bc, ‖𝓕 φ ζ‖ * ‖𝓕 (fun x => (da_sq_r x : ℂ)) ζ‖ ≤
      6 * M_φ * K_tail * (M₁ / c_min) * L_a * ρ ^ (-α) := by
    have h1_int : IntegrableOn (fun ζ : R3 => ‖𝓕 φ ζ‖ ^ 2) Bc volume := hi_Fφ.integrableOn
    have hcs := integral_mul_le_sqrt_mul_sqrt_of_nonneg (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _) h1_int htail_dasq.1.integrableOn hi_term_sq.integrableOn
    have h1 : Real.sqrt (∫ ζ in Bc, ‖𝓕 φ ζ‖ ^ 2) ≤ M_φ :=
      (Real.sqrt_le_sqrt (setIntegral_le_integral hi_Fφ
        (Eventually.of_forall fun _ => sq_nonneg _))).trans hL2_Fφ
    exact hcs.trans ((mul_le_mul h1 htail_dasq.2 (Real.sqrt_nonneg _) hMφ_nn).trans_eq (by ring))
  have hsum_k : ∑ k : Fin 3, ∫ ζ in Bc,
        ‖𝓕 (dirDeriv b3 k φ) ζ‖ * ‖𝓕 (fun x => (da_r k x : ℂ)) ζ‖ ≤
      6 * M_dφ * K_tail * L_a * ρ ^ (-α) := by
    calc _ ≤ ∑ _k : Fin 3, (2 * M_dφ * K_tail * L_a * ρ ^ (-α)) :=
          Finset.sum_le_sum fun k _ => hcs_k k
      _ = _ := by simp; ring
  exact hmono.trans ((add_le_add hsum_k hcs_sq).trans_eq (by ring))

private lemma rough_low_freq_energy_bound_3D {X : Set R3}
    {R L c_min C_max M₁ L₁ α δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1) (hδ0 : 0 < δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁)
    (hhol₁ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn_δ : ∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
      ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
        δ * Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
            Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))))
    (hW_pos : 0 < Real.log (1 / δ)) (hs1 : 1 ≤ Real.log (1 / δ) / (8 * L))
    (hπρ_le_s : Real.pi * (Real.log (1 / δ) / (8 * L)) ^ ((4 * α - 2) / (2 * α + 7)) ≤
      Real.log (1 / δ) / (8 * L))
    (hRh : R + Real.sqrt 3 * (Real.log (1 / δ) / (8 * L))⁻¹ < L / 2)
    (hcontr : roughCgoContrConst3D L c_min M₁ L₁ α *
      (Real.log (1 / δ) / (8 * L)) ^ (-α) ≤ 1 / 2) :
    let W := Real.log (1 / δ)
    let s := W / (8 * L)
    let ρ := s ^ ((4 * α - 2) / (2 * α + 7))
    let θ := α * (2 * α - 1) / (2 * α + 7)
    let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
    let σ : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
    let φ : R3 → ℂ := fun x => ((σ x * ℓ x : ℝ) : ℂ)
    let M_φ := L ^ (3 / 2 : ℝ) * (C_max ^ 2 / (2 * c_min))
    let A_low := (3 / (32 * L ^ 3)) * roughCgoH1FactorConst3D L c_min M₁ L₁ α +
      2 * roughDtNRemConst3D L c_min M₁ L₁ α
    ∫ ζ in Metric.closedBall (0 : R3) ρ,
        ‖conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ ≤
      M_φ * Real.sqrt (unitBallVol 3) * A_low * s ^ (-(2 * θ)) := by
  intro W s ρ θ ℓ σ φ M_φ A_low
  have hL : 0 < L := by linarith
  have hs : 0 < s := by linarith
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hs1 (div_nonneg (by linarith) (by linarith))
  have hρ : 0 < ρ := by linarith
  have hsupp₁' : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R := hsupp₁.trans hXsub
  have hsupp₂' : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R := hsupp₂.trans hXsub
  set C_h1 := roughCgoH1FactorConst3D L c_min M₁ L₁ α
  set C_rem := roughDtNRemConst3D L c_min M₁ L₁ α
  have hCh1_nn : 0 ≤ C_h1 := roughCgoH1FactorConst3D_nonneg hL hc_min hM₁ hL₁
  have hCrem_nn : 0 ≤ C_rem := roughDtNRemConst3D_nonneg hL hc_min hM₁ hL₁
  have hAlow_nn : 0 ≤ A_low := by positivity
  have hi_tot := (dist_liouville_plancherel_energy_identity_C1 hL hRL hc_min hγ₁ hγ₂
    hsupp₁' hsupp₂' hbnd₁ hbnd₂).1
  obtain ⟨hi_Fφ, hL2_Fφ, _⟩ :=
    rough_phi_L2_bounds_3D hL hRL hc_min hM₁ hγ₁ hγ₂ hsupp₁' hsupp₂' hbnd₁ hbnd₂ hgrad₁ hgrad₂
  set B : Set R3 := Metric.closedBall (0 : R3) ρ
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hD_ball : ∀ ζ ∈ B,
      ‖distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ‖ ≤
        A_low * ρ ^ 2 * s ^ (1 - 2 * α) := fun ζ hζ => by
    rw [Metric.mem_closedBall, dist_zero_right] at hζ
    have hζs : Real.pi * ‖ζ‖ ≤ s :=
      (mul_le_mul_of_nonneg_left hζ Real.pi_pos.le).trans hπρ_le_s
    have hbd := rough_weak_dtn_to_dist_fourier_3D hR hXsub hRL hc_min hM₁ hL₁ hα_lo hα_hi hδ0.le
      hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hhol₁ hhol₂ hdtn_δ ζ hs1 hζs hRh hcontr
    set β := cgoBetaND ((2 * Real.pi) • ζ) s
    have hβ_le : β ≤ 2 * s := by
      dsimp only [β]; unfold cgoBetaND
      rw [Real.sqrt_le_left (by positivity)]
      have hξs : ‖(2 * Real.pi) • ζ‖ ≤ 2 * s := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith
      have h1 : ‖(2 * Real.pi) • ζ‖ ^ 2 ≤ (2 * s) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hξs 2
      nlinarith
    have hexp := rough_exp_decay_s2_le_inv_W hL hδ0 rfl hW_pos (cgoBetaND_pos _ hs).le hβ_le
    have hW_to_s : (3 / (4 * L ^ 2)) * W⁻¹ = (3 / (32 * L ^ 3)) * s⁻¹ := by
      dsimp only [s]; field_simp [hL.ne', hW_pos.ne']; ring
    have hs_inv_le : s⁻¹ ≤ s ^ (1 - 2 * α) := by
      rw [← Real.rpow_neg_one s]
      exact Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
    have h1_le_ρ2 : (1 : ℝ) ≤ ρ ^ 2 := by nlinarith
    have h1ζ_le : 1 + ‖ζ‖ ^ 2 ≤ 2 * ρ ^ 2 := by
      have h2 : ‖ζ‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hζ 2
      linarith
    have ht1 : δ * C_h1 * s ^ 2 * Real.exp (Real.sqrt 3 * L * β) ≤
        (3 / (32 * L ^ 3)) * C_h1 * ρ ^ 2 * s ^ (1 - 2 * α) := by
      calc δ * C_h1 * s ^ 2 * Real.exp (Real.sqrt 3 * L * β)
          = C_h1 * (δ * s ^ 2 * Real.exp (Real.sqrt 3 * L * β)) := by ring
        _ ≤ C_h1 * ((3 / (4 * L ^ 2)) * W⁻¹) := mul_le_mul_of_nonneg_left hexp hCh1_nn
        _ = (3 / (32 * L ^ 3)) * C_h1 * s⁻¹ := by rw [hW_to_s]; ring
        _ ≤ (3 / (32 * L ^ 3)) * C_h1 * s ^ (1 - 2 * α) :=
            mul_le_mul_of_nonneg_left hs_inv_le (by positivity)
        _ ≤ (3 / (32 * L ^ 3)) * C_h1 * ρ ^ 2 * s ^ (1 - 2 * α) := by
            have h := mul_le_mul_of_nonneg_left h1_le_ρ2
              (show 0 ≤ (3 / (32 * L ^ 3)) * C_h1 by positivity)
            rw [mul_one] at h
            exact mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hs.le _)
    have ht2 : C_rem * (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) ≤
        2 * C_rem * ρ ^ 2 * s ^ (1 - 2 * α) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1ζ_le hCrem_nn)
        (Real.rpow_nonneg hs.le _)).trans_eq (by ring)
    calc ‖distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ‖
        ≤ δ * C_h1 * s ^ 2 * Real.exp (Real.sqrt 3 * L * β) +
            C_rem * (1 + ‖ζ‖ ^ 2) * s ^ (1 - 2 * α) := hbd
      _ ≤ (3 / (32 * L ^ 3)) * C_h1 * ρ ^ 2 * s ^ (1 - 2 * α) +
            2 * C_rem * ρ ^ 2 * s ^ (1 - 2 * α) := add_le_add ht1 ht2
      _ = A_low * ρ ^ 2 * s ^ (1 - 2 * α) := by dsimp only [A_low]; ring
  have hpt : ∀ ζ ∈ B,
      ‖conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ ≤
        (A_low * ρ ^ 2 * s ^ (1 - 2 * α)) * ‖𝓕 φ ζ‖ := fun ζ hζ => by
    rw [norm_mul, Complex.norm_conj, mul_comm]
    exact mul_le_mul_of_nonneg_right (hD_ball ζ hζ) (norm_nonneg _)
  have h1_int : IntegrableOn (fun _ : R3 => (1 : ℝ)) B volume :=
    integrableOn_const (by rw [volume_closedBall_Rd 3 0 hρ.le]; exact ENNReal.ofReal_ne_top)
  have hφ_B_int : IntegrableOn (fun ζ : R3 => ‖𝓕 φ ζ‖) B volume := by
    have hle : ∀ ζ ∈ B, ‖𝓕 φ ζ‖ ≤ 1 + ‖𝓕 φ ζ‖ ^ 2 := fun ζ _ => by
      nlinarith [sq_nonneg (‖𝓕 φ ζ‖ - 1 / 2)]
    refine (h1_int.add hi_Fφ.integrableOn).mono'
      (by
        have h := hi_Fφ.aestronglyMeasurable.restrict (s := B)
        have hsq : (fun ζ => ‖𝓕 φ ζ‖) = fun ζ => Real.sqrt (‖𝓕 φ ζ‖ ^ 2) :=
          funext fun ζ => (Real.sqrt_sq (norm_nonneg _)).symm
        rw [hsq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable h)
      ((ae_restrict_mem hB_meas).mono fun ζ hζ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]; exact hle ζ hζ)
  have h1_sq_int : IntegrableOn (fun _ : R3 => (1 : ℝ) ^ 2) B volume := by
    simpa only [one_pow] using h1_int
  have h1φ_int : IntegrableOn (fun ζ : R3 => (1 : ℝ) * ‖𝓕 φ ζ‖) B volume := by
    simpa only [one_mul] using hφ_B_int
  have hcs := integral_mul_le_sqrt_mul_sqrt_of_nonneg (fun _ => zero_le_one)
    (fun _ => norm_nonneg _) h1_sq_int hi_Fφ.integrableOn h1φ_int
  simp only [one_mul, one_pow] at hcs
  have hvolB : ∫ _ζ in B, (1 : ℝ) = unitBallVol 3 * ρ ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_closedBall_Rd 3 0 hρ.le,
      ENNReal.toReal_ofReal (mul_nonneg (unitBallVol_pos 3).le (pow_nonneg hρ.le 3))]
  have hφB_le : Real.sqrt (∫ ζ in B, ‖𝓕 φ ζ‖ ^ 2) ≤ M_φ :=
    (Real.sqrt_le_sqrt (setIntegral_le_integral hi_Fφ
      (Eventually.of_forall fun _ => sq_nonneg _))).trans hL2_Fφ
  have hρ_pow : Real.sqrt (ρ ^ 3) * ρ ^ 2 * s ^ (1 - 2 * α) = s ^ (-(2 * θ)) := by
    have hsq : Real.sqrt (ρ ^ 3) = ρ ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ρ 3, ← Real.rpow_mul hρ.le]; norm_num
    rw [hsq, ← Real.rpow_natCast ρ 2, ← Real.rpow_add hρ]
    dsimp only [ρ, θ]
    rw [← Real.rpow_mul hs.le, ← Real.rpow_add hs]
    congr 1
    have hne : 2 * α + 7 ≠ 0 := by linarith
    field_simp [hne]; ring
  calc ∫ ζ in B, ‖conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖
      ≤ ∫ ζ in B, (A_low * ρ ^ 2 * s ^ (1 - 2 * α)) * ‖𝓕 φ ζ‖ :=
        setIntegral_mono_on hi_tot.norm.integrableOn (hφ_B_int.const_mul _) hB_meas hpt
    _ = (A_low * ρ ^ 2 * s ^ (1 - 2 * α)) * ∫ ζ in B, ‖𝓕 φ ζ‖ := integral_const_mul _ _
    _ ≤ (A_low * ρ ^ 2 * s ^ (1 - 2 * α)) *
          (Real.sqrt (unitBallVol 3 * ρ ^ 3) * M_φ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [hvolB] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left hφB_le (Real.sqrt_nonneg _))
    _ = M_φ * Real.sqrt (unitBallVol 3) * A_low * (Real.sqrt (ρ ^ 3) * ρ ^ 2 * s ^ (1 - 2 * α))
        := by rw [Real.sqrt_mul (unitBallVol_pos 3).le]; ring
    _ = M_φ * Real.sqrt (unitBallVol 3) * A_low * s ^ (-(2 * θ)) := by rw [hρ_pow]

/-- **End-to-End Rough `C^{1,α}` 3D Calderón Explicit Logarithmic Stability Directly from Weak
`H¹(Q_L)` Conormal DtN Operator Norm (`1 / 2 < α ≤ 1`, ZERO Second Derivatives, ZERO `hstab_moll`
Black Box, ZERO Extra `H^α` Potential Assumption!):**
For any `C^{1,α}` conductivities `γ₁, γ₂ : ℝ³ → ℝ` (`1/2 < α ≤ 1`) with `γ_j = 1` outside
`X ⊆ closedBall 0 R` (`2 R < L`), `c_min ≤ γ_j ≤ C_max`, `‖Dγ_j‖ ≤ M₁`,
`‖Dγ_j(x) - Dγ_j(y)‖ ≤ L₁ ‖x - y‖^α`, if the weak `H¹(Q_L)` conormal DtN operator norm satisfies
`‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ` for sufficiently small `δ > 0`, then:
`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ roughCalderonEndToEndLogConst3D L c_min C_max M₁ L₁ α *
  (log(1 / δ))^{-(α (2 α - 1) / (2 α + 7))}`! -/
theorem rough_c1_alpha_calderon_log_stability_3D_H1 {X : Set R3}
    {R L c_min C_max M₁ L₁ α δ : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁ : 0 ≤ M₁) (hL₁ : 0 ≤ L₁)
    (hα_lo : 1 / 2 < α) (hα_hi : α ≤ 1) (hδ0 : 0 < δ)
    (hδ_small : max (Real.exp (8 * L * Real.pi ^ 2))
      (max (Real.exp (32 * L * Real.sqrt 3 / (L - 2 * R)))
        (Real.exp (8 * L * (2 * roughCgoContrConst3D L c_min M₁ L₁ α) ^ (1 / α)))) ≤ 1 / δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (hgrad₂ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁)
    (hhol₁ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hhol₂ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α)
    (hdtn_δ : ∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
      ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
        δ * Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
            Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))))) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      roughCalderonEndToEndLogConst3D L c_min C_max M₁ L₁ α *
        (Real.log (1 / δ)) ^ (-(α * (2 * α - 1) / (2 * α + 7))) := by
  have hL : 0 < L := by linarith
  have hα : 0 < α := by linarith
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hsupp₁' : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R := hsupp₁.trans hXsub
  have hsupp₂' : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R := hsupp₂.trans hXsub
  set W : ℝ := Real.log (1 / δ)
  have hlog1 : 8 * L * Real.pi ^ 2 ≤ W := by
    have h := (le_max_left _ _).trans hδ_small
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  have hlog2 : 32 * L * Real.sqrt 3 / (L - 2 * R) ≤ W := by
    have h := ((le_max_left _ _).trans (le_max_right _ _)).trans hδ_small
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  have hlog3 : 8 * L * (2 * roughCgoContrConst3D L c_min M₁ L₁ α) ^ (1 / α) ≤ W := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans hδ_small
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h
  have hW_pos : 0 < W := lt_of_lt_of_le (by positivity) hlog1
  set s : ℝ := W / (8 * L)
  have hs_pi2 : Real.pi ^ 2 ≤ s := by
    dsimp only [s]; rw [le_div_iff₀ (by positivity)]; linarith
  have hs1 : 1 ≤ s := by nlinarith [Real.pi_gt_three]
  have hs : 0 < s := by linarith
  set ρ : ℝ := s ^ ((4 * α - 2) / (2 * α + 7))
  set θ : ℝ := α * (2 * α - 1) / (2 * α + 7)
  have hρ1 : 1 ≤ ρ := Real.one_le_rpow hs1 (div_nonneg (by linarith) (by linarith))
  have hρ : 0 < ρ := by linarith
  have hπρ_le_s : Real.pi * ρ ≤ s := by
    have hexp_le : (4 * α - 2) / (2 * α + 7) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]; linarith
    have hρ_le : ρ ≤ Real.sqrt s := by
      dsimp only [ρ]; rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hs1 hexp_le
    have hπ_le : Real.pi ≤ Real.sqrt s := (Real.le_sqrt Real.pi_pos.le hs.le).mpr hs_pi2
    calc Real.pi * ρ ≤ Real.sqrt s * Real.sqrt s :=
          mul_le_mul hπ_le hρ_le hρ.le (Real.sqrt_nonneg _)
      _ = s := Real.mul_self_sqrt hs.le
  have hRh : R + Real.sqrt 3 * s⁻¹ < L / 2 := by
    have h1 : 4 * Real.sqrt 3 / (L - 2 * R) ≤ s := by
      dsimp only [s]; rw [le_div_iff₀ (by positivity)]
      have hmul : 4 * Real.sqrt 3 / (L - 2 * R) * (8 * L) = 32 * L * Real.sqrt 3 / (L - 2 * R) :=
        by ring
      linarith
    have h2 : 4 * Real.sqrt 3 ≤ s * (L - 2 * R) := (div_le_iff₀ (by linarith)).mp h1
    have h3 : Real.sqrt 3 * s⁻¹ ≤ (L - 2 * R) / 4 := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hs (by norm_num : (0 : ℝ) < 4)]; linarith
    linarith
  have hcontr : roughCgoContrConst3D L c_min M₁ L₁ α * s ^ (-α) ≤ 1 / 2 := by
    set C_c := roughCgoContrConst3D L c_min M₁ L₁ α
    have hCc_nn : 0 ≤ C_c := roughCgoContrConst3D_nonneg hc_min hM₁ hL₁
    by_cases hC0 : C_c = 0
    · rw [hC0, zero_mul]; norm_num
    · have h1 : (2 * C_c) ^ (1 / α) ≤ s := by
        dsimp only [s]; rw [le_div_iff₀ (by positivity)]; linarith
      have h2 : 2 * C_c ≤ s ^ α := by
        have h2c : 0 ≤ 2 * C_c := mul_nonneg zero_le_two hCc_nn
        have := Real.rpow_le_rpow (Real.rpow_nonneg h2c _) h1 hα.le
        rw [← Real.rpow_mul h2c, one_div_mul_cancel hα.ne', Real.rpow_one] at this
        exact this
      rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hs α)]
      linarith
  let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
  let σ : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
  let φ : R3 → ℂ := fun x => ((σ x * ℓ x : ℝ) : ℂ)
  set C_h1 := roughCgoH1FactorConst3D L c_min M₁ L₁ α
  set C_rem := roughDtNRemConst3D L c_min M₁ L₁ α
  set A_low := (3 / (32 * L ^ 3)) * C_h1 + 2 * C_rem
  set M_φ := L ^ (3 / 2 : ℝ) * (C_max ^ 2 / (2 * c_min))
  set M_dφ := L ^ (3 / 2 : ℝ) * (M₁ * C_max / c_min) * (1 + C_max / (2 * c_min))
  set L_a := L₁ / (2 * c_min) + M₁ * (M₁ + C_max) / (2 * c_min ^ 2)
  set K_tail := 2 * (1 + 35 * Real.sqrt 3 / (32 * Real.pi)) * (L + 4) ^ (3 / 2 : ℝ) *
    (Real.sqrt 3) ^ α
  have hCh1_nn : 0 ≤ C_h1 := roughCgoH1FactorConst3D_nonneg hL hc_min hM₁ hL₁
  have hCrem_nn : 0 ≤ C_rem := roughDtNRemConst3D_nonneg hL hc_min hM₁ hL₁
  have hAlow_nn : 0 ≤ A_low := by positivity
  obtain ⟨hi_tot, hpl_eq⟩ := dist_liouville_plancherel_energy_identity_C1 hL hRL hc_min hγ₁ hγ₂
    hsupp₁' hsupp₂' hbnd₁ hbnd₂
  set B : Set R3 := Metric.closedBall (0 : R3) ρ
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hlow : ∫ ζ in B,
        ‖conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ ≤
      M_φ * Real.sqrt (unitBallVol 3) * A_low * s ^ (-(2 * θ)) :=
    rough_low_freq_energy_bound_3D hR hXsub hRL hc_min hM₁ hL₁ hα_lo hα_hi hδ0 hγ₁ hγ₂
      hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hhol₁ hhol₂ hdtn_δ hW_pos hs1 hπρ_le_s hRh hcontr
  have hhigh : ∫ ζ in Bᶜ,
        ‖conj (𝓕 φ ζ) * (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ ≤
      (6 * M_dφ * K_tail * L_a + 6 * M_φ * K_tail * (M₁ / c_min) * L_a) * s ^ (-(2 * θ)) := by
    have h1 := rough_high_freq_energy_bound_3D hR hRL hc_min hM₁ hL₁ hα hα_hi hρ1 hγ₁ hγ₂
      hsupp₁' hsupp₂' hbnd₁ hbnd₂ hgrad₁ hgrad₂ hhol₁ hhol₂
    have hpow : ρ ^ (-α) = s ^ (-(2 * θ)) := by
      dsimp only [ρ, θ]
      rw [← Real.rpow_mul hs.le]
      congr 1; field_simp [show 2 * α + 7 ≠ 0 by linarith]; ring
    exact h1.trans_eq (by rw [hpow])
  set C_E : ℝ := M_φ * Real.sqrt (unitBallVol 3) * A_low +
    6 * M_dφ * K_tail * L_a + 6 * M_φ * K_tail * (M₁ / c_min) * L_a
  have hCE_nn : 0 ≤ C_E := by
    have hu : 0 ≤ unitBallVol 3 := (unitBallVol_pos 3).le
    have hMφ : 0 ≤ M_φ := by positivity
    have hMdφ : 0 ≤ M_dφ := by positivity
    have hLa : 0 ≤ L_a := by positivity
    have hKt : 0 ≤ K_tail := by positivity
    dsimp only [C_E]; positivity
  have hE_le : ∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 ≤
      C_E * ((8 * L) ^ θ * W ^ (-θ)) ^ 2 := by
    have hE_nn : 0 ≤ ∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 :=
      setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ =>
        mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hE_eq : ∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 =
        ‖∫ ζ : R3, conj (𝓕 φ ζ) *
          (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ := by
      rw [hpl_eq, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE_nn]
    have hpow_s : s ^ (-(2 * θ)) = ((8 * L) ^ θ * W ^ (-θ)) ^ 2 := by
      dsimp only [s]
      rw [div_eq_mul_inv, Real.mul_rpow hW_pos.le (by positivity),
        Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
        mul_pow, ← Real.rpow_natCast ((8 * L) ^ θ) 2, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast (W ^ (-θ)) 2, ← Real.rpow_mul hW_pos.le]
      push_cast; ring_nf
    calc ∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2
        = ‖∫ ζ : R3, conj (𝓕 φ ζ) *
            (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ := hE_eq
      _ ≤ ∫ ζ : R3, ‖conj (𝓕 φ ζ) *
            (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ :=
          norm_integral_le_integral_norm _
      _ = (∫ ζ in B, ‖conj (𝓕 φ ζ) *
              (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖) +
            ∫ ζ in Bᶜ, ‖conj (𝓕 φ ζ) *
              (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ)‖ :=
          (integral_add_compl hB_meas hi_tot.norm).symm
      _ ≤ C_E * s ^ (-(2 * θ)) := (add_le_add hlow hhigh).trans_eq (by dsimp only [C_E]; ring)
      _ = C_E * ((8 * L) ^ θ * W ^ (-θ)) ^ 2 := by rw [hpow_s]
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hℓ_c1 : ContDiff ℝ 1 ℓ :=
    contDiff_const.mul ((hγ₁.log fun x => (hγ₁_pos x).ne').sub (hγ₂.log fun x => (hγ₂_pos x).ne'))
  have hσ_c : Continuous σ := (hγ₁.continuous.mul hγ₂.continuous).sqrt
  have hgrad_c : Continuous (fun x => ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2) :=
    continuous_finsetSum _ fun k _ =>
      ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
        (hℓ_c1.continuous_fderiv one_ne_zero)).pow 2
  have hgrad_le : ∫ x in boxSetND b3 L, ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 ≤
      c_min⁻¹ * ∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 := by
    rw [← div_eq_inv_mul, le_div_iff₀ hc_min, mul_comm, ← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_boxSetND_real_3D L (continuous_const.mul hgrad_c))
      (integrableOn_boxSetND_real_3D L (hσ_c.mul hgrad_c)) (measurableSet_boxSetND b3 L)
      fun x _ => mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    dsimp only [σ]
    rw [Real.le_sqrt hc_min.le (mul_pos (hγ₁_pos x) (hγ₂_pos x)).le]
    nlinarith [(hbnd₁ x).1, (hbnd₂ x).1]
  have hℓ_bdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      ℓ (boxPoint b3 j (L / 2) y) = 0 ∧ ℓ (boxPoint b3 j (-L / 2) y) = 0 := fun j y _ => by
    have hloc : ∀ t : ℝ, |t| = L / 2 → ℓ (boxPoint b3 j t y) = 0 := fun t ht => by
      have hnot : boxPoint b3 j t y ∉ Metric.closedBall (0 : R3) R := fun hb => by
        rw [Metric.mem_closedBall, dist_zero_right] at hb
        have hcs : |⟪b3 j, boxPoint b3 j t y⟫| ≤ R := by
          calc |⟪b3 j, boxPoint b3 j t y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j t y‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖boxPoint b3 j t y‖ := by rw [b3.orthonormal.1 j, one_mul]
            _ ≤ R := hb
        rw [boxPoint_inner_same, ht] at hcs; linarith
      have e1 : γ₁ (boxPoint b3 j t y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) (fun h => hnot (hsupp₁' h))
      have e2 : γ₂ (boxPoint b3 j t y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) (fun h => hnot (hsupp₂' h))
      dsimp only [ℓ]; rw [show γ₁ (boxPoint b3 j t y) = 1 by linarith,
        show γ₂ (boxPoint b3 j t y) = 1 by linarith]; simp
    exact ⟨hloc (L / 2) (abs_of_pos (by linarith)),
      hloc (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  have hγ_le_ℓ : ∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2 ≤
      (4 * C_max ^ 2) * ∫ x in boxSetND b3 L, (ℓ x) ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (integrableOn_boxSetND_real_3D L ((hγ₁.continuous.sub hγ₂.continuous).pow 2))
      (integrableOn_boxSetND_real_3D L (continuous_const.mul (hℓ_c1.continuous.pow 2)))
      (measurableSet_boxSetND b3 L) fun x _ => ?_
    have h1 := abs_sub_le_mul_abs_log_sub (hγ₁_pos x) (hγ₂_pos x) (hbnd₁ x).2 (hbnd₂ x).2
    have h2 : (γ₁ x - γ₂ x) ^ 2 ≤ (C_max * |Real.log (γ₁ x) - Real.log (γ₂ x)|) ^ 2 := by
      rw [← sq_abs (γ₁ x - γ₂ x)]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h2.trans_eq ?_
    dsimp only [ℓ]; rw [mul_pow, sq_abs]; ring
  have hsq_final : ∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2 ≤
      (roughCalderonEndToEndLogConst3D L c_min C_max M₁ L₁ α * W ^ (-θ)) ^ 2 := by
    have hpoinc := box_poincare_ineq_C1_3D hL hℓ_c1 hℓ_bdry
    have hchain : ∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2 ≤
        ((L ^ 2 * C_max ^ 2 / (3 * c_min)) * C_E) * ((8 * L) ^ θ * W ^ (-θ)) ^ 2 := by
      calc ∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2
          ≤ (4 * C_max ^ 2) * ((L ^ 2 / 12) *
              ∫ x in boxSetND b3 L, ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2) :=
            hγ_le_ℓ.trans (mul_le_mul_of_nonneg_left hpoinc (by positivity))
        _ ≤ (4 * C_max ^ 2) * ((L ^ 2 / 12) *
              (c_min⁻¹ * ∫ x in boxSetND b3 L, σ x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_le (by positivity))
              (by positivity)
        _ ≤ (4 * C_max ^ 2) * ((L ^ 2 / 12) *
              (c_min⁻¹ * (C_E * ((8 * L) ^ θ * W ^ (-θ)) ^ 2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hE_le (by positivity)) (by positivity)) (by positivity)
        _ = ((L ^ 2 * C_max ^ 2 / (3 * c_min)) * C_E) * ((8 * L) ^ θ * W ^ (-θ)) ^ 2 := by
            rw [div_eq_mul_inv (L ^ 2 * C_max ^ 2), mul_inv]; ring
    refine hchain.trans_eq ?_
    have hconst_eq : roughCalderonEndToEndLogConst3D L c_min C_max M₁ L₁ α =
        Real.sqrt ((L ^ 2 * C_max ^ 2 / (3 * c_min)) * C_E) * (8 * L) ^ θ := rfl
    rw [hconst_eq,
      show (Real.sqrt ((L ^ 2 * C_max ^ 2 / (3 * c_min)) * C_E) * (8 * L) ^ θ * W ^ (-θ)) ^ 2 =
        (Real.sqrt ((L ^ 2 * C_max ^ 2 / (3 * c_min)) * C_E)) ^ 2 *
          ((8 * L) ^ θ * W ^ (-θ)) ^ 2 by ring,
      Real.sq_sqrt (mul_nonneg (by positivity) hCE_nn)]
  have hconst_nn : 0 ≤ roughCalderonEndToEndLogConst3D L c_min C_max M₁ L₁ α :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (by positivity) _)
  exact (Real.sqrt_le_sqrt hsq_final).trans_eq
    (Real.sqrt_sq (mul_nonneg hconst_nn (Real.rpow_nonneg hW_pos.le _)))

/-- **End-to-End Rough `C^{1,α}` 3D Calderón Capstone (`1 / 2 < α ≤ 1`):**
Bundles both genuine rough `C^{1,α}` 3D global uniqueness directly from `HasEqualWeakH1AnisoDtN`
and explicit closed-form logarithmic stability directly from `‖Λ_{γ₁} - Λ_{γ₂}‖_{H¹ → (H¹)^*} ≤ δ`
— ZERO second derivatives on `γ₁, γ₂`, ZERO `hdata` scattering-transform assumption, ZERO
`hstab_moll` black-box assumption, ZERO extra `H^α` potential assumption, and ZERO `C²` Dirichlet
solver assumption! -/
theorem rough_calderon_end_to_end_3D_capstone :
    (∀ {X : Set R3} {R L c_min C_max L₁ α : ℝ}
      (_ : 0 < R) (_ : X ⊆ Metric.closedBall (0 : R3) R)
      (hRL : 2 * R < L) (hc_min : 0 < c_min) (_ : 0 ≤ L₁)
      (_ : 1 / 2 < α) (_ : α ≤ 1)
      {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
      (_ : tsupport (fun x => γ₁ x - 1) ⊆ X) (_ : tsupport (fun x => γ₂ x - 1) ⊆ X)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
      (_ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
      (_ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α),
      HasEqualWeakH1AnisoDtN (by linarith : 0 < L) hc_min
        (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
      γ₁ = γ₂) ∧
    (∀ {X : Set R3} {R L c_min C_max M₁ L₁ α δ : ℝ}
      (_ : 0 < R) (_ : X ⊆ Metric.closedBall (0 : R3) R)
      (hRL : 2 * R < L) (hc_min : 0 < c_min) (_ : 0 ≤ M₁) (_ : 0 ≤ L₁)
      (_ : 1 / 2 < α) (_ : α ≤ 1) (_ : 0 < δ)
      (_ : max (Real.exp (8 * L * Real.pi ^ 2))
        (max (Real.exp (32 * L * Real.sqrt 3 / (L - 2 * R)))
          (Real.exp (8 * L * (2 * roughCgoContrConst3D L c_min M₁ L₁ α) ^ (1 / α)))) ≤ 1 / δ)
      {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
      (_ : tsupport (fun x => γ₁ x - 1) ⊆ X) (_ : tsupport (fun x => γ₂ x - 1) ⊆ X)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
      (_ : ∀ z : R3, ‖fderiv ℝ γ₁ z‖ ≤ M₁) (_ : ∀ z : R3, ‖fderiv ℝ γ₂ z‖ ≤ M₁)
      (_ : ∀ x y : R3, ‖fderiv ℝ γ₁ x - fderiv ℝ γ₁ y‖ ≤ L₁ * ‖x - y‖ ^ α)
      (_ : ∀ x y : R3, ‖fderiv ℝ γ₂ x - fderiv ℝ γ₂ y‖ ≤ L₁ * ‖x - y‖ ^ α),
      (∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
        ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
            (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
            (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
          weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
            (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
            (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
          δ * Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
              Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))))) →
      Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
        roughCalderonEndToEndLogConst3D L c_min C_max M₁ L₁ α *
          (Real.log (1 / δ)) ^ (-(α * (2 * α - 1) / (2 * α + 7)))) := by
  refine ⟨?_, ?_⟩
  · intro X R L c_min C_max L₁ α hR hXsub hRL hc_min hL₁ hα_lo hα_hi γ₁ γ₂ hγ₁ hγ₂
      hsupp₁ hsupp₂ hbnd₁ hbnd₂ hhol₁ hhol₂ hdtn
    exact rough_c1_alpha_calderon_uniqueness_3D_H1 hR hXsub hRL hc_min hL₁ hα_lo hα_hi
      hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hhol₁ hhol₂ hdtn
  · intro X R L c_min C_max M₁ L₁ α δ hR hXsub hRL hc_min hM₁ hL₁ hα_lo hα_hi hδ0 hδ_small
      γ₁ γ₂ hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hhol₁ hhol₂ hdtn_δ
    exact rough_c1_alpha_calderon_log_stability_3D_H1 hR hXsub hRL hc_min hM₁ hL₁ hα_lo hα_hi
      hδ0 hδ_small hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hhol₁ hhol₂ hdtn_δ

end RoughCalderonUniquenessAndStability3D

end MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D
