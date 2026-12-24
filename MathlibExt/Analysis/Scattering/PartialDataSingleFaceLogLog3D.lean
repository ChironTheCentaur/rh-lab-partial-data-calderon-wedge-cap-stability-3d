/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

/-!
# Log-log stability for single-face Calderón from a log-type partial-to-full loss (AH89, rung 2c)

Rung 2 of AH89 targets log-log stability of single-face partial-data Calderón in 3D.
**The dispatched form `‖γ₁ - γ₂‖_{L^∞} ≤ C (log log 1/ε)^{-α}` with no a priori bound is false**;
every published proof (Heck–Wang 2006; Lai, arXiv 1304.2250; Caro–Dos Santos Ferreira–Ruiz,
arXiv 1405.1217) assumes an a priori smoothness bound and its constant depends on it. Here the
a priori bounds are exactly those of the full-data theorem used: `C²` conductivities equal to `1`
outside a ball, `[c_min, C_max]` bounds, `‖∇γ‖ ≤ M₁` on the cube, `‖q‖_∞ ≤ M` for the Liouville
potentials, and an `H^α` bound `S_H` on them. The conclusion is in `L²(Q_L)`, not `L^∞`.

This file is the composition step (c) of the rung-2 route. Steps (a) boundary quantitative unique
continuation from the face and (b) the partial-data-to-full-data transfer are expected to
produce a **log-type loss**: the full weak `H¹(Q_L)` DtN pairing difference is at most
`lossDist C₁ μ ε = C₁ (log (1 / ε))^{-μ}` times the `H¹` norms, where `ε` is the partial-data
distance. That loss is the hypothesis `hloss` here, not proved in this file. Composing it with the
full-data log stability `calderon_end_to_end_log_stability_3D_H1` gives

`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ K (μ / 2)^{-κ} (log log (1 / ε))^{-κ}`, `κ = 2α / (2α + 3)`,

with `K = endToEndCalderonLogConst3D L c_min C_max M₁ M S_H` explicit.

## Main results

* `log_inv_lossDist_ge`: `log (1 / lossDist) ≥ (μ / 2) log log (1 / ε)` once
  `log log (1 / ε) ≥ 2 log C₁ / μ`.
* `rpow_log_inv_lossDist_le`: then
  `(log (1 / δ))^{-κ} ≤ (μ/2)^{-κ} (log log (1/ε))^{-κ}`.
* `single_face_loglog_stability_of_partial_to_full_loss_3D_H1`: the composed log-log bound.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D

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
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D

/-- The full-data DtN distance left after a log-type partial-to-full loss:
`C₁ (log (1 / ε))^{-μ}`, `ε` the partial-data distance. -/
noncomputable def lossDist (C₁ μ ε : ℝ) : ℝ := C₁ * Real.log (1 / ε) ^ (-μ)

theorem log_inv_lossDist_ge {C₁ μ ε : ℝ} (hC₁ : 1 ≤ C₁) (hμ : 0 < μ) (hε : 0 < ε) (hε1 : ε < 1)
    (hbig : 2 * Real.log C₁ / μ ≤ Real.log (Real.log (1 / ε))) :
    0 < lossDist C₁ μ ε ∧
      μ / 2 * Real.log (Real.log (1 / ε)) ≤ Real.log (1 / lossDist C₁ μ ε) := by
  set ℓ := Real.log (1 / ε) with hℓ_def
  have hℓ0 : 0 < ℓ := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hε, hε1⟩)
  have hδ : 0 < lossDist C₁ μ ε := mul_pos (by linarith) (Real.rpow_pos_of_pos hℓ0 _)
  refine ⟨hδ, ?_⟩
  have hlogC : Real.log C₁ ≤ μ / 2 * Real.log ℓ := by
    rw [div_le_iff₀ hμ] at hbig; linarith
  have : Real.log (1 / lossDist C₁ μ ε) = μ * Real.log ℓ - Real.log C₁ := by
    rw [one_div, Real.log_inv, lossDist,
      Real.log_mul (by linarith) (Real.rpow_pos_of_pos hℓ0 _).ne',
      Real.log_rpow hℓ0]
    ring
  rw [this]; linarith

theorem rpow_log_inv_lossDist_le {C₁ μ κ ε : ℝ} (hC₁ : 1 ≤ C₁) (hμ : 0 < μ) (hκ : 0 < κ)
    (hε : 0 < ε) (hε1 : ε < 1) (hLL : 0 < Real.log (Real.log (1 / ε)))
    (hbig : 2 * Real.log C₁ / μ ≤ Real.log (Real.log (1 / ε))) :
    Real.log (1 / lossDist C₁ μ ε) ^ (-κ) ≤
      (μ / 2) ^ (-κ) * Real.log (Real.log (1 / ε)) ^ (-κ) := by
  obtain ⟨-, h⟩ := log_inv_lossDist_ge hC₁ hμ hε hε1 hbig
  have hpos : 0 < μ / 2 * Real.log (Real.log (1 / ε)) := by positivity
  calc Real.log (1 / lossDist C₁ μ ε) ^ (-κ)
      ≤ (μ / 2 * Real.log (Real.log (1 / ε))) ^ (-κ) :=
        Real.rpow_le_rpow_of_nonpos hpos h (by linarith)
    _ = _ := Real.mul_rpow (by positivity) hLL.le

/-- **Log-log stability of single-face Calderón from a log-type partial-to-full loss.** Under the
a priori bounds of `calderon_end_to_end_log_stability_3D_H1` (they are the hypotheses the brief's
version omits), if the full weak `H¹(Q_L)` DtN pairing difference is at most
`C₁ (log (1 / ε))^{-μ}` times the `H¹` norms (`hloss`, the output of steps (a)+(b) from the
partial-data distance `ε`), then `‖γ₁ - γ₂‖_{L²(Q_L)} ≤ K (μ/2)^{-κ} (log log (1/ε))^{-κ}`,
`κ = 2α / (2α + 3)`, for `ε` small as stated in `hbig` and `hsmall`. -/
theorem single_face_loglog_stability_of_partial_to_full_loss_3D_H1 {X : Set R3}
    (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H C₁ μ ε : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hC₁ : 1 ≤ C₁) (hμ : 0 < μ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hLL : 0 < Real.log (Real.log (1 / ε)))
    (hbig : 2 * Real.log C₁ / μ ≤ Real.log (Real.log (1 / ε)))
    (hsmall : max (8 * L) (max (16 * L ^ 2 * M / Real.pi)
      ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)))) ≤
        μ / 2 * Real.log (Real.log (1 / ε)))
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hgrad₂ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    (hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hsob₁_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2)
      volume)
    (hsob₁_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2)
      volume)
    (hsob₂_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hloss : ∀ {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂),
      ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
        lossDist C₁ μ ε *
          Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
            Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))))) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      endToEndCalderonLogConst3D L c_min C_max M₁ M S_H * (μ / 2) ^ (-(2 * α / (2 * α + 3))) *
        Real.log (Real.log (1 / ε)) ^ (-(2 * α / (2 * α + 3))) := by
  have hL : 0 < L := by linarith
  obtain ⟨hδ0, hlog⟩ := log_inv_lossDist_ge hC₁ hμ hε0 hε1 hbig
  have hexp_le : ∀ a : ℝ, a ≤ μ / 2 * Real.log (Real.log (1 / ε)) →
      Real.exp a ≤ 1 / lossDist C₁ μ ε := fun a ha ↦ by
    rw [← Real.exp_log (one_div_pos.mpr hδ0)]
    exact Real.exp_le_exp.mpr (ha.trans hlog)
  have hδ_small : max (Real.exp (8 * L))
      (max (Real.exp (16 * L ^ 2 * M / Real.pi))
        (Real.exp ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1))))) ≤ 1 / lossDist C₁ μ ε :=
    max_le (hexp_le _ ((le_max_left _ _).trans hsmall))
      (max_le (hexp_le _ (((le_max_left _ _).trans (le_max_right _ _)).trans hsmall))
        (hexp_le _ (((le_max_right _ _).trans (le_max_right _ _)).trans hsmall)))
  have hmain := calderon_end_to_end_log_stability_3D_H1 hX hR hXsub hRL hc_min hc_le hM₁ hM hα hSH
    hδ0 hδ_small hγ₁ hγ₂ hγ₁pos hγ₂pos hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hq₁_le hq₂_le
    hsob₁_int hsob₁_le hsob₂_int hsob₂_le hloss
  have hK : 0 ≤ endToEndCalderonLogConst3D L c_min C_max M₁ M S_H := by
    unfold endToEndCalderonLogConst3D
    positivity
  have hκ : 0 < 2 * α / (2 * α + 3) := by positivity
  calc _ ≤ _ := hmain
    _ ≤ endToEndCalderonLogConst3D L c_min C_max M₁ M S_H *
        ((μ / 2) ^ (-(2 * α / (2 * α + 3))) *
          Real.log (Real.log (1 / ε)) ^ (-(2 * α / (2 * α + 3)))) :=
        mul_le_mul_of_nonneg_left (rpow_log_inv_lossDist_le hC₁ hμ hκ hε0 hε1 hLL hbig) hK
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D
