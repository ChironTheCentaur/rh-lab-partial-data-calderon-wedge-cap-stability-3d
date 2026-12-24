/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
public import MathlibExt.Analysis.PDE.WeylLemmaBall

/-!
# Interior Weyl lemma on balls for weakly harmonic `H¹(Q_L)` functions (AH89, rung 2, b2, S3)

`exists_smooth_harmonic_rep_ball`: if `w : H1Box3 L` is weakly harmonic on a ball
`ball x₀ r` with `closedBall x₀ r ⊆ Q_L` (the energy pairing `h1AnisoBilin L 1 w (embH1 φ)`
vanishes for every smooth `φ` with `tsupport φ ⊆ ball x₀ r`), then the value component
`w0 x = (w x) 0` agrees a.e. on `ball x₀ (r/2)` with a smooth function `U` harmonic there.

This is item S3 of `STATEMENTS_B2_ASSEMBLY.md` (thread "Prove loss estimate for log-log
stability"), stated verbatim. The chain of balls around the frame `F` in the b2 assembly uses it
on every ball that leaves the front slab.

Proof: the weak gradient identity of `H1Box3` with the tests `∂_j φ` turns the energy pairing into
`-∫_{ball x₀ r} w0 · Δφ` (`h1AnisoBilin_one_embH1_eq_neg`), and the generic Weyl lemma
`WeylLemmaBall.exists_smooth_harmonic_rep_ball_of_weak` (Mathlib + ball mean values only) does
the rest.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

open MeasureTheory Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.PDE.WeylLemmaBall

/-- Points of an open ball inside the box are strictly inside every coordinate slab. -/
lemma abs_inner_lt_of_mem_ball {L : ℝ} {x₀ : R3} {r : ℝ}
    (hball : closedBall x₀ r ⊆ boxSetND b3 L) {p : R3} (hp : p ∈ ball x₀ r) (j : Fin 3) :
    |⟪b3 j, p⟫| < L / 2 := by
  set δ := r - dist p x₀ with hδ
  have hδ0 : 0 < δ := by rw [mem_ball] at hp; linarith
  have hnorm : ‖b3 j‖ = 1 := b3.orthonormal.1 j
  have hmem : ∀ σ : ℝ, |σ| ≤ δ / 2 → p + σ • b3 j ∈ boxSetND b3 L := by
    intro σ hσ
    apply hball
    rw [mem_closedBall]
    calc dist (p + σ • b3 j) x₀ ≤ dist (p + σ • b3 j) p + dist p x₀ := dist_triangle _ _ _
      _ = |σ| + dist p x₀ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm, mul_one, Real.norm_eq_abs]
      _ ≤ r := by linarith
  have hinner : ∀ σ : ℝ, ⟪b3 j, p + σ • b3 j⟫ = ⟪b3 j, p⟫ + σ := by
    intro σ
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]; ring
  have h1 := (hmem (δ / 2) (by rw [abs_of_pos (by positivity)])) j
  have h2 := (hmem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)])) j
  rw [hinner] at h1 h2
  obtain ⟨-, h1⟩ := h1
  obtain ⟨h2, -⟩ := h2
  rw [abs_lt]; constructor <;> linarith

/-- A smooth function supported in a ball inside the box vanishes on `∂Q_L`. -/
lemma vanishesBoxBdryR_of_tsupport {L : ℝ} (hL : 0 < L) {x₀ : R3} {r : ℝ}
    (hball : closedBall x₀ r ⊆ boxSetND b3 L) {ψ : R3 → ℝ} (hψ : tsupport ψ ⊆ ball x₀ r) :
    VanishesBoxBdryR L ψ := by
  have key : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ), |t| = L / 2 → ψ (boxPoint b3 j t y) = 0 := by
    intro j t y ht
    refine image_eq_zero_of_notMem_tsupport fun hmem => ?_
    have h := abs_inner_lt_of_mem_ball hball (hψ hmem) j
    have hin : ⟪b3 j, boxPoint b3 j t y⟫ = t := by
      unfold boxPoint
      rw [boxCoordEquiv_inner, Fin.insertNth_apply_same]
    rw [hin, ht] at h
    exact lt_irrefl _ h
  intro j y _
  refine ⟨key j _ y ?_, key j _ y ?_⟩
  · rw [abs_div, abs_of_pos hL]; norm_num
  · rw [abs_div, abs_neg, abs_of_pos hL]; norm_num

lemma contDiff_one_of_top {ψ : R3 → ℝ} (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ 1 ψ :=
  h.of_le (by exact_mod_cast le_top)

/-- Pointwise inner product with the integration-by-parts test vector. -/
lemma inner_ibpTestVec_apply (v : EuclideanSpace ℝ (Fin 4)) (ψ : R3 → ℝ) (j : Fin 3) (x : R3) :
    ⟪v, ibpTestVec ψ j x⟫ = v 0 * gradVec ψ x j + v j.succ * ψ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp]
  fin_cases j <;> simp <;> ring

/-- The weak gradient identity of `H1Box3`, written as an integral. -/
lemma integral_weakGrad_eq_zero {L : ℝ} (w : H1Box3 L) {ψ : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hb : VanishesBoxBdryR L ψ) (j : Fin 3) :
    ∫ x, ((w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec ψ x j +
      (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * ψ x) ∂(μBox3 L) = 0 := by
  have h := w.2 ψ hψ hb j
  rw [MeasureTheory.L2.inner_def] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L
    (continuous_ibpTestVec (hψ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  change _ = ⟪(w.1 x : EuclideanSpace ℝ (Fin 4)),
    ((memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec (hψ.of_le (by norm_num)) j)).toLp (ibpTestVec ψ j)) x⟫
  rw [hx, inner_ibpTestVec_apply]

/-- Components of an `H1Box3` element are integrable on the box. -/
lemma integrable_component {L : ℝ} (w : H1Box3 L) (k : Fin 4) :
    Integrable (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) k) (μBox3 L) := by
  have hw : Integrable (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4))) (μBox3 L) :=
    (Lp.memLp (w.1 : H1Ambient L)).integrable one_le_two
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).integrable_comp hw

lemma integrable_component_mul {L : ℝ} (w : H1Box3 L) (k : Fin 4) {g : R3 → ℝ}
    (hg : Continuous g) (hgs : HasCompactSupport g) :
    Integrable (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) k * g x) (μBox3 L) := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hgs
  exact (integrable_component w k).mul_bdd hg.aestronglyMeasurable (ae_of_all _ hC)

lemma gradVec_eq_fderiv (ψ : R3 → ℝ) (x : R3) (i : Fin 3) :
    gradVec ψ x i = fderiv ℝ ψ x (EuclideanSpace.single i 1) := rfl

/-- **Energy pairing = minus the weak Laplacian.** For smooth `φ` supported in a ball inside the
box, `h1AnisoBilin L 1 w (embH1 φ) = -∫_{ball x₀ r} w0 · Δφ`. -/
theorem h1AnisoBilin_one_embH1_eq_neg {L : ℝ} (hL : 0 < L) (w : H1Box3 L) {x₀ : R3} {r : ℝ}
    (hball : closedBall x₀ r ⊆ boxSetND b3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hsupp : tsupport φ ⊆ ball x₀ r) :
    h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (contDiff_one_of_top hφ)) =
      -∫ x in ball x₀ r, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * Δ φ x := by
  set g : Fin 4 → R3 → ℝ := fun k x => (w.1 x : EuclideanSpace ℝ (Fin 4)) k with hgdef
  have hφc : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ r)
      ((subset_tsupport _).trans (hsupp.trans ball_subset_closedBall))
  have hφ2 : ContDiff ℝ 2 φ := contDiff_two_of_top' hφ
  -- first-derivative tests
  set ψ : Fin 3 → R3 → ℝ := fun i x => gradVec φ x i with hψdef
  have hψs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ψ i) := fun i => contDiff_fderiv_apply' hφ _
  have hψc : ∀ i, HasCompactSupport (ψ i) := fun i => hasCompactSupport_fderiv_apply' hφc _
  have hψsupp : ∀ i, tsupport (ψ i) ⊆ ball x₀ r := fun i =>
    ((closure_mono fun x hx => Function.mem_support.mpr fun h0 =>
      (Function.mem_support.mp hx) (by simp [hψdef, gradVec, h0])).trans
      (tsupport_fderiv_subset ℝ)).trans hsupp
  -- second derivatives
  set χ : Fin 3 → R3 → ℝ := fun i x => gradVec (ψ i) x i with hχdef
  have hχs : ∀ i, Continuous (χ i) := fun i => (contDiff_fderiv_apply' (hψs i) _).continuous
  have hχc : ∀ i, HasCompactSupport (χ i) := fun i => hasCompactSupport_fderiv_apply' (hψc i) _
  have hlap : ∀ x, Δ φ x = ∑ i, χ i x := by
    intro x
    rw [laplacian_eq_sum_secondDeriv hφ2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [secondDeriv, hχdef, hψdef, gradVec, EuclideanSpace.basisFun_apply]
  -- the pairing as a sum of gradient terms
  have hbil : h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (contDiff_one_of_top hφ)) =
      ∫ x, ∑ i, g i.succ x * ψ i x ∂(μBox3 L) := by
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (contDiff_one_of_top hφ))).coeFn_toLp] with x hx
    change dotProduct _ ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun j : Fin 3 =>
      ((memLp_two_μBox3_of_continuous L
        (continuous_jet4 (contDiff_one_of_top hφ))).toLp (jet4 φ) x) j.succ)) = _
    rw [hx, Matrix.one_mulVec]
    simp [dotProduct, jet4, hgdef, hψdef]
  -- each gradient term is minus a second-derivative term
  have hterm : ∀ i, ∫ x, g i.succ x * ψ i x ∂(μBox3 L) = -∫ x, g 0 x * χ i x ∂(μBox3 L) := by
    intro i
    have h := integral_weakGrad_eq_zero w (contDiff_two_of_top' (hψs i))
      (vanishesBoxBdryR_of_tsupport hL hball (hψsupp i)) i
    rw [integral_add (integrable_component_mul w 0 (hχs i) (hχc i))
      (integrable_component_mul w i.succ (hψs i).continuous (hψc i))] at h
    simp only [hgdef, hχdef] at h ⊢
    linarith
  rw [hbil, integral_finsetSum _ fun i _ =>
    integrable_component_mul w i.succ (hψs i).continuous (hψc i)]
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ =>
    integrable_component_mul w 0 (hχs i) (hχc i)]
  congr 1
  -- restrict from the box to the ball
  have hball' : ball x₀ r ⊆ boxSetND b3 L := ball_subset_closedBall.trans hball
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume)
    (measurableSet_boxSetND b3 L) hball' ?_).trans ?_
  · intro x hx
    have hxs : x ∉ tsupport φ := fun h => hx.2 (hsupp h)
    have hev : φ =ᶠ[nhds x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hxs
    have h0 : Δ φ x = 0 := by
      rw [(laplacian_congr_nhds hev).eq_of_nhds, laplacian_const]; rfl
    rw [← Finset.mul_sum, ← hlap, h0, mul_zero]
  · refine setIntegral_congr_fun measurableSet_ball fun x _ => ?_
    simp only [hlap, Finset.mul_sum]

/-- **S3: interior Weyl lemma on balls.** A weakly harmonic `w : H1Box3 L` on a ball whose
closure lies in the box has a smooth harmonic representative on the half ball. -/
theorem exists_smooth_harmonic_rep_ball {L : ℝ} (hL : 0 < L) (w : H1Box3 L) {x₀ : R3} {r : ℝ}
    (hr : 0 < r) (hball : closedBall x₀ r ⊆ boxSetND b3 L)
    (hharm : ∀ φ : R3 → ℝ, ∀ hφ : ContDiff ℝ ∞ φ, tsupport φ ⊆ ball x₀ r →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (contDiff_one_of_top hφ)) = 0) :
    ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧ (∀ x ∈ ball x₀ (r / 2), Δ U x = 0) ∧
      ∀ᵐ x ∂(volume.restrict (ball x₀ (r / 2))),
        U x = (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
  have hball' : ball x₀ r ⊆ boxSetND b3 L := ball_subset_closedBall.trans hball
  have hint : IntegrableOn (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) (ball x₀ r) :=
    (show IntegrableOn (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) (boxSetND b3 L) volume
      from integrable_component w 0).mono_set hball'
  refine exists_smooth_harmonic_rep_ball_of_weak hr hint fun φ hφ hsupp => ?_
  have h := hharm φ hφ hsupp
  rw [h1AnisoBilin_one_embH1_eq_neg hL w hball hφ hsupp] at h
  linarith

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D
