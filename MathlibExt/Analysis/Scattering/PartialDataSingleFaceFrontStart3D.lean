/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D

/-!
# The front start of the chain: face data to a ball near the face (AH89, rung 2, b2, step C)

The half-ball estimates `halfBall_holder_rate` live in `𝔼 2 = ℝ³` with the face `{y₂ = 0}` and
the upper half space `{y₂ > 0}`. The measured face of the cube is `{x₀ = L/2}` with the box on
the side `x₀ < L/2`. The affine isometry `slabChart L y = (L/2 - y₂, y₀, y₁)` carries one picture
to the other: the face to the face, the upper half space to `{x₀ < L/2}`, and `-∂_{y₂}` to `∂_{x₀}`.

## Main results

* `slabChart`: the affine isometry above, as an `IsometryEquiv`, with `slabChart_symm_apply`.
* `laplacian_comp_slabChart`, `norm_iteratedFDeriv_comp_slabChart`: `Δ` and `‖D^k‖` are
  carried over.
* `front_ball_holder`: for a `C^∞` function `U` on `ℝ³` that is harmonic on
  `L/2 - R < x₀ < L/2`, zero on the face, `C²`-bounded by `K` on `L/2 - r₃ ≤ x₀ ≤ L/2`, with
  `|∂₀ U| ≤ ε` on the face square `|x₁|, |x₂| ≤ r₃`, the `L²` mass of `U` on any ball
  `B̄(x, ρf)` that lies in `{x₀ < L/2}` and, after the chart, in the half ball `B̄(P, ρ)`,
  is at most `faceHolderConst · ε^{θ₀/2}`, with every constant explicit.

`laplacian_comp_linearIsometryEquiv'` restates
`LogNormHarmonicPlane.laplacian_comp_linearIsometryEquiv`
(same proof) to avoid importing that file.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallHolder3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D

/-- `ℝ³` as `EuclideanSpace`. -/
local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The linear part of the chart -/

/-- The linear map `y ↦ (-y₂, y₀, y₁)`. -/
def slabRotLin : E3 ≃ₗ[ℝ] E3 where
  toFun y := WithLp.toLp 2 ![-y 2, y 0, y 1]
  invFun x := WithLp.toLp 2 ![x 1, x 2, -x 0]
  map_add' a b := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c a := by ext i; fin_cases i <;> simp
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp

theorem inner_slabRotLin (a b : E3) : inner ℝ (slabRotLin a) (slabRotLin b) = inner ℝ a b := by
  simp only [slabRotLin, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- The rotation part `y ↦ (-y₂, y₀, y₁)` as a linear isometry. -/
def slabRot : E3 ≃ₗᵢ[ℝ] E3 := slabRotLin.isometryOfInner inner_slabRotLin

theorem slabRot_apply (y : E3) (i : Fin 3) :
    slabRot y i = ![-y 2, y 0, y 1] i := rfl

/-- The chart `y ↦ (L/2 - y₂, y₀, y₁)`. -/
def slabChart (L : ℝ) : E3 ≃ᵢ E3 :=
  slabRot.toIsometryEquiv.trans (IsometryEquiv.addLeft (WithLp.toLp 2 ![L / 2, 0, 0]))

theorem slabChart_apply (L : ℝ) (y : E3) :
    slabChart L y = WithLp.toLp 2 ![L / 2, 0, 0] + slabRot y := rfl

theorem slabChart_apply_zero (L : ℝ) (y : E3) : slabChart L y 0 = L / 2 - y 2 := by
  rw [slabChart_apply]; simp [slabRot_apply]; ring

theorem slabChart_apply_one (L : ℝ) (y : E3) : slabChart L y 1 = y 0 := by
  rw [slabChart_apply]; simp [slabRot_apply]

theorem slabChart_apply_two (L : ℝ) (y : E3) : slabChart L y 2 = y 1 := by
  rw [slabChart_apply]; simp [slabRot_apply]

theorem slabChart_symm_apply (L : ℝ) (x : E3) :
    (slabChart L).symm x = WithLp.toLp 2 ![x 1, x 2, L / 2 - x 0] := by
  apply (slabChart L).injective
  rw [IsometryEquiv.apply_symm_apply]
  ext i; fin_cases i <;> simp [slabChart_apply_zero, slabChart_apply_one, slabChart_apply_two]

/-! ## Carrying `Δ` and `‖D^k‖` through the chart -/

/-- `Δ (f ∘ L) = Δ f ∘ L` for a linear isometry (proof of
`LogNormHarmonicPlane.laplacian_comp_linearIsometryEquiv`). -/
theorem laplacian_comp_linearIsometryEquiv' (f : E3 → ℝ) (L : E3 ≃ₗᵢ[ℝ] E3) (x : E3) :
    Δ (f ∘ L) x = Δ f (L x) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f ∘ L) (stdOrthonormalBasis ℝ E3),
    laplacian_eq_iteratedFDeriv_orthonormalBasis f ((stdOrthonormalBasis ℝ E3).map L)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := L.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
    (Set.mem_univ (L x)) 2
  simp only [Set.preimage_univ, iteratedFDerivWithin_univ] at h
  rw [show f ∘ L = f ∘ L.toContinuousLinearEquiv from rfl, h]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, OrthonormalBasis.map_apply]
  congr 1
  ext j; fin_cases j <;> rfl

theorem comp_slabChart_eq (L : ℝ) (U : E3 → ℝ) :
    (fun y => U (slabChart L y)) =
      (fun z => U (WithLp.toLp 2 ![L / 2, 0, 0] + z)) ∘ slabRot := rfl

theorem laplacian_comp_slabChart (L : ℝ) (U : E3 → ℝ) (y : E3) :
    Δ (fun y => U (slabChart L y)) y = Δ U (slabChart L y) := by
  rw [comp_slabChart_eq, laplacian_comp_linearIsometryEquiv', laplacian_comp_add_left]
  rfl

theorem norm_iteratedFDeriv_comp_slabChart (L : ℝ) (U : E3 → ℝ) (k : ℕ) (y : E3) :
    ‖iteratedFDeriv ℝ k (fun y => U (slabChart L y)) y‖ =
      ‖iteratedFDeriv ℝ k U (slabChart L y)‖ := by
  rw [comp_slabChart_eq, slabRot.norm_iteratedFDeriv_comp_right, iteratedFDeriv_comp_add_left]
  rfl

theorem contDiff_comp_slabChart (L : ℝ) {U : E3 → ℝ} (hU : ContDiff ℝ ∞ U) :
    ContDiff ℝ ∞ (fun y => U (slabChart L y)) := by
  rw [comp_slabChart_eq]
  exact (hU.comp (contDiff_const.add contDiff_id)).comp slabRot.contDiff

/-- The chart's derivative: `D(U ∘ chart) y v = DU (chart y) (rot v)`. -/
theorem fderiv_comp_slabChart (L : ℝ) {U : E3 → ℝ} (hU : Differentiable ℝ U) (y v : E3) :
    fderiv ℝ (fun y => U (slabChart L y)) y v = fderiv ℝ U (slabChart L y) (slabRot v) := by
  have hc : HasFDerivAt (fun y => slabChart L y)
      (slabRot.toContinuousLinearEquiv : E3 →L[ℝ] E3) y := by
    have := (slabRot.toContinuousLinearEquiv : E3 →L[ℝ] E3).hasFDerivAt (x := y)
    simpa [slabChart_apply] using this.const_add (WithLp.toLp 2 ![L / 2, 0, 0])
  rw [show (fun y => U (slabChart L y)) = U ∘ fun y => slabChart L y from rfl,
    ((hU _).hasFDerivAt.comp y hc).fderiv]
  rfl

/-! ## The front ball -/

/-- The centre `(0, 0, -d)` of the half balls, below the face. -/
def frontCentre (d : ℝ) : E3 := WithLp.toLp 2 ![0, 0, -d]

theorem measurePreserving_slabChart (L : ℝ) :
    MeasurePreserving (slabChart L) volume volume := by
  have h := (measurePreserving_add_left (volume : Measure E3) (WithLp.toLp 2 ![L / 2, 0, 0])).comp
    slabRot.measurePreserving
  exact h

theorem setIntegral_closedBall_slabChart (L : ℝ) (f : E3 → ℝ) (x₀ : E3) (r : ℝ) :
    ∫ x in closedBall x₀ r, f x =
      ∫ y in closedBall ((slabChart L).symm x₀) r, f (slabChart L y) := by
  rw [← (slabChart L).preimage_closedBall,
    (measurePreserving_slabChart L).setIntegral_preimage_emb
      (slabChart L).toHomeomorph.measurableEmbedding]

theorem abs_coord_le_dist (y P : E3) (i : Fin 3) : |y i - P i| ≤ dist y P := by
  rw [dist_eq_norm]
  have := abs_apply_le_norm3 (y - P) i
  simpa using this

/-- Bound for the directional derivative of `z ↦ Df z (z - P)`. -/
theorem abs_fderiv_euler_le {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (P y e : E3) {K : ℝ}
    (h1 : ‖fderiv ℝ f y‖ ≤ K) (h2 : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K) :
    |fderiv ℝ (fun z => fderiv ℝ f z (z - P)) y e| ≤ K * ‖e‖ + K * ‖e‖ * ‖y - P‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have hs : HasFDerivAt (fun z : E3 => z - P) (ContinuousLinearMap.id ℝ E3) y :=
    (hasFDerivAt_id y).sub_const P
  rw [((hd y).hasFDerivAt.clm_apply hs).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  · rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

theorem abs_fderiv_pd_le {f : E3 → ℝ} (hf : ContDiff ℝ ∞ f) (y e : E3) {K : ℝ}
    (h2 : ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ K) :
    |fderiv ℝ (fun z => fderiv ℝ f z e) y e| ≤ K * ‖e‖ * ‖e‖ := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  rw [((hd y).hasFDerivAt.clm_apply (hasFDerivAt_const e y)).fderiv]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, zero_add]
  rw [← Real.norm_eq_abs]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ((ContinuousLinearMap.le_opNorm _ _).trans ?_) (norm_nonneg _)
  exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D in
/-- **The front start (step C).** `U` is `C^∞` on `ℝ³`, harmonic on `L/2 - R < x₀ < L/2`, zero
on the face `x₀ = L/2`, with `‖D^k U‖ ≤ K` (`k ≤ 2`) on `L/2 - r₃ ≤ x₀ ≤ L/2` and
`|∂₀ U| ≤ ε` on the face square `|x₁|, |x₂| ≤ r₃`. For a ball `B̄(x₀, ρf)` inside `{x₀ < L/2}`
whose chart image lies in `B̄((0,0,-d), ρ)`, `∫_{B̄(x₀, ρf)} U² ≤ faceHolderConst · ε^{θ₀/2}`,
`θ₀ = threeBallExponent d r₂ r₃`, with `K₁ = K (r₃ + 1)` and `M = K₁² |B̄_{r₃}|`. -/
theorem front_ball_holder {L : ℝ} {U : E3 → ℝ} (hU : ContDiff ℝ ∞ U) {R d r₂ r₃ ρ ε K : ℝ}
    (hΔ : ∀ x : E3, L / 2 - R < x 0 → x 0 < L / 2 → Δ U x = 0)
    (hzero : ∀ x : E3, x 0 = L / 2 → U x = 0)
    (hnormal : ∀ x : E3, x 0 = L / 2 → |x 1| ≤ r₃ → |x 2| ≤ r₃ →
      |fderiv ℝ U x (EuclideanSpace.single 0 1)| ≤ ε)
    (hbd : ∀ x : E3, L / 2 - r₃ ≤ x 0 → x 0 ≤ L / 2 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k U x‖ ≤ K)
    (hd : 0 < d) (hdr : d + Real.sqrt ε < r₂) (h23 : r₂ < r₃) (h3 : r₃ < R)
    (hρ : 0 ≤ ρ) (hρ2 : ρ < r₂) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K)
    (hsmall : (capConst 2 d (K * (r₃ + 1)) (volume.real (closedBall (frontCentre d) r₂)) + 1) *
      Real.sqrt ε ≤ 1)
    {x₀ : E3} {ρf : ℝ}
    (hball : ∀ x ∈ closedBall x₀ ρf,
      x 0 < L / 2 ∧ dist ((slabChart L).symm x) (frontCentre d) ≤ ρ) :
    ∫ x in closedBall x₀ ρf, U x ^ 2 ≤
      faceHolderConst 2 d r₂ r₃ ρ (K * (r₃ + 1))
          ((K * (r₃ + 1)) ^ 2 * volume.real (closedBall (frontCentre d) r₃))
          (volume.real (closedBall (frontCentre d) r₂)) *
        ε ^ (threeBallExponent d r₂ r₃ / 2) := by
  set P := frontCentre d with hP
  set u : E3 → ℝ := fun y => U (slabChart L y) with hu_def
  set K₁ := K * (r₃ + 1)
  have hr₃ : 0 < r₃ := by
    have := Real.sqrt_nonneg ε; linarith
  have hKK₁ : K ≤ K₁ := by unfold K₁; nlinarith
  have hKr₁ : K * r₃ ≤ K₁ := by unfold K₁; nlinarith
  have hu : ContDiff ℝ ∞ u := contDiff_comp_slabChart L hU
  have hUd : Differentiable ℝ U := hU.differentiable (by simp)
  have hP2 : P 2 = -d := by simp [hP, frontCentre]
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
  -- derivative bounds of `u` in the region `0 ≤ y₂ ≤ r₃`
  have hreg : ∀ y : E3, 0 ≤ y 2 → y 2 ≤ r₃ → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k u y‖ ≤ K := by
    intro y h0 h1 k hk
    rw [hu_def, norm_iteratedFDeriv_comp_slabChart]
    exact hbd _ (by rw [slabChart_apply_zero]; linarith) (by rw [slabChart_apply_zero]; linarith)
      k hk
  have hy2 : ∀ y ∈ closedBall P r₃, y 2 + d ≤ r₃ := fun y hy => by
    have := abs_coord_le_dist y P 2
    rw [hP2, sub_neg_eq_add] at this
    exact (le_abs_self _).trans (this.trans hy)
  have hyP : ∀ y ∈ closedBall P r₃, ‖y - P‖ ≤ r₃ := fun y hy => by
    rw [← dist_eq_norm]; exact hy
  have hb0 : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → |u y| ≤ K := fun y hy h0 => by
    have := hreg y h0 (by linarith [hy2 y hy]) 0 (by norm_num)
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this
  have hb1 : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → ‖fderiv ℝ u y‖ ≤ K := fun y hy h0 => by
    have := hreg y h0 (by linarith [hy2 y hy]) 1 (by norm_num)
    rwa [norm_iteratedFDeriv_one] at this
  have hb2 : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → ‖fderiv ℝ (fderiv ℝ u) y‖ ≤ K := fun y hy h0 => by
    have := hreg y h0 (by linarith [hy2 y hy]) 2 (by norm_num)
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at this
  have heuler : ∀ y ∈ closedBall P r₃, 0 ≤ y 2 → |eulerAt P u y| ≤ K₁ := fun y hy h0 => by
    unfold eulerAt
    rw [← Real.norm_eq_abs]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    calc ‖fderiv ℝ u y‖ * ‖y - P‖ ≤ K * r₃ :=
          mul_le_mul (hb1 y hy h0) (hyP y hy) (norm_nonneg _) hK
      _ ≤ K₁ := hKr₁
  have heL : ‖eLast 2‖ = 1 := by simp [eLast]
  -- the volume bound
  have hV : ∀ s ⊆ closedBall P r₃, volume.real s ≤ volume.real (closedBall P r₃) := fun s hs =>
    measureReal_mono hs measure_closedBall_lt_top.ne
  have hsub : upperHalf 2 ∩ closedBall P r₃ ⊆ closedBall P r₃ := inter_subset_right
  have hfin : volume (upperHalf 2 ∩ closedBall P r₃) < ⊤ :=
    (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hM : ∀ g : E3 → ℝ, (∀ y ∈ upperHalf 2 ∩ closedBall P r₃, |g y| ≤ K₁) →
      ∫ y in upperHalf 2 ∩ closedBall P r₃, g y ^ 2 ≤ K₁ ^ 2 * volume.real (closedBall P r₃) :=
    fun g hg => by
      have h := norm_setIntegral_le_of_norm_le_const (f := fun y => g y ^ 2) (C := K₁ ^ 2) hfin
        fun y hy => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg y hy) 2
      refine (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ h).trans ?_)
      exact mul_le_mul_of_nonneg_left (hV _ hsub) (sq_nonneg _)
  have hA := halfBall_holder_rate (n := 2) (P := P) (u := u) hu (R := R)
    (fun y hy => by
      obtain ⟨hy0, hyR⟩ := hy
      have hy0' : 0 < y 2 := hy0
      have := abs_coord_le_dist y P 2
      rw [hP2, sub_neg_eq_add] at this
      have hlt : y 2 + d < R := (le_abs_self _).trans_lt (this.trans_lt hyR)
      rw [hu_def, laplacian_comp_slabChart]
      exact hΔ _ (by rw [slabChart_apply_zero]; linarith) (by rw [slabChart_apply_zero]; linarith))
    hd hP2 hdr h23 h3 hρ hρ2 hε hε1 (by unfold K₁; positivity)
    (hM u fun y hy => (hb0 y hy.2 (le_of_lt hy.1)).trans hKK₁)
    (hM (eulerAt P u) fun y hy => heuler y hy.2 (le_of_lt hy.1))
    (fun x' hx' => by
      have hf2 : face x' 2 = 0 := slicePt_apply_self (Fin.last 2) 0 x'
      have hc0 : slabChart L (face x') 0 = L / 2 := by rw [slabChart_apply_zero, hf2]; ring
      refine ⟨?_, ?_⟩
      · change |U (slabChart L (face x'))| ≤ ε
        rw [hzero _ hc0, abs_zero]; exact hε.le
      · unfold pd
        rw [hu_def, fderiv_comp_slabChart L hUd]
        have hrot : slabRot (eLast 2) = -EuclideanSpace.single 0 1 := by
          ext i; fin_cases i <;> simp [slabRot_apply, eLast]
        rw [hrot, map_neg, abs_neg]
        refine hnormal _ hc0 ?_ ?_
        · rw [slabChart_apply_one]
          have := abs_coord_le_dist (face x') P 0
          simp only [hP, frontCentre] at this
          simpa using this.trans hx'
        · rw [slabChart_apply_two]
          have := abs_coord_le_dist (face x') P 1
          simp only [hP, frontCentre] at this
          simpa using this.trans hx')
    (fun y hy h0 => by
      refine ⟨heuler y hy h0, ?_, ?_⟩
      · have := abs_fderiv_euler_le hu P y (eLast 2) (hb1 y hy h0) (hb2 y hy h0)
        rw [heL] at this
        unfold pd eulerAt
        refine this.trans ?_
        nlinarith [hyP y hy, norm_nonneg (y - P)]
      · have := abs_fderiv_pd_le hu y (eLast 2) (hb2 y hy h0)
        rw [heL] at this
        unfold pd
        simpa using this.trans (by linarith))
    hsmall
  -- transport the front ball
  rw [setIntegral_closedBall_slabChart L]
  refine le_trans ?_ hA
  refine setIntegral_mono_set ?_ (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ ?_)
  · exact ((integrableOn_sq_closedBall hu.continuous P ρ)).mono_set inter_subset_right
  · intro y hy
    have hx : slabChart L y ∈ closedBall x₀ ρf := by
      rw [← (slabChart L).preimage_closedBall] at hy; exact hy
    obtain ⟨h0, hdist⟩ := hball _ hx
    rw [IsometryEquiv.symm_apply_apply] at hdist
    refine ⟨?_, hdist⟩
    change 0 < y 2
    rw [slabChart_apply_zero] at h0; linarith

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
