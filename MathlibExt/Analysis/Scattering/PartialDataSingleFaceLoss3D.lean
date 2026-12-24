/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
public import MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D
public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D

/-!
# The partial-to-full loss `hloss` and log-log stability of single-face Calderón (AH89, rung 2)

The last piece of AH89 rung 2: the loss estimate `hloss` that
`single_face_loglog_stability_of_partial_to_full_loss_3D_H1` (`PartialDataSingleFaceLogLog3D`)
assumed, proved from face patch data, and the composed log-log theorem with no `hloss` left.

## Setting

Box `Q_L = (-L/2, L/2]³`, two tensors `A₁`, `A₂` (elliptic in `[c_min, C_max]`, continuous)
equal to the identity off `B̄(0, R)`, `2R < L`. For `g ∈ H¹(Q_L)` let `uₖ` be the weak
`Aₖ`-lift of `g` and `w = u₁ - u₂ ∈ H¹₀(Q_L)`. The **data** (`hdata`) is the DtN pairing
difference tested only on the explicit patch tests `patchTest L R₀ y₀ r` of
`SlabFaceAssembly3D` (a cutoff in `x₀` supported in `x₀ > (R₀ + L/2)/2` times two bumps of
radius `r` around `y₀`), for `0 < r ≤ u` and `|y₀.1|, |y₀.2| ≤ r₃`:
`|⟨Λ₁ g, φ⟩ - ⟨Λ₂ g, φ⟩| ≤ ε ‖g‖_{H¹} patchTestConst L R₀ r`. These tests live in a collar
next to the one face `{x₀ = L/2}` and vanish near the other five faces; `g` itself is any
element of `H¹(Q_L)`. Since `‖φ‖_{H¹} ≤ patchTestConst` (`norm_patchTest_le`), this is implied
by an operator bound `ε` of the partial DtN difference on those tests.

The geometry is fixed once in the unit `u = (L/2 - R)/8`: front slab from `R₀ = (R + L/2)/2`,
chain radius `ρ = u/40`, frame `a' = R + u/4 < a = a' + u < b = b' - u < b' = L/2 - u/4`,
front half balls `d = u/8 < ρ_h = 3u/8 < r₂ = u/2 < r₃ = 3u/4 < u`.

## Route (steps D, E', F, G of `HANDOFF_B2_FINAL.md`)

* (a) `h1AnisoBilin_liftDiff_eq_zero`: `w` is weakly harmonic against every `C²` test vanishing
  on `∂Q_L` whose gradient vanishes where `A₁ ≠ 1` or `A₂ ≠ 1` (collar identity + lift
  harmonicity). This feeds S1 (`exists_slab_rep_face_bound`) and S3
  (`exists_smooth_harmonic_rep_ball`).
* (b) Step D, `front_mass_le`: the collar identity turns the data into S2's `η`; with
  `r = u ε^{1/4}` and `patchTestConst = O(r⁻³)` (`patchTestConst_le`), the normalised face
  normal derivative of the smooth slab representative is at most `ε' = faceRate L R ε =
  faceRateConst · ε^{1/4}`. Normalising by `N = liftConst · ‖g‖_{H¹}` (`‖w‖_{L²} ≤ N`,
  `norm_h1ValLp_liftDiff_le`; `N = 0` separately) and `front_ball_holder` give
  `∫_{B̄((m,0,0), ρ)} w² ≤ N² · frontHolderConst · ε'^{θ/2}`.
* (c) Step E', `frame_mass_le`: S3 at radius `8ρ` gives the local representatives,
  `‖w‖² ≤ N²` the a priori bound, and `setIntegral_frameSet_sq_le_of_front` the frame bound
  `∫_{a' ≤ ‖x‖_∞ ≤ b'} w² ≤ N² · frameRate L R ε`.
* (d) Step F, `abs_pairing_sub_le_lossLam`: `shell_inputs` + the shell estimate give the real
  loss `|⟨Λ₁ g, h⟩ - ⟨Λ₂ g, h⟩| ≤ lossLam · ‖g‖_{H¹} ‖h‖_{H¹}`, and
  `lossLam = lossHolderConst · ε^{lossExp}` (`lossLam_eq`), a Hölder rate.
* (e) Step G: `norm_weakIsoDtNPairingC_sub_le_of_real` (factor 4) and `holder_le_log_loss` give
  `single_face_partial_to_full_loss_3D`, which is exactly `hloss` with
  `C₁ = singleFaceLossConst L R c_min C_max μ`, and `single_face_loglog_stability_3D` composes it
  with `single_face_loglog_stability_of_partial_to_full_loss_3D_H1`.

## Remaining hypotheses (all explicit, none hidden)

* The a priori class of the full-data theorem (`C²` conductivities equal to `1` off
  `X ⊆ B̄(0, R)`, bounds `[c_min, C_max]`, `M₁`, `M`, the `H^α` bound `S_H`), unchanged from
  `PartialDataSingleFaceLogLog3D`.
* `hdata`: the face patch data at distance `ε`, as above.
* Smallness of `ε`: `FaceRateSmall L R ε` (three explicit inequalities in `ε' = faceRate L R ε`,
  needed by `front_ball_holder`), and `hbig`, `hsmall` of the composition step, now with the
  explicit `C₁ = singleFaceLossConst L R c_min C_max μ`. `0 < ε < 1`.

The constants are explicit but contain the `⨆`-defined slopes of Mathlib's smooth transition
and of the unit bump (`stepSlope`, `unitBumpSlope`, `patchCutoffBound`) and the slab
constants `slabRepConst`; no numerical value is computed here. The exponents are far from
optimal: `lossExp = θ θ_c^{4N} / 16` with `N = ⌈4 (b' + ρ)/ρ⌉ + 1` chain steps.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff RealInnerProductSpace
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLossAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceFrontStart3D
open MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceWeylBall3D

/-! ## The geometry, fixed once

`g₀ = L/2 - R` is the gap between the ball `B̄(0, R)` holding the unknown region and the face.
Everything is a fixed multiple of `u = g₀ / 8`. -/

/-- The unit `u = (L/2 - R)/8`. -/
def lossUnit (L R : ℝ) : ℝ := (L / 2 - R) / 8

/-- The front slab starts at `R₀ = (R + L/2)/2`; then `δ = L/2 - R₀ = 4u` and `δ/4 = u`. -/
def lossR₀ (L R : ℝ) : ℝ := (R + L / 2) / 2

/-- The chain radius `ρ = u/40`. -/
def chainRad (L R : ℝ) : ℝ := lossUnit L R / 40

/-- Inner edge `a' = R + u/4` of the frame. -/
def frameA' (L R : ℝ) : ℝ := R + lossUnit L R / 4

/-- Outer edge `b' = L/2 - u/4` of the frame. -/
def frameB' (L R : ℝ) : ℝ := L / 2 - lossUnit L R / 4

/-- `a = a' + u`. -/
def frameA (L R : ℝ) : ℝ := frameA' L R + lossUnit L R

/-- `b = b' - u`. -/
def frameB (L R : ℝ) : ℝ := frameB' L R - lossUnit L R

/-- Front half-ball radii: `d = u/8`, `r₂ = u/2`, `r₃ = 3u/4`, `ρ_h = 3u/8`. -/
def frontD (L R : ℝ) : ℝ := lossUnit L R / 8
def frontR₂ (L R : ℝ) : ℝ := lossUnit L R / 2
def frontR₃ (L R : ℝ) : ℝ := 3 * lossUnit L R / 4
def frontRho (L R : ℝ) : ℝ := 3 * lossUnit L R / 8

theorem lossUnit_pos {L R : ℝ} (hRL : 2 * R < L) : 0 < lossUnit L R := by
  unfold lossUnit; linarith

theorem lossR₀_lt {L R : ℝ} (hRL : 2 * R < L) : lossR₀ L R < L / 2 := by
  unfold lossR₀; linarith

theorem half_sub_lossR₀ (L R : ℝ) : L / 2 - lossR₀ L R = 4 * lossUnit L R := by
  unfold lossR₀ lossUnit; ring

/-! ## The patch-test constant is `O(r⁻³)` -/

/-- `patchTestConst L R₀ r ≤ patchBoundConst · r⁻³` for `0 < r ≤ c`. -/
def patchBoundConst (L R₀ c : ℝ) : ℝ :=
  Real.sqrt (L ^ 3 * patchCutoffBound L R₀ ^ 2 * (c ^ 2 + 3 * (c + unitBumpSlope) ^ 2))

theorem unitBumpSlope_nonneg : 0 ≤ unitBumpSlope :=
  (abs_nonneg _).trans (abs_deriv_unitBump_le 0)

theorem patchTestConst_le {L R₀ c r : ℝ} (hL : 0 < L) (hr : 0 < r) (hrc : r ≤ c) :
    patchTestConst L R₀ r ≤ patchBoundConst L R₀ c * r⁻¹ ^ 3 := by
  have hS := unitBumpSlope_nonneg
  set B := patchCutoffBound L R₀
  set S := unitBumpSlope
  set q := r⁻¹ with hq
  have hq0 : 0 < q := inv_pos.2 hr
  have hqr : q * r = 1 := inv_mul_cancel₀ hr.ne'
  unfold patchTestConst patchBoundConst
  rw [← Real.sqrt_sq (by positivity : 0 ≤ q ^ 3), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have e1 : (B * (q * q)) ^ 2 = B ^ 2 * r ^ 2 * (q ^ 3) ^ 2 := by
    have : q * q = r * q ^ 3 := by
      calc q * q = (q * r) * (q * q) := by rw [hqr, one_mul]
        _ = r * q ^ 3 := by ring
    rw [this]; ring
  have e2 : (B * (q * (q + S / r ^ 2))) ^ 2 = B ^ 2 * (r + S) ^ 2 * (q ^ 3) ^ 2 := by
    have : q * (q + S / r ^ 2) = (r + S) * q ^ 3 := by
      rw [div_eq_mul_inv, ← inv_pow, ← hq]
      calc q * (q + S * q ^ 2) = (q * r) * (q * q) + S * q ^ 3 := by rw [hqr]; ring
        _ = (r + S) * q ^ 3 := by ring
    rw [this]; ring
  rw [e1, e2]
  have h1 : r ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hr.le hrc 2
  have h2 : (r + S) ^ 2 ≤ (c + S) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hB : 0 ≤ B ^ 2 := sq_nonneg _
  have hQ : 0 ≤ (q ^ 3) ^ 2 := sq_nonneg _
  have hL3 : 0 ≤ L ^ 3 := by positivity
  have : B ^ 2 * r ^ 2 * (q ^ 3) ^ 2 + 3 * (B ^ 2 * (r + S) ^ 2 * (q ^ 3) ^ 2) ≤
      B ^ 2 * (c ^ 2 + 3 * (c + S) ^ 2) * (q ^ 3) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (add_le_add h1 (mul_le_mul_of_nonneg_left h2
      (by norm_num : (0:ℝ) ≤ 3))) (mul_nonneg hB hQ)
    nlinarith
  calc L ^ 3 * (B ^ 2 * r ^ 2 * (q ^ 3) ^ 2 + 3 * (B ^ 2 * (r + S) ^ 2 * (q ^ 3) ^ 2))
      ≤ L ^ 3 * (B ^ 2 * (c ^ 2 + 3 * (c + S) ^ 2) * (q ^ 3) ^ 2) :=
        mul_le_mul_of_nonneg_left this hL3
    _ = _ := by ring

/-! ## Ball geometry -/

theorem supNorm3_le_of_mem_closedBall {p y : R3} {s : ℝ} (hy : y ∈ closedBall p s) :
    supNorm3 y ≤ supNorm3 p + s := by
  have := supNorm3_le_add y p
  rw [mem_closedBall, dist_eq_norm] at hy
  linarith

theorem le_supNorm3_of_mem_closedBall {p y : R3} {s : ℝ} (hy : y ∈ closedBall p s) :
    supNorm3 p - s ≤ supNorm3 y := by
  have := supNorm3_le_add p y
  rw [mem_closedBall, dist_eq_norm, norm_sub_rev] at hy
  linarith

/-- A closed ball whose `‖·‖_∞`-reach stays below `L/2` lies in the box. -/
theorem closedBall_subset_box {L : ℝ} {p : R3} {s : ℝ} (hs : supNorm3 p + s < L / 2) :
    closedBall p s ⊆ boxSetND b3 L := fun y hy =>
  frameSet_subset_box hs ⟨supNorm3_nonneg y, supNorm3_le_of_mem_closedBall hy⟩

/-- The `L²` mass of the value component on a set inside the box is at most `‖w‖²`. -/
theorem setIntegral_sq_le_of_subset_box {L : ℝ} (w : H1Box3 L) {s : Set R3}
    (hs : MeasurableSet s) (hsub : s ⊆ boxSetND b3 L) :
    ∫ x in s, h1c w 0 x ^ 2 ≤ ‖h1ValLp L w‖ ^ 2 := by
  have he : ∫ x in s, h1c w 0 x ^ 2 = ∫ x in s, h1c w 0 x ^ 2 ∂(μBox3 L) := by
    rw [μBox3, Measure.restrict_restrict hs, inter_eq_left.2 hsub]
  rw [he, ← h1ValNormSq, h1ValNormSq_eq_h1c]
  exact setIntegral_le_integral (integrable_sq_of_memLp (memLp_h1c L w 0))
    (ae_of_all _ fun x => sq_nonneg _)

theorem dist_frontPoint (m m' : ℝ) : dist (frontPoint m) (frontPoint m') = |m - m'| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [frontPoint, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem supNorm3_frontPoint {m : ℝ} (hm : 0 ≤ m) : supNorm3 (frontPoint m) = m := by
  simp [supNorm3, frontPoint, abs_of_nonneg hm, hm]

theorem slabChart_symm_frontPoint (L d : ℝ) :
    (slabChart L).symm (frontPoint (L / 2 + d)) = frontCentre d := by
  rw [slabChart_symm_apply]
  ext i; fin_cases i <;> simp [frontPoint, frontCentre]

/-! ## The difference of the two lifts is weakly harmonic off the unknown region -/

section Weak

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
  (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)

include hA₁ hE₁ hA₂ hE₂ in
theorem liftDiff_mem_H10 (g : H1Box3 L) :
    weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g ∈
      H10Box3 L hL := by
  have h := sub_mem (weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ g)
    (weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ g)
  rwa [sub_sub_sub_cancel_right] at h

include hA₁ hE₁ hA₂ hE₂ in
/-- **Weak harmonicity of `w = u₁ - u₂` off the unknown region.** -/
theorem h1AnisoBilin_liftDiff_eq_zero (g : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hb : VanishesBoxBdryR L φ)
    (hφA : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ∀ j : Fin 3, gradVec φ x j = 0) :
    h1AnisoBilin L (fun _ => 1)
      (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g)
      (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := by
  rw [← weakAnisoDtNPairing_sub_eq_collar hL hc_min hA₁ hE₁ hA₂ hE₂ g (hφ.of_le (by norm_num))
    hφA]
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ g _ (embH1_mem_H10Box3 hL hφ hb),
    weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ g _ (embH1_mem_H10Box3 hL hφ hb), sub_self]

include hA₁ hE₁ hA₂ hE₂ in
/-- The value bound `‖w‖ ≤ 2 (1 + L (1 + C/c)) ‖g‖_{H¹}`. -/
theorem norm_h1ValLp_liftDiff_le (hc_le : c_min ≤ C_max) (g : H1Box3 L) :
    ‖h1ValLp L (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
        weakAnisoDirichletLift hL hc_min hA₂ hE₂ g)‖ ≤
      2 * (1 + L * (1 + C_max / c_min)) * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) := by
  have hCc : 0 ≤ C_max / c_min := div_nonneg (by linarith) hc_min.le
  have hV0 : 0 ≤ h1ValNormSq L g := by unfold h1ValNormSq; positivity
  have hG0 : 0 ≤ h1GradNormSq L g := by unfold h1GradNormSq; positivity
  have hVN : Real.sqrt (h1ValNormSq L g) ≤ Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) :=
    Real.sqrt_le_sqrt (by linarith)
  have hGN : Real.sqrt (h1GradNormSq L g) ≤ Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) :=
    Real.sqrt_le_sqrt (by linarith)
  have hk : ∀ {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
      (hE : IsAnisoElliptic c_min C_max A),
      ‖h1ValLp L (weakAnisoDirichletLift hL hc_min hA hE g)‖ ≤
        (1 + L * (1 + C_max / c_min)) * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) := by
    intro A hA hE
    have h := weakAnisoDirichletLift_val_le hL hc_min hA hE g
    rw [sqrt_h1ValNormSq] at h
    have := mul_le_mul_of_nonneg_left hGN (by positivity : 0 ≤ L * (1 + C_max / c_min))
    nlinarith
  rw [map_sub]
  refine (norm_sub_le _ _).trans ?_
  have := hk hA₁ hE₁
  have := hk hA₂ hE₂
  linarith

end Weak

theorem contDiff_two_of_top {ψ : R3 → ℝ} (h : ContDiff ℝ ∞ ψ) : ContDiff ℝ 2 ψ :=
  h.of_le (by simp)

/-- A function vanishing on `{x₀ ≤ R₀}` has zero gradient at points of `B̄(0, R)`, `R < R₀`. -/
theorem gradVec_eq_zero_of_halfspace {φ : R3 → ℝ} {R R₀ : ℝ} (hRR : R < R₀)
    (hφ : ∀ x : R3, x 0 ≤ R₀ → φ x = 0) {x : R3} (hx : ‖x‖ ≤ R) (j : Fin 3) :
    gradVec φ x j = 0 := by
  refine gradVec_eq_zero_of_eventuallyEq (c := 0) ?_ j
  have hx0 : x 0 < R₀ := (le_abs_self _).trans_lt ((abs_apply_le_norm3 x 0).trans_lt
    (hx.trans_lt hRR))
  have hopen : IsOpen {y : R3 | y 0 < R₀} :=
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous continuous_const
  filter_upwards [hopen.mem_nhds hx0] with y hy
  exact hφ y (le_of_lt hy)

/-- A function supported in a ball avoiding `B̄(0, R)` has zero gradient on `B̄(0, R)`. -/
theorem gradVec_eq_zero_of_tsupport {φ : R3 → ℝ} {p : R3} {s R : ℝ}
    (hφ : tsupport φ ⊆ ball p s) (havoid : ∀ y ∈ ball p s, R < ‖y‖) {x : R3} (hx : ‖x‖ ≤ R)
    (j : Fin 3) : gradVec φ x j = 0 := by
  refine gradVec_eq_zero_of_eventuallyEq (c := 0) ?_ j
  have hx' : x ∉ tsupport φ := fun h => absurd hx (not_le.2 (havoid x (hφ h)))
  exact notMem_tsupport_iff_eventuallyEq.1 hx'

/-! ## Constants of the front start -/

/-- The `C²` constant of the smooth slab representative, per unit `‖w‖`. -/
def frontK (L R : ℝ) : ℝ := slabRepConst L (L / 2 - lossR₀ L R)

/-- `K₁ = K (r₃ + 1)`. -/
def frontK₁ (L R : ℝ) : ℝ := frontK L R * (frontR₃ L R + 1)

/-- Volumes of the half-ball radii around `(0, 0, -d)`. -/
def frontVol (L R r : ℝ) : ℝ := volume.real (closedBall (frontCentre (frontD L R)) r)

/-- The face Cauchy-data rate per unit `‖w‖` is `faceRateConst · ε^{1/4}`. -/
def faceRateConst (L R : ℝ) : ℝ :=
  patchBoundConst L (lossR₀ L R) (lossUnit L R) * (lossUnit L R)⁻¹ ^ 3 +
    2 * lossUnit L R * frontK L R + 1

/-- The normalised face normal-derivative bound `ε' = faceRateConst · ε^{1/4}`. -/
def faceRate (L R ε : ℝ) : ℝ := faceRateConst L R * ε ^ (1 / 4 : ℝ)

/-- The three-ball exponent of the front half balls. -/
def frontExp (L R : ℝ) : ℝ := threeBallExponent (frontD L R) (frontR₂ L R) (frontR₃ L R)

/-- The (nonnegative part of the) constant of `front_ball_holder` in this geometry. -/
def frontHolderConst (L R : ℝ) : ℝ :=
  max (faceHolderConst 2 (frontD L R) (frontR₂ L R) (frontR₃ L R) (frontRho L R) (frontK₁ L R)
    (frontK₁ L R ^ 2 * frontVol L R (frontR₃ L R)) (frontVol L R (frontR₂ L R))) 0

/-- The smallness of `ε` that `front_ball_holder` needs, written in `ε' = faceRate L R ε`. -/
def FaceRateSmall (L R ε : ℝ) : Prop :=
  faceRate L R ε ≤ 1 ∧ frontD L R + Real.sqrt (faceRate L R ε) < frontR₂ L R ∧
    (capConst 2 (frontD L R) (frontK₁ L R) (frontVol L R (frontR₂ L R)) + 1) *
      Real.sqrt (faceRate L R ε) ≤ 1

/-- The front point `m = b' + ρ` of the chain. -/
def frontM (L R : ℝ) : ℝ := frameB' L R + chainRad L R

/-- The lift constant `2 (1 + L (1 + C/c))`. -/
def liftConst (L c_min C_max : ℝ) : ℝ := 2 * (1 + L * (1 + C_max / c_min))

theorem frontK_nonneg {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) : 0 ≤ frontK L R :=
  slabRepConst_nonneg hL (lossR₀_lt hRL)

theorem faceRateConst_pos {L R : ℝ} (hL : 0 < L) (hRL : 2 * R < L) : 0 < faceRateConst L R := by
  have hu := lossUnit_pos hRL
  have hK := frontK_nonneg hL hRL
  have hP : 0 ≤ patchBoundConst L (lossR₀ L R) (lossUnit L R) := Real.sqrt_nonneg _
  unfold faceRateConst; positivity

theorem frontHolderConst_nonneg (L R : ℝ) : 0 ≤ frontHolderConst L R := le_max_right _ _

theorem liftConst_ge_one {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (hc_le : c_min ≤ C_max) : 1 ≤ liftConst L c_min C_max := by
  have : 0 ≤ C_max / c_min := div_nonneg (by linarith) hc_min.le
  unfold liftConst; nlinarith

/-- Pure real step of the face rate: dividing the `S2` bound by `N = lc · N_g`. -/
theorem abs_inv_mul_le_rate {N Ng lc ε P K W r X : ℝ} (hNg : N = lc * Ng) (hN : 0 < N)
    (hlc : 1 ≤ lc) (hW : W ≤ N) (hK : 0 ≤ K) (hr : 0 ≤ r) (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (hX : |X| ≤ ε * Ng * P + 2 * r * (K * W)) : |N⁻¹ * X| ≤ ε * P + 2 * r * K := by
  rw [abs_mul, abs_inv, abs_of_pos hN, inv_mul_le_iff₀ hN]
  have hNg0 : 0 ≤ Ng := by
    by_contra h; have h := lt_of_not_ge h; nlinarith
  have hεP : 0 ≤ ε * P := mul_nonneg hε hP
  have h1 : ε * Ng * P ≤ N * (ε * P) := by
    rw [hNg]; nlinarith [mul_nonneg hNg0 hεP]
  have h2 : 2 * r * (K * W) ≤ N * (2 * r * K) := by
    have : 0 ≤ 2 * r * K := by positivity
    nlinarith
  linarith

/-- `ε · patchTestConst(u ε^{1/4}) + 2 (u ε^{1/4}) K ≤ faceRate L R ε`. -/
theorem patch_rate_le {L R ε : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ε * patchTestConst L (lossR₀ L R) (lossUnit L R * ε ^ (1 / 4 : ℝ)) +
        2 * (lossUnit L R * ε ^ (1 / 4 : ℝ)) * frontK L R ≤ faceRate L R ε := by
  have hu := lossUnit_pos hRL
  set u := lossUnit L R
  set t := ε ^ (1 / 4 : ℝ) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hε _
  have ht1 : t ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have ht4 : t ^ 4 = ε := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
  have hr : 0 < u * t := mul_pos hu ht0
  have hru : u * t ≤ u := by nlinarith
  have hP := patchTestConst_le (R₀ := lossR₀ L R) hL hr hru
  set P := patchBoundConst L (lossR₀ L R) u
  have hP0 : 0 ≤ P := Real.sqrt_nonneg _
  have hK := frontK_nonneg hL hRL
  have e : ε * (P * (u * t)⁻¹ ^ 3) = P * u⁻¹ ^ 3 * t := by
    rw [← ht4, mul_inv, mul_pow]
    field_simp
  have h1 : ε * patchTestConst L (lossR₀ L R) (u * t) ≤ P * u⁻¹ ^ 3 * t := by
    rw [← e]; exact mul_le_mul_of_nonneg_left hP hε.le
  unfold faceRate faceRateConst
  rw [← ht]
  nlinarith

/-! ## Step D + front start: `L²` smallness of `w` at the front ball -/

section Front

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
  (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)

theorem frontM_eq (L R : ℝ) : frontM L R = L / 2 - 9 * chainRad L R := by
  unfold frontM frameB' chainRad; ring

include hA₁ hE₁ hA₂ hE₂ in
/-- **Front start.** From the patch data (`hdata`: on every patch test of radius `r ≤ u` centred
in the face square `|y₁|, |y₂| ≤ r₃`, the DtN pairing difference is at most
`ε ‖g‖_{H¹} patchTestConst`), the value component of `w = u₁ - u₂` has `L²` mass at most
`N² · frontHolderConst · ε'^{θ/2}` on the front ball `B̄((m, 0, 0), ρ)`,
`N = liftConst · ‖g‖_{H¹}`, `ε' = faceRate L R ε`. -/
theorem front_mass_le {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hc_le : c_min ≤ C_max)
    (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hdata : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R → |y₀.1| ≤ frontR₃ L R →
      |y₀.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          patchTestConst L (lossR₀ L R) r) :
    ∫ y in closedBall (frontPoint (frontM L R)) (chainRad L R),
        h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
          weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 y ^ 2 ≤
      (liftConst L c_min C_max * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)) ^ 2 *
        (frontHolderConst L R * faceRate L R ε ^ (frontExp L R / 2)) := by
  have hu := lossUnit_pos hRL
  set u := lossUnit L R with hu_def
  set R₀ := lossR₀ L R with hR₀_def
  have hR₀ : R₀ < L / 2 := lossR₀_lt hRL
  have hR₀lo : -L / 2 ≤ R₀ := by rw [hR₀_def]; unfold lossR₀; linarith
  have hRR₀ : R < R₀ := by rw [hR₀_def]; unfold lossR₀; linarith
  have hL8 : 8 * u ≤ L / 2 := by rw [hu_def]; unfold lossUnit; linarith
  set w := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
    with hw_def
  have hw := liftDiff_mem_H10 hL hc_min hA₁ hE₁ hA₂ hE₂ g
  have hharm1 : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun φ hφ hb h0 => h1AnisoBilin_liftDiff_eq_zero hL hc_min hA₁ hE₁ hA₂ hE₂ g hφ hb
      fun x hx j => gradVec_eq_zero_of_halfspace hRR₀ h0 (hS x hx) j
  obtain ⟨U, hU, hΔ, hae, hface, hbd, hS2⟩ := exists_slab_rep_face_bound hL hR₀lo hR₀ hw hharm1
  have hq : (L / 2 - R₀) / 4 = u := by rw [hR₀_def, half_sub_lossR₀]; ring
  rw [hq] at hΔ hae hbd
  set K := frontK L R with hK_def
  have hK : 0 ≤ K := frontK_nonneg hL hRL
  rw [show slabRepConst L (L / 2 - R₀) = K from rfl] at hS2 hbd
  set Ng := Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) with hNg_def
  set lc := liftConst L c_min C_max with hlc_def
  have hlc : 1 ≤ lc := liftConst_ge_one hL hc_min hc_le
  set N := lc * Ng with hN_def
  have hN0 : 0 ≤ N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hwN : ‖h1ValLp L w‖ ≤ N := norm_h1ValLp_liftDiff_le hL hc_min hA₁ hE₁ hA₂ hE₂ hc_le g
  -- the front ball
  set ρc := chainRad L R with hρc_def
  have hρc : 0 < ρc := by rw [hρc_def]; unfold chainRad; linarith
  have hρu : 40 * ρc = u := by rw [hρc_def]; unfold chainRad; ring
  set m := frontM L R with hm_def
  have hm : m = L / 2 - 9 * ρc := frontM_eq L R
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  have hballbox : closedBall (frontPoint m) ρc ⊆ boxSetND b3 L :=
    closedBall_subset_box (by rw [supNorm3_frontPoint hm0, hm]; linarith)
  have hx0 : ∀ x ∈ closedBall (frontPoint m) ρc, |x 0 - m| ≤ ρc := fun x hx => by
    have := abs_coord_le_dist x (frontPoint m) 0
    simp only [frontPoint] at this
    simpa using this.trans hx
  by_cases hNz : N = 0
  · have h := (setIntegral_sq_le_of_subset_box w measurableSet_closedBall hballbox).trans
      (pow_le_pow_left₀ (norm_nonneg _) hwN 2)
    rw [hNz] at h ⊢
    simpa using h
  have hNpos : 0 < N := lt_of_le_of_ne hN0 (Ne.symm hNz)
  set U' : R3 → ℝ := N⁻¹ • U with hU'_def
  have hU' : ContDiff ℝ ∞ U' := hU.const_smul N⁻¹
  have hUd : Differentiable ℝ U := hU.differentiable (by simp)
  set ε' := faceRate L R ε with hε'_def
  have hε'0 : 0 < ε' := mul_pos (faceRateConst_pos hL hRL) (Real.rpow_pos_of_pos hε _)
  obtain ⟨hε'1, hdr, hsmall⟩ := hsm
  have hΔ' : ∀ x : R3, L / 2 - u < x 0 → x 0 < L / 2 → Δ U' x = 0 := fun x h1 h2 => by
    rw [hU'_def, _root_.InnerProductSpace.laplacian_smul _ ((hU.of_le (by simp)).contDiffAt),
      hΔ x (by rw [abs_lt]; constructor <;> linarith), smul_zero]
  have hzero' : ∀ x : R3, x 0 = L / 2 → U' x = 0 := fun x hx => by
    simp [hU'_def, hface x hx]
  have hr₃ : frontR₃ L R = 3 * u / 4 := by rw [hu_def]; rfl
  have hnormal' : ∀ x : R3, x 0 = L / 2 → |x 1| ≤ frontR₃ L R → |x 2| ≤ frontR₃ L R →
      |fderiv ℝ U' x (EuclideanSpace.single 0 1)| ≤ ε' := by
    intro x hx h1 h2
    have hxe : x = faceAt L (x 1, x 2) := by
      ext i; fin_cases i <;> simp [faceAt, hx]
    rw [hU'_def, fderiv_const_smul (hUd x)]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    set t := ε ^ (1 / 4 : ℝ) with ht
    have ht0 : 0 < t := Real.rpow_pos_of_pos hε _
    have ht1 : t ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
    set r := u * t with hr_def
    have hr : 0 < r := mul_pos hu ht0
    have hru : r ≤ u := by rw [hr_def]; nlinarith
    rw [hr₃] at h1 h2
    set η := ε * Ng * patchTestConst L R₀ r
    have hη : |h1AnisoBilin L (fun _ => 1) w (embH1 L hL (patchTest L R₀ (x 1, x 2) r)
        ((contDiff_patchTest L R₀ (x 1, x 2) r).of_le (by simp)))| ≤ η := by
      rw [hw_def, ← weakAnisoDtNPairing_sub_eq_collar hL hc_min hA₁ hE₁ hA₂ hE₂ g
        ((contDiff_patchTest L R₀ (x 1, x 2) r).of_le (by simp))
        (fun y hy j => gradVec_eq_zero_of_halfspace (R₀ := (R₀ + L / 2) / 2) (by linarith)
          (fun z hz => patchTest_eq_zero hR₀ _ r hz) (hS y hy) j)]
      exact hdata (x 1, x 2) r hr hru (by rw [hr₃]; exact h1) (by rw [hr₃]; exact h2)
    have hb := hS2 r η (x 1, x 2) hr
      (by have := (abs_le.1 h1).1; dsimp only; linarith)
      (by have := (abs_le.1 h1).2; dsimp only; linarith)
      (by have := (abs_le.1 h2).1; dsimp only; linarith)
      (by have := (abs_le.1 h2).2; dsimp only; linarith) hη
    rw [← hxe] at hb
    have hP := patch_rate_le hL hRL hε hε1
    rw [← hu_def, ← ht, ← hr_def, ← hK_def, ← hR₀_def, ← hε'_def] at hP
    have := abs_inv_mul_le_rate (X := fderiv ℝ U x (EuclideanSpace.single 0 1))
      (P := patchTestConst L R₀ r) hN_def hNpos hlc hwN hK hr.le hε.le
      (by unfold patchTestConst; exact Real.sqrt_nonneg _) hb
    linarith
  have hbd' : ∀ x : R3, L / 2 - frontR₃ L R ≤ x 0 → x 0 ≤ L / 2 → ∀ k ≤ 2,
      ‖iteratedFDeriv ℝ k U' x‖ ≤ K := by
    intro x h1 h2 k hk
    rw [hU'_def, iteratedFDeriv_const_smul_apply ((hU.of_le (by simp)).contDiffAt), norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hNpos, inv_mul_le_iff₀ hNpos]
    have hr₃u : frontR₃ L R ≤ u := by rw [hr₃]; linarith
    refine (hbd x (by rw [abs_le]; constructor <;> linarith) k hk).trans ?_
    rw [mul_comm N K]
    exact mul_le_mul_of_nonneg_left hwN hK
  have hball' : ∀ x ∈ closedBall (frontPoint m) ρc, x 0 < L / 2 ∧
      dist ((slabChart L).symm x) (frontCentre (frontD L R)) ≤ frontRho L R := by
    intro x hx
    have h := hx0 x hx
    refine ⟨by rw [abs_le] at h; linarith, ?_⟩
    rw [← slabChart_symm_frontPoint L (frontD L R), (slabChart L).symm.dist_eq]
    refine (dist_triangle x (frontPoint m) _).trans ?_
    have hd : frontD L R = u / 8 := by rw [hu_def]; rfl
    have hρh : frontRho L R = 3 * u / 8 := by rw [hu_def]; rfl
    rw [dist_frontPoint, abs_of_nonpos (by rw [hd]; linarith [hm, hρu]), hρh, hd]
    have := mem_closedBall.1 hx
    linarith [hm, hρu]
  have hd0 : 0 < frontD L R := by unfold frontD; linarith
  have h23 : frontR₂ L R < frontR₃ L R := by unfold frontR₂ frontR₃; linarith
  have h3 : frontR₃ L R < u := by rw [hr₃]; linarith
  have hρ0 : 0 ≤ frontRho L R := by unfold frontRho; linarith
  have hρ2 : frontRho L R < frontR₂ L R := by unfold frontRho frontR₂; linarith
  have hF := front_ball_holder (L := L) hU' hΔ' hzero' hnormal' hbd' hd0 hdr h23 h3 hρ0 hρ2
    hε'0 hε'1 hK hsmall hball'
  -- transfer from `U'` to `w`
  have hae' : ∀ᵐ x ∂volume, x ∈ closedBall (frontPoint m) ρc →
      h1c w 0 x ^ 2 = N ^ 2 * U' x ^ 2 := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hballbox (show ∀ᵐ x ∂(volume.restrict
      (boxSetND b3 L)), L / 2 - u < x 0 → U x = (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 from hae)
    filter_upwards [(ae_restrict_iff' measurableSet_closedBall).1 h1] with x hx hxb
    have h := hx0 x hxb
    rw [abs_le] at h
    have := hx hxb (by linarith)
    simp only [hU'_def, Pi.smul_apply, smul_eq_mul, h1c]
    rw [← this]
    field_simp
  rw [setIntegral_congr_ae measurableSet_closedBall hae', integral_const_mul]
  refine mul_le_mul_of_nonneg_left (hF.trans ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hε'0.le _)

end Front

/-! ## Step E': the chain around the frame -/

/-- Number of chain steps per segment: `⌈4 (b' + ρ)/ρ⌉ + 1`. -/
def chainSteps (L R : ℝ) : ℕ := ⌈4 * (frameB' L R + chainRad L R) / chainRad L R⌉₊ + 1

/-- The chain exponent `t = θ_c^{4N}`. -/
def chainT (L R : ℝ) : ℝ := chainExponent ^ (4 * chainSteps L R)

/-- The number of grid balls covering the frame. -/
def frameConst (L R : ℝ) : ℝ := ((gridN (frameB' L R) (chainRad L R) + 1) ^ 3 : ℕ)

/-- `∫_{frame} w² ≤ N² · frameRate`. -/
def frameRate (L R ε : ℝ) : ℝ :=
  frameConst L R * (frontHolderConst L R * faceRate L R ε ^ (frontExp L R / 2)) ^ chainT L R

theorem chainT_pos (L R : ℝ) : 0 < chainT L R := pow_pos chainExponent_mem.1 _

theorem frameRate_nonneg {L R ε : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hε : 0 ≤ ε) :
    0 ≤ frameRate L R ε := by
  unfold frameRate frameConst
  exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg (frontHolderConst_nonneg L R)
    (Real.rpow_nonneg (mul_nonneg (faceRateConst_pos hL hRL).le (Real.rpow_nonneg hε _)) _)) _)

/-- `(N² Q)^t (N²)^{1-t} = N² Q^t`. -/
theorem rpow_mul_rpow_one_sub {a Q t : ℝ} (ha : 0 ≤ a) (hQ : 0 ≤ Q) :
    (a * Q) ^ t * a ^ (1 - t) = a * Q ^ t := by
  rw [Real.mul_rpow ha hQ, mul_right_comm, ← Real.rpow_add' ha (by norm_num), add_sub_cancel,
    Real.rpow_one]

section Frame

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
  (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)

include hA₁ hE₁ hA₂ hE₂ in
/-- **`L²` smallness of `w` on the whole frame** `a' ≤ ‖x‖_∞ ≤ b'`. -/
theorem frame_mass_le {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hc_le : c_min ≤ C_max)
    (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hdata : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R → |y₀.1| ≤ frontR₃ L R →
      |y₀.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          patchTestConst L (lossR₀ L R) r) :
    ∫ x in frameSet (frameA' L R) (frameB' L R),
        h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
          weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 x ^ 2 ≤
      (liftConst L c_min C_max * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)) ^ 2 *
        frameRate L R ε := by
  have hu := lossUnit_pos hRL
  set u := lossUnit L R with hu_def
  set ρ := chainRad L R with hρ_def
  have hρ : 0 < ρ := by rw [hρ_def]; unfold chainRad; linarith
  have hρu : u = 40 * ρ := by rw [hρ_def]; unfold chainRad; ring
  have ha' : frameA' L R = R + 10 * ρ := by unfold frameA'; rw [← hu_def, hρu]; ring
  have hb' : frameB' L R = L / 2 - 10 * ρ := by unfold frameB'; rw [← hu_def, hρu]; ring
  set w := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
    with hw_def
  set N := liftConst L c_min C_max * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) with hN_def
  have hlc := liftConst_ge_one hL hc_min hc_le
  have hN0 : 0 ≤ N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hwN : ‖h1ValLp L w‖ ≤ N := norm_h1ValLp_liftDiff_le hL hc_min hA₁ hE₁ hA₂ hE₂ hc_le g
  set Q := frontHolderConst L R * faceRate L R ε ^ (frontExp L R / 2) with hQ_def
  have hQ : 0 ≤ Q := mul_nonneg (frontHolderConst_nonneg L R)
    (Real.rpow_nonneg (mul_pos (faceRateConst_pos hL hRL) (Real.rpow_pos_of_pos hε _)).le _)
  have h0 := front_mass_le hL hc_min hA₁ hE₁ hA₂ hE₂ hR hRL hc_le hS g hε hε1 hsm hdata
  rw [← hQ_def, ← hN_def] at h0
  have hfr : ∀ x ∈ frameSet (frameA' L R - ρ) (frameB' L R + ρ),
      R + 9 * ρ ≤ supNorm3 x ∧ supNorm3 x ≤ L / 2 - 9 * ρ := fun x hx => by
    obtain ⟨h1, h2⟩ := hx
    rw [ha'] at h1; rw [hb'] at h2
    constructor <;> linarith
  have hlen : 4 * (frameB' L R + ρ) ≤ (chainSteps L R : ℝ) * ρ := by
    unfold chainSteps
    have h := Nat.le_ceil (4 * (frameB' L R + ρ) / ρ)
    rw [div_le_iff₀ hρ] at h
    push_cast
    nlinarith
  have hmain := setIntegral_frameSet_sq_le_of_front (w := h1c w 0) (a' := frameA' L R)
    (b' := frameB' L R) (ρ := ρ) (M := N ^ 2) (δ₀ := N ^ 2 * Q) (N := chainSteps L R)
    (by unfold chainSteps; omega) hρ (sq_nonneg _) (mul_nonneg (sq_nonneg _) hQ)
    (by rw [ha']; linarith) hlen
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hfr x hx
      have hball : closedBall x (8 * ρ) ⊆ boxSetND b3 L := closedBall_subset_box (by linarith)
      have havoid : ∀ y ∈ ball x (8 * ρ), R < ‖y‖ := fun y hy => by
        have := (supNorm3_mem_ball hy).1
        have := supNorm3_le_norm y
        linarith
      obtain ⟨U, hU, hΔ, hae⟩ := exists_smooth_harmonic_rep_ball hL w (by positivity) hball
        (fun φ hφ hsupp => h1AnisoBilin_liftDiff_eq_zero hL hc_min hA₁ hE₁ hA₂ hE₂ g
          (contDiff_two_of_top hφ) (vanishesBoxBdryR_of_tsupport hL hball hsupp)
          fun y hy j => gradVec_eq_zero_of_tsupport hsupp havoid (hS y hy) j)
      have h84 : 8 * ρ / 2 = 4 * ρ := by ring
      rw [h84] at hΔ hae
      exact ⟨U, hU, hΔ, hae.mono fun _ h => h.symm⟩)
    (fun x hx => by
      obtain ⟨h1, h2⟩ := hfr x hx
      exact (setIntegral_sq_le_of_subset_box w measurableSet_closedBall
        (closedBall_subset_box (by linarith))).trans (pow_le_pow_left₀ (norm_nonneg _) hwN 2))
    h0
  refine hmain.trans (le_of_eq ?_)
  rw [rpow_mul_rpow_one_sub (sq_nonneg N) hQ]
  unfold frameRate chainT frameConst
  rw [← hQ_def]
  push_cast
  ring

end Frame

/-! ## Step F: the shell estimate with the frame bound -/

/-- The real loss factor: `|⟨Λ₁ g, h⟩ - ⟨Λ₂ g, h⟩| ≤ lossLam · ‖g‖_{H¹} ‖h‖_{H¹}`. -/
def lossLam (L R c_min C_max ε : ℝ) : ℝ :=
  6 * psiSlope (frameA L R) (frameB L R) * (1 + L) * (1 + C_max / c_min) *
    (1 + Real.sqrt 3 * zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R)) *
      liftConst L c_min C_max * Real.sqrt (frameRate L R ε)

theorem frame_order {L R : ℝ} (hR : 0 < R) (hRL : 2 * R < L) :
    R < frameA' L R ∧ frameA' L R < frameA L R ∧ frameA L R < frameB L R ∧
      frameB L R < frameB' L R ∧ frameB' L R < L / 2 ∧ 0 ≤ frameA L R := by
  have hu := lossUnit_pos hRL
  have h8 : L / 2 - R = 8 * lossUnit L R := by unfold lossUnit; ring
  unfold frameA frameB frameA' frameB'
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem lossLam_nonneg {L R c_min C_max ε : ℝ} (hR : 0 < R) (hRL : 2 * R < L) (hL : 0 < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) : 0 ≤ lossLam L R c_min C_max ε := by
  obtain ⟨-, ha, hab, hb, -, -⟩ := frame_order hR hRL
  have h1 := psiSlope_nonneg hab
  have h2 := zetaSlope_nonneg ha hb
  have h3 : 0 ≤ C_max / c_min := div_nonneg (by linarith) hc_min.le
  have h4 := liftConst_ge_one hL hc_min hc_le
  unfold lossLam
  have : 0 ≤ 1 + Real.sqrt 3 * zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R) :=
    by positivity
  have : 0 ≤ Real.sqrt (frameRate L R ε) := Real.sqrt_nonneg _
  have : 0 ≤ liftConst L c_min C_max := by linarith
  positivity

section Shell

variable {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
  (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
  (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)

include hA₁ hE₁ hA₂ hE₂ in
/-- **Real partial-to-full loss (anisotropic, identity outside `B̄(0, R)`).** -/
theorem abs_pairing_sub_le_lossLam {R : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hc_le : c_min ≤ C_max) (hS : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ‖x‖ ≤ R) (g : H1Box3 L)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hsm : FaceRateSmall L R ε)
    (hdata : ∀ (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R → |y₀.1| ≤ frontR₃ L R →
      |y₀.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL (patchTest L (lossR₀ L R) y₀ r)
            ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
          patchTestConst L (lossR₀ L R) r)
    {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) :
    |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL h (hh.of_le (by norm_num))) -
        weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      lossLam L R c_min C_max ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) *
        Real.sqrt (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
          h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num)))) := by
  obtain ⟨hRa', ha, hab, hb, hb'L, ha0⟩ := frame_order hR hRL
  have hbL : frameB L R ≤ L / 2 := by linarith
  obtain ⟨hψ, hψb, hψA, hKψ, hζ, hζ1, hKζ, hζA, hψζ⟩ := shell_inputs (L := L) ha0 ha hab hb hbL
    (S := fun x => A₁ x ≠ 1 ∨ A₂ x ≠ 1)
    (fun x hx => (supNorm3_le_norm x).trans_lt ((hS x hx).trans_lt hRa'))
  have hsh := abs_weakAnisoDtNPairing_sub_le_shell hL hc_min hA₁ hE₁ hA₂ hE₂ hψ hψb hψA hKψ hζ
    hζ1 hKζ hζA hψζ g hh
  set w := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
    with hw_def
  set zS := zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R)
  set Kψ := psiSlope (frameA L R) (frameB L R)
  have hzS : 0 ≤ zS := zetaSlope_nonneg ha hb
  have hKψ0 : 0 ≤ Kψ := psiSlope_nonneg hab
  have hint : Integrable (fun x => h1c w 0 x ^ 2) (μBox3 L) :=
    integrable_sq_of_memLp (memLp_h1c L w 0)
  have hI1 := integral_sq_zetaCut_mul_le ha hb hint
  have hI2 := integral_sq_mul_grad_zetaCut_le ha hb hint
  rw [setIntegral_frameSet_muBox3 hb'L] at hI1 hI2
  have hF := frame_mass_le hL hc_min hA₁ hE₁ hA₂ hE₂ hR hRL hc_le hS g hε hε1 hsm hdata
  rw [← hw_def] at hF
  set F := ∫ x in frameSet (frameA' L R) (frameB' L R), h1c w 0 x ^ 2
  set Ng := Real.sqrt (h1ValNormSq L g + h1GradNormSq L g)
  set lc := liftConst L c_min C_max
  have hlc := liftConst_ge_one hL hc_min hc_le
  set N := lc * Ng with hN_def
  have hN0 : 0 ≤ N := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  set fr := frameRate L R ε
  have hfr : 0 ≤ fr := frameRate_nonneg hL hRL hε.le
  have hsF : Real.sqrt F ≤ N * Real.sqrt fr := by
    rw [← Real.sqrt_sq hN0, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_sqrt hF
  have hs1 : Real.sqrt (∫ x, (zetaCut (frameA' L R) (frameA L R) (frameB L R) (frameB' L R) x *
      h1c w 0 x) ^ 2 ∂(μBox3 L)) ≤ N * Real.sqrt fr :=
    (Real.sqrt_le_sqrt hI1).trans hsF
  have hs2 : Real.sqrt (∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec (zetaCut (frameA' L R)
      (frameA L R) (frameB L R) (frameB' L R)) x j ^ 2 ∂(μBox3 L)) ≤
      Real.sqrt 3 * zS * (N * Real.sqrt fr) := by
    refine (Real.sqrt_le_sqrt hI2).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq hzS]
    exact mul_le_mul_of_nonneg_left hsF (by positivity)
  set Nh := Real.sqrt (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
          h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num))))
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have hCc : 0 ≤ C_max / c_min := div_nonneg (by linarith) hc_min.le
  have hpre : 0 ≤ 6 * Kψ * (1 + L) * (1 + C_max / c_min) := by positivity
  refine hsh.trans ?_
  calc 6 * Kψ * (1 + L) * (1 + C_max / c_min) * (Real.sqrt (∫ x, (zetaCut (frameA' L R)
          (frameA L R) (frameB L R) (frameB' L R) x * h1c w 0 x) ^ 2 ∂(μBox3 L)) +
        Real.sqrt (∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec (zetaCut (frameA' L R)
          (frameA L R) (frameB L R) (frameB' L R)) x j ^ 2 ∂(μBox3 L))) * Nh
      ≤ 6 * Kψ * (1 + L) * (1 + C_max / c_min) *
          (N * Real.sqrt fr + Real.sqrt 3 * zS * (N * Real.sqrt fr)) * Nh :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hs1 hs2) hpre) hNh
    _ = lossLam L R c_min C_max ε * Ng * Nh := by
        unfold lossLam; rw [hN_def]; ring

end Shell

/-! ## Step G: Hölder form and the log loss -/

/-- The Hölder constant: `lossLam = lossHolderConst · ε^{lossExp}`. -/
def lossHolderConst (L R c_min C_max : ℝ) : ℝ :=
  6 * psiSlope (frameA L R) (frameB L R) * (1 + L) * (1 + C_max / c_min) *
    (1 + Real.sqrt 3 * zetaSlope (frameA' L R) (frameA L R) (frameB L R) (frameB' L R)) *
      liftConst L c_min C_max *
        Real.sqrt (frameConst L R * frontHolderConst L R ^ chainT L R *
          faceRateConst L R ^ (frontExp L R / 2 * chainT L R))

/-- The Hölder exponent `θ t / 16`. -/
def lossExp (L R : ℝ) : ℝ := frontExp L R * chainT L R / 16

theorem frameRate_eq {L R ε : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hε : 0 < ε) :
    frameRate L R ε = frameConst L R * frontHolderConst L R ^ chainT L R *
      faceRateConst L R ^ (frontExp L R / 2 * chainT L R) * ε ^ (lossExp L R * 2) := by
  have hc := (faceRateConst_pos hL hRL).le
  have hH := frontHolderConst_nonneg L R
  unfold frameRate faceRate lossExp
  rw [Real.mul_rpow hc (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hε.le,
    Real.mul_rpow hH (mul_nonneg (Real.rpow_nonneg hc _) (Real.rpow_nonneg hε.le _)),
    Real.mul_rpow (Real.rpow_nonneg hc _) (Real.rpow_nonneg hε.le _), ← Real.rpow_mul hc,
    ← Real.rpow_mul hε.le]
  have e : 1 / 4 * (frontExp L R / 2) * chainT L R = frontExp L R * chainT L R / 16 * 2 := by
    ring
  rw [e]; ring

theorem lossLam_eq {L R c_min C_max ε : ℝ} (hL : 0 < L) (hRL : 2 * R < L) (hε : 0 < ε) :
    lossLam L R c_min C_max ε = lossHolderConst L R c_min C_max * ε ^ lossExp L R := by
  have hc := (faceRateConst_pos hL hRL).le
  have hH := frontHolderConst_nonneg L R
  have hG : 0 ≤ frameConst L R := by unfold frameConst; positivity
  have h0 : 0 ≤ frameConst L R * frontHolderConst L R ^ chainT L R *
      faceRateConst L R ^ (frontExp L R / 2 * chainT L R) :=
    mul_nonneg (mul_nonneg hG (Real.rpow_nonneg hH _)) (Real.rpow_nonneg hc _)
  unfold lossLam lossHolderConst
  rw [frameRate_eq hL hRL hε, Real.sqrt_mul h0, Real.sqrt_eq_rpow (ε ^ _), ← Real.rpow_mul hε.le]
  have e : lossExp L R * 2 * (1 / 2) = lossExp L R := by ring
  rw [e]; ring

theorem lossExp_pos {L R : ℝ} (hRL : 2 * R < L) : 0 < lossExp L R := by
  have hu := lossUnit_pos hRL
  have hθ := (threeBallExponent_mem (r₁ := frontD L R) (r₂ := frontR₂ L R) (r₃ := frontR₃ L R)
    (by unfold frontD; linarith) (by unfold frontD frontR₂; linarith)
    (by unfold frontR₂ frontR₃; linarith)).1
  unfold lossExp
  have := chainT_pos L R
  unfold frontExp
  positivity

theorem lossHolderConst_nonneg {L R c_min C_max : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) :
    0 ≤ lossHolderConst L R c_min C_max := by
  have h := lossLam_nonneg (ε := 1) hR hRL hL hc_min hc_le (C_max := C_max)
  rw [lossLam_eq hL hRL one_pos, Real.one_rpow, mul_one] at h
  exact h

/-- The log-loss constant `C₁ = max 1 (4 A (μ / (τ e))^μ)`, `A = lossHolderConst`,
`τ = lossExp`. -/
def singleFaceLossConst (L R c_min C_max μ : ℝ) : ℝ :=
  max 1 (4 * lossHolderConst L R c_min C_max * (μ / (lossExp L R * Real.exp 1)) ^ μ)

theorem four_lossLam_le_lossDist {L R c_min C_max μ ε : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hL : 0 < L) (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hμ : 0 < μ) (hε : 0 < ε)
    (hε1 : ε < 1) :
    4 * lossLam L R c_min C_max ε ≤
      PartialDataSingleFaceLogLog3D.lossDist (singleFaceLossConst L R c_min C_max μ) μ ε := by
  have hA := lossHolderConst_nonneg hR hRL hL hc_min hc_le (C_max := C_max)
  rw [lossLam_eq hL hRL hε, ← mul_assoc]
  refine (holder_le_log_loss (by positivity) hε hε1 (lossExp_pos hRL) hμ).trans ?_
  unfold PartialDataSingleFaceLogLog3D.lossDist singleFaceLossConst
  have hl : 0 < Real.log (1 / ε) :=
    Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hε, hε1⟩)
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hl.le _)

/-! ## `hloss` for isotropic conductivities and the log-log theorem -/

section Iso

open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceLogLog3D
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open scoped FourierTransform

theorem norm_le_of_isoMat3_ne_one {X : Set R3} {R : ℝ} (hXsub : X ⊆ closedBall (0 : R3) R)
    {γ : R3 → ℝ} (hsupp : tsupport (fun x => γ x - 1) ⊆ X) {x : R3}
    (hx : isoMat3 γ x ≠ 1) : ‖x‖ ≤ R := by
  have hγ : γ x ≠ 1 := fun h => hx (by simp [isoMat3, h])
  have hmem : x ∈ X := hsupp (subset_tsupport _ (sub_ne_zero.2 hγ))
  simpa using hXsub hmem

/-- **The partial-to-full loss `hloss` (AH89 rung 2, piece b).** For isotropic `C²`
conductivities equal to `1` off `X ⊆ B̄(0, R)`, `2R < L`, if every patch-test DtN pairing
difference near the face `{x₀ = L/2}` is at most `ε ‖g‖_{H¹} patchTestConst` (`hdata`), and `ε`
is small as in `FaceRateSmall`, then the full complex weak `H¹(Q_L)` DtN pairing difference is at
most `lossDist C₁ μ ε · ‖g₁‖ ‖g₂‖`, with `C₁ = singleFaceLossConst L R c_min C_max μ`. This is
exactly the hypothesis `hloss` of `single_face_loglog_stability_of_partial_to_full_loss_3D_H1`. -/
theorem single_face_partial_to_full_loss_3D {X : Set R3} {R L c_min C_max μ ε : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max) (hμ : 0 < μ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsm : FaceRateSmall L R ε)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdata : ∀ (g : H1Box3 L) (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R →
      |y₀.1| ≤ frontR₃ L R → |y₀.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing (by linarith : 0 < L) hc_min (continuous_isoMat3 hγ₁.continuous)
            (isAnisoElliptic_isoMat3 hbnd₁) g
            (embH1 L (by linarith) (patchTest L (lossR₀ L R) y₀ r)
              ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing (by linarith : 0 < L) hc_min (continuous_isoMat3 hγ₂.continuous)
            (isAnisoElliptic_isoMat3 hbnd₂) g
            (embH1 L (by linarith) (patchTest L (lossR₀ L R) y₀ r)
              ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) * patchTestConst L (lossR₀ L R) r)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂) :
    ‖weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₁.continuous hbnd₁
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num))) -
        weakIsoDtNPairingC (by linarith : 0 < L) hc_min hγ₂.continuous hbnd₂
          (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))
          (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))‖ ≤
      lossDist (singleFaceLossConst L R c_min C_max μ) μ ε *
        Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₁ (hg₁.of_le (by norm_num)))) *
          Real.sqrt (h1NormSqC L (embH1C L (by linarith) g₂ (hg₂.of_le (by norm_num)))) := by
  have hL : 0 < L := by linarith
  have hS : ∀ x, (isoMat3 γ₁ x ≠ 1 ∨ isoMat3 γ₂ x ≠ 1) → ‖x‖ ≤ R := fun x hx =>
    hx.elim (norm_le_of_isoMat3_ne_one hXsub hsupp₁) (norm_le_of_isoMat3_ne_one hXsub hsupp₂)
  have h := norm_weakIsoDtNPairingC_sub_le_of_real hL hc_min hγ₁.continuous hγ₂.continuous
    hbnd₁ hbnd₂ (lossLam_nonneg hR hRL hL hc_min hc_le)
    (fun g h hh => abs_pairing_sub_le_lossLam hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) hR hRL hc_le hS g hε0 hε1.le hsm (hdata g) hh) hg₁ hg₂
  refine h.trans ?_
  have h4 := four_lossLam_le_lossDist hR hRL hL hc_min hc_le hμ hε0 hε1 (C_max := C_max)
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _))
    (Real.sqrt_nonneg _)

/-- **Log-log stability of single-face partial-data Calderón in 3D (AH89 rung 2).**
Under the a priori bounds of `single_face_loglog_stability_of_partial_to_full_loss_3D_H1` and
with the face patch data `hdata` (patch tests near `{x₀ = L/2}` only), for `ε` small as in
`FaceRateSmall`, `hbig`, `hsmall`:
`‖γ₁ - γ₂‖_{L²(Q_L)} ≤ K (μ/2)^{-κ} (log log (1/ε))^{-κ}`, `κ = 2α/(2α + 3)`, with
`C₁ = singleFaceLossConst L R c_min C_max μ` explicit. No `hloss` hypothesis is left. -/
theorem single_face_loglog_stability_3D {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H μ ε : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H)
    (hμ : 0 < μ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hLL : 0 < Real.log (Real.log (1 / ε)))
    (hbig : 2 * Real.log (singleFaceLossConst L R c_min C_max μ) / μ ≤
      Real.log (Real.log (1 / ε)))
    (hsmall : max (8 * L) (max (16 * L ^ 2 * M / Real.pi)
      ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1)))) ≤
        μ / 2 * Real.log (Real.log (1 / ε)))
    (hsm : FaceRateSmall L R ε)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ X) (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ X)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hgrad₁ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hgrad₂ : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    (hq₁_le : ∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hsob₁_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2) volume)
    (hsob₁_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hsob₂_int : Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) volume)
    (hsob₂_le : ∫ ζ : R3, ‖ζ‖ ^ (2 * α) *
      ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 ≤ S_H ^ 2)
    (hdata : ∀ (g : H1Box3 L) (y₀ : ℝ × ℝ) (r : ℝ), 0 < r → r ≤ lossUnit L R →
      |y₀.1| ≤ frontR₃ L R → |y₀.2| ≤ frontR₃ L R →
      |weakAnisoDtNPairing (by linarith : 0 < L) hc_min (continuous_isoMat3 hγ₁.continuous)
            (isAnisoElliptic_isoMat3 hbnd₁) g
            (embH1 L (by linarith) (patchTest L (lossR₀ L R) y₀ r)
              ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp))) -
          weakAnisoDtNPairing (by linarith : 0 < L) hc_min (continuous_isoMat3 hγ₂.continuous)
            (isAnisoElliptic_isoMat3 hbnd₂) g
            (embH1 L (by linarith) (patchTest L (lossR₀ L R) y₀ r)
              ((contDiff_patchTest L (lossR₀ L R) y₀ r).of_le (by simp)))| ≤
        ε * Real.sqrt (h1ValNormSq L g + h1GradNormSq L g) * patchTestConst L (lossR₀ L R) r) :
    Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
      endToEndCalderonLogConst3D L c_min C_max M₁ M S_H * (μ / 2) ^ (-(2 * α / (2 * α + 3))) *
        Real.log (Real.log (1 / ε)) ^ (-(2 * α / (2 * α + 3))) :=
  single_face_loglog_stability_of_partial_to_full_loss_3D_H1 hX hR hXsub hRL hc_min hc_le hM₁ hM
    hα hSH (le_max_left _ _) hμ hε0 hε1 hLL hbig hsmall hγ₁ hγ₂ hγ₁pos hγ₂pos hsupp₁ hsupp₂
    hbnd₁ hbnd₂ hgrad₁ hgrad₂ hq₁_le hq₂_le hsob₁_int hsob₁_le hsob₂_int hsob₂_le
    (fun hg₁ hg₂ => single_face_partial_to_full_loss_3D hR hXsub hRL hc_min hc_le hμ hε0 hε1 hsm
      hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hdata hg₁ hg₂)

end Iso

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D
