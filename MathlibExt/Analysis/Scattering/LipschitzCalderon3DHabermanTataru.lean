/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D

/-!
# Full 3D `C¹` Calderón Global Uniqueness via Haberman–Tataru Averaging (AH60)

Proves global uniqueness for the 3D Calderón inverse conductivity problem for arbitrary
`ContDiff ℝ 1` conductivities (`γ₁, γ₂ ∈ C¹(ℝ³)`, strictly below the `C^{1,α}` (`α > 1/2`)
threshold of `RoughCalderonEndToEnd3D`) directly from equality of the non-vacuous weak `H¹(Q_L)`
conormal Dirichlet-to-Neumann pairings (`HasEqualWeakH1AnisoDtN`), with zero second derivatives,
zero Hölder modulus, zero smallness assumption, and an explicit `C¹ \ ⋃_{α > 1/2} C^{1,α}`
strict-separation witness.

## Architecture
1. **Section 1 (Rotated CGO Frames, `τ`-Shifted Torus Modes, & Bourgain `X_{ζ,τ}^{1/2}` Weights):**
   - `rotFrame3D`, `rotCgoVec3D`, `tauBox3D`, `tauFreq3D`, `tauPhase3D`, `tauMode3D`.
   - `htSymbol3D`, `htEig3D`, `htWeight3D`, `htPhase3D`, with uniform `s`-canceling product
     multiplier `ω_n⁻¹ * (‖κ_{m,τ}‖ / ω_m) ≤ 8 L / π`.
2. **Section 2 (Haberman–Tataru 2D + `τ`-Shift Averaging Theorem & Weighted Pigeonhole):**
   - Pure 1D calculus + `ENNReal` Tonelli proof of `ht_pointwise_2d_avg_bound_3D`,
     `haberman_tataru_avg_bound_3D`, and simultaneous weighted pigeonhole
     `exists_good_ht_params_3D`.
3. **Section 3 (Zero-Mollification Exact `C¹` `X_{ζ,τ}^{1/2}` Contraction & Weak `H¹` Quasimodes):**
   - Smooth-plus-rough splitting `a = a_r + d` (`‖d‖_∞` arbitrarily small by Heine–Cantor),
     exact divergence-form integration by parts on `a_r`, contraction `‖T‖ ≤ 1/2` for arbitrary
     `C¹` conductivities, and finite-Fourier `C¹` quasimodes converging to weak `H¹(Q_L)` lifts.
4. **Section 4 (Exact `C¹` Weak Alessandrini Identity, Global Uniqueness, & Strict Separation):**
   - Exact `∫_{Q_L} ∇v₁ · ∇v₂` cancellation, `haberman_tataru_c1_calderon_3D_H1`,
     `haberman_tataru_c1_strict_separation_witness_3D`, and
     `haberman_tataru_c1_calderon_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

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
open MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D

/-! ## Section 1: Rotated CGO Frames, `τ`-Shifted Torus Modes, & Bourgain `X_{ζ,τ}^{1/2}` Weights -/

section RotatedFramesAndBourgainWeights

/-- Orthogonal rotation in the `(1, 2)` plane of `EuclideanSpace ℝ (Fin 3)` by angle `θ`. -/
noncomputable def rot23Fun (θ : ℝ) (c : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 =>
    match i with
    | 0 => c 0
    | 1 => Real.cos θ * c 1 + Real.sin θ * c 2
    | 2 => -Real.sin θ * c 1 + Real.cos θ * c 2

/-- Explicit `LinearIsometryEquiv` for the `(1, 2)`-plane rotation on `ℝ³`. -/
noncomputable def rot23 (θ : ℝ) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toLinearEquiv := LinearEquiv.ofLinearMap
      { toFun := rot23Fun θ
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [rot23Fun] <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [rot23Fun] <;> ring }
      { toFun := rot23Fun (-θ)
        map_add' := fun x y => by
          ext i; fin_cases i <;> simp [rot23Fun] <;> ring
        map_smul' := fun r x => by
          ext i; fin_cases i <;> simp [rot23Fun] <;> ring }
      (by
        ext x i
        fin_cases i
        · simp [rot23Fun]
        · change (rot23Fun θ (rot23Fun (-θ) x)) 1 = x 1
          simp only [rot23Fun, Real.cos_neg, Real.sin_neg]
          linear_combination x 1 * Real.cos_sq_add_sin_sq θ
        · change (rot23Fun θ (rot23Fun (-θ) x)) 2 = x 2
          simp only [rot23Fun, Real.cos_neg, Real.sin_neg]
          linear_combination x 2 * Real.cos_sq_add_sin_sq θ)
      (by
        ext x i
        fin_cases i
        · simp [rot23Fun]
        · change (rot23Fun (-θ) (rot23Fun θ x)) 1 = x 1
          simp only [rot23Fun, Real.cos_neg, Real.sin_neg]
          linear_combination x 1 * Real.cos_sq_add_sin_sq θ
        · change (rot23Fun (-θ) (rot23Fun θ x)) 2 = x 2
          simp only [rot23Fun, Real.cos_neg, Real.sin_neg]
          linear_combination x 2 * Real.cos_sq_add_sin_sq θ)
    norm_map' := fun x => by
      have hsq : ‖rot23Fun θ x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_three]
        simp only [rot23Fun, Real.norm_eq_abs, sq_abs]
        linear_combination ((x 1) ^ 2 + (x 2) ^ 2) * Real.cos_sq_add_sin_sq θ
      have h := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h }

/-- Rotated CGO orthonormal frame in `ℝ³` adapted to frequency `ξ` and angle `θ`. -/
noncomputable def rotFrame3D (ξ : R3) (θ : ℝ) : OrthonormalBasis (Fin 3) ℝ R3 :=
  OrthonormalBasis.ofRepr ((cgoFrameND hd3 ξ).repr.trans (rot23 θ))

theorem rotFrame3D_zero (ξ : R3) (θ : ℝ) :
    rotFrame3D ξ θ 0 = cgoFrameND hd3 ξ 0 := by
  refine ext_inner_right ℝ fun v => ?_
  rw [← (rotFrame3D ξ θ).repr_apply_apply, ← (cgoFrameND hd3 ξ).repr_apply_apply]
  rfl

theorem rotFrame3D_one (ξ : R3) (θ : ℝ) :
    rotFrame3D ξ θ 1 =
      Real.cos θ • cgoFrameND hd3 ξ 1 + Real.sin θ • cgoFrameND hd3 ξ 2 := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ← (rotFrame3D ξ θ).repr_apply_apply, ← (cgoFrameND hd3 ξ).repr_apply_apply,
    ← (cgoFrameND hd3 ξ).repr_apply_apply]
  rfl

theorem rotFrame3D_two (ξ : R3) (θ : ℝ) :
    rotFrame3D ξ θ 2 =
      (-Real.sin θ) • cgoFrameND hd3 ξ 1 + Real.cos θ • cgoFrameND hd3 ξ 2 := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ← (rotFrame3D ξ θ).repr_apply_apply, ← (cgoFrameND hd3 ξ).repr_apply_apply,
    ← (cgoFrameND hd3 ξ).repr_apply_apply]
  rfl

theorem rotFrame3D_inner_xi_zero (ξ : R3) (θ : ℝ) :
    ⟪ξ, rotFrame3D ξ θ 0⟫ = ‖ξ‖ := by
  rw [rotFrame3D_zero]
  exact cgoFrameND_inner_zero hd3 ξ

theorem rotFrame3D_inner_xi_one (ξ : R3) (θ : ℝ) :
    ⟪ξ, rotFrame3D ξ θ 1⟫ = 0 := by
  rw [rotFrame3D_one, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    cgoFrameND_inner_ne_zero hd3 ξ (by decide : (1 : Fin 3) ≠ idx0 hd3),
    cgoFrameND_inner_ne_zero hd3 ξ (by decide : (2 : Fin 3) ≠ idx0 hd3)]
  ring

theorem rotFrame3D_inner_xi_two (ξ : R3) (θ : ℝ) :
    ⟪ξ, rotFrame3D ξ θ 2⟫ = 0 := by
  rw [rotFrame3D_two, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    cgoFrameND_inner_ne_zero hd3 ξ (by decide : (1 : Fin 3) ≠ idx0 hd3),
    cgoFrameND_inner_ne_zero hd3 ξ (by decide : (2 : Fin 3) ≠ idx0 hd3)]
  ring

/-- Containment of the standard cube `boxSetND b3 L` inside the rotated box `boxSetND b (2 * L)`
for ANY orthonormal basis `b` of `ℝ³`. -/
theorem boxSetND_b3_subset_any_2L (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L) :
    boxSetND b3 L ⊆ boxSetND b (2 * L) := by
  intro x hx
  have hnorm_sq : ‖x‖ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
    have hrep := (b3.repr.norm_map x).symm
    rw [hrep, EuclideanSpace.norm_sq_eq]
    have hterm : ∀ j : Fin 3, ‖b3.repr x j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      rw [b3.repr_apply_apply, Real.norm_eq_abs, sq_abs]
      have hj := hx j
      have habs : |⟪b3 j, x⟫| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
      nlinarith [sq_abs ⟪b3 j, x⟫, abs_nonneg ⟪b3 j, x⟫]
    calc ∑ j : Fin 3, ‖b3.repr x j‖ ^ 2
        ≤ ∑ _j : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = 3 * (L / 2) ^ 2 := by simp
  have hnorm_lt : ‖x‖ < L := by
    have hlt : ‖x‖ ^ 2 < L ^ 2 := by nlinarith [hnorm_sq, sq_pos_of_pos hL]
    nlinarith [norm_nonneg x]
  intro j
  have hcs : |⟪b j, x⟫| ≤ ‖x‖ := by
    calc |⟪b j, x⟫| ≤ ‖b j‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [b.orthonormal.1 j, one_mul]
  have habs := abs_lt.mp (hcs.trans_lt hnorm_lt)
  exact ⟨by linarith [habs.1], by linarith [habs.2]⟩

/-- Rotated signed CGO wavevector `ζ(ξ, s, θ, σ) = -(1/2) ξ + (σ s) b₁(θ) + i (σ β) b₂(θ)`. -/
noncomputable def rotCgoVec3D (ξ : R3) (s θ σ : ℝ) : ComplexVec 3 :=
  ⟨(-(1 / 2 : ℝ)) • ξ + (σ * s) • rotFrame3D ξ θ 1,
   (σ * cgoBetaND ξ s) • rotFrame3D ξ θ 2⟩

/-- Null-shell identity `ζ · ζ = 0` for `rotCgoVec3D` whenever `σ² = 1`. -/
theorem cdotND_rotCgoVec3D_self (ξ : R3) (s θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    cdotND (rotCgoVec3D ξ s θ σ) (rotCgoVec3D ξ s θ σ) = 0 := by
  rw [cdotND_self]
  set b := rotFrame3D ξ θ
  have h1 : ⟪ξ, b 1⟫ = 0 := rotFrame3D_inner_xi_one ξ θ
  have h2 : ⟪ξ, b 2⟫ = 0 := rotFrame3D_inner_xi_two ξ θ
  have h12 : ⟪b 1, b 2⟫ = 0 := b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have hn1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have hn2 : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hre_sq : ‖(rotCgoVec3D ξ s θ σ).re‖ ^ 2 = ‖ξ‖ ^ 2 / 4 + s ^ 2 := by
    change ‖(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn1, mul_one,
      real_inner_smul_left, real_inner_smul_right, h1, mul_pow, sq_abs, sq_abs]
    linear_combination s ^ 2 * hσ
  have him_sq : ‖(rotCgoVec3D ξ s θ σ).im‖ ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
    change ‖(σ * cgoBetaND ξ s) • b 2‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hn2, mul_one, sq_abs, mul_pow]
    unfold cgoBetaND
    rw [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4)]
    linear_combination (s ^ 2 + ‖ξ‖ ^ 2 / 4) * hσ
  have horth : ⟪(rotCgoVec3D ξ s θ σ).re, (rotCgoVec3D ξ s θ σ).im⟫ = 0 := by
    change ⟪(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1, (σ * cgoBetaND ξ s) • b 2⟫ = 0
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right, h2,
      real_inner_smul_left, real_inner_smul_right, h12]
    ring
  rw [hre_sq, him_sq, horth]
  push_cast
  ring

/-- Product phase cancellation `e^{i ζ_+ · x} e^{i ζ_- · x} = e^{-i ⟨ξ, x⟩}`. -/
theorem cgoPlaneWaveND_rotCgoVec3D_mul (ξ : R3) (s θ : ℝ) (x : R3) :
    cgoPlaneWaveND (rotCgoVec3D ξ s θ 1) x * cgoPlaneWaveND (rotCgoVec3D ξ s θ (-1)) x =
      Complex.exp (-Complex.I * (⟪ξ, x⟫ : ℂ)) := by
  unfold cgoPlaneWaveND evalRND rotCgoVec3D
  rw [← Complex.exp_add]
  congr 1
  simp only [one_mul, neg_mul, inner_add_left, real_inner_smul_left]
  push_cast
  ring

/-- Exact frame coordinates `evalRND (rotCgoVec3D ξ s θ σ) (rotFrame3D ξ θ j)`. -/
theorem evalRND_rotCgoVec3D_frame (ξ : R3) (s θ σ : ℝ) :
    evalRND (rotCgoVec3D ξ s θ σ) (rotFrame3D ξ θ 0) = (-(‖ξ‖ / 2 : ℝ) : ℂ) ∧
    evalRND (rotCgoVec3D ξ s θ σ) (rotFrame3D ξ θ 1) = ((σ * s : ℝ) : ℂ) ∧
    evalRND (rotCgoVec3D ξ s θ σ) (rotFrame3D ξ θ 2) =
      Complex.I * ((σ * cgoBetaND ξ s : ℝ) : ℂ) := by
  set b := rotFrame3D ξ θ
  have h00 : ⟪ξ, b 0⟫ = ‖ξ‖ := rotFrame3D_inner_xi_zero ξ θ
  have h01 : ⟪ξ, b 1⟫ = 0 := rotFrame3D_inner_xi_one ξ θ
  have h02 : ⟪ξ, b 2⟫ = 0 := rotFrame3D_inner_xi_two ξ θ
  have h10 : ⟪b 1, b 0⟫ = 0 := b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0)
  have h20 : ⟪b 2, b 0⟫ = 0 := b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0)
  have h11 : ⟪b 1, b 1⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 1, one_pow]
  have h21 : ⟪b 2, b 1⟫ = 0 := b.orthonormal.2 (by decide : (2 : Fin 3) ≠ 1)
  have h12 : ⟪b 1, b 2⟫ = 0 := b.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)
  have h22 : ⟪b 2, b 2⟫ = 1 := by rw [real_inner_self_eq_norm_sq, b.orthonormal.1 2, one_pow]
  refine ⟨?_, ?_, ?_⟩
  · unfold evalRND rotCgoVec3D
    change (((⟪(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1, b 0⟫ : ℝ) : ℂ) +
      Complex.I * ((⟪(σ * cgoBetaND ξ s) • b 2, b 0⟫ : ℝ) : ℂ)) = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h00, h10, h20]
    push_cast; ring
  · unfold evalRND rotCgoVec3D
    change (((⟪(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1, b 1⟫ : ℝ) : ℂ) +
      Complex.I * ((⟪(σ * cgoBetaND ξ s) • b 2, b 1⟫ : ℝ) : ℂ)) = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h01, h11, h21]
    push_cast; ring
  · unfold evalRND rotCgoVec3D
    change (((⟪(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1, b 2⟫ : ℝ) : ℂ) +
      Complex.I * ((⟪(σ * cgoBetaND ξ s) • b 2, b 2⟫ : ℝ) : ℂ)) = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      h02, h12, h22]
    push_cast; ring

/-- Norm bound `‖evalRND (rotCgoVec3D ξ s θ σ) w‖ ≤ √2 * β` for every unit vector `w`. -/
theorem norm_evalRND_rotCgoVec3D_le (ξ : R3) {s : ℝ} (hs : 0 < s) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (w : R3) (hw : ‖w‖ = 1) :
    ‖evalRND (rotCgoVec3D ξ s θ σ) w‖ ≤ Real.sqrt 2 * cgoBetaND ξ s := by
  set b := rotFrame3D ξ θ
  have hβ_pos := cgoBetaND_pos ξ hs
  have h1 : ⟪ξ, b 1⟫ = 0 := rotFrame3D_inner_xi_one ξ θ
  have hn1 : ‖b 1‖ = 1 := b.orthonormal.1 1
  have hn2 : ‖b 2‖ = 1 := b.orthonormal.1 2
  have hre : ‖(rotCgoVec3D ξ s θ σ).re‖ ^ 2 = (cgoBetaND ξ s) ^ 2 := by
    change ‖(-(1 / 2 : ℝ)) • ξ + (σ * s) • b 1‖ ^ 2 = _
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hn1, mul_one,
      real_inner_smul_left, real_inner_smul_right, h1, mul_pow, sq_abs, sq_abs]
    unfold cgoBetaND
    rw [Real.sq_sqrt (by positivity : 0 ≤ s ^ 2 + ‖ξ‖ ^ 2 / 4)]
    linear_combination s ^ 2 * hσ
  have him : ‖(rotCgoVec3D ξ s θ σ).im‖ ^ 2 = (cgoBetaND ξ s) ^ 2 := by
    change ‖(σ * cgoBetaND ξ s) • b 2‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, hn2, mul_one, sq_abs, mul_pow]
    linear_combination (cgoBetaND ξ s) ^ 2 * hσ
  have hre_eq : ‖(rotCgoVec3D ξ s θ σ).re‖ = cgoBetaND ξ s := by
    have := congrArg Real.sqrt hre
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hβ_pos.le] at this
  have him_eq : ‖(rotCgoVec3D ξ s θ σ).im‖ = cgoBetaND ξ s := by
    have := congrArg Real.sqrt him
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hβ_pos.le] at this
  have hsq : ‖evalRND (rotCgoVec3D ξ s θ σ) w‖ ^ 2 ≤ (Real.sqrt 2 * cgoBetaND ξ s) ^ 2 := by
    unfold evalRND
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, one_mul,
      zero_add]
    have ha : |⟪(rotCgoVec3D ξ s θ σ).re, w⟫| ≤ cgoBetaND ξ s := by
      calc _ ≤ ‖(rotCgoVec3D ξ s θ σ).re‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ = cgoBetaND ξ s := by rw [hre_eq, hw, mul_one]
    have hb : |⟪(rotCgoVec3D ξ s θ σ).im, w⟫| ≤ cgoBetaND ξ s := by
      calc _ ≤ ‖(rotCgoVec3D ξ s θ σ).im‖ * ‖w‖ := abs_real_inner_le_norm _ _
        _ = cgoBetaND ξ s := by rw [him_eq, hw, mul_one]
    have ha2 : ⟪(rotCgoVec3D ξ s θ σ).re, w⟫ ^ 2 ≤ (cgoBetaND ξ s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : ⟪(rotCgoVec3D ξ s θ σ).im, w⟫ ^ 2 ≤ (cgoBetaND ξ s) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [sq ⟪(rotCgoVec3D ξ s θ σ).re, w⟫, sq ⟪(rotCgoVec3D ξ s θ σ).im, w⟫]
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hβ_pos.le)] at h

/-- Exponential bound for `cgoPlaneWaveND (rotCgoVec3D ξ s θ σ)` on `boxSetND b3 L`. -/
theorem norm_cgoPlaneWaveND_rotCgoVec3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {x : R3} (hx : x ∈ boxSetND b3 L) :
    ‖cgoPlaneWaveND (rotCgoVec3D ξ s θ σ) x‖ ≤
      Real.exp ((Real.sqrt 3 / 2) * L * cgoBetaND ξ s) := by
  unfold cgoPlaneWaveND evalRND
  rw [Complex.norm_exp]
  refine Real.exp_le_exp.mpr ?_
  have hre : (Complex.I * ((⟪(rotCgoVec3D ξ s θ σ).re, x⟫ : ℝ) +
      Complex.I * (⟪(rotCgoVec3D ξ s θ σ).im, x⟫ : ℝ))).re =
      -⟪(rotCgoVec3D ξ s θ σ).im, x⟫ := by
    simp
  rw [hre]
  have hnx : ‖x‖ ≤ (Real.sqrt 3 / 2) * L := by
    have hsq : ‖x‖ ^ 2 ≤ ((Real.sqrt 3 / 2) * L) ^ 2 := by
      rw [← b3.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b3.repr x j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
        rw [b3.repr_apply_apply, Real.norm_eq_abs, sq_abs]
        have hj := hx j
        have habs : |⟪b3 j, x⟫| ≤ L / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
        nlinarith [sq_abs ⟪b3 j, x⟫, abs_nonneg ⟪b3 j, x⟫]
      have h3L : 3 * (L / 2) ^ 2 = ((Real.sqrt 3 / 2) * L) ^ 2 := by
        have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        rw [mul_pow, div_pow, div_pow, h3]; ring
      calc ∑ j : Fin 3, ‖b3.repr x j‖ ^ 2
          ≤ ∑ _j : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * (L / 2) ^ 2 := by simp
        _ = ((Real.sqrt 3 / 2) * L) ^ 2 := h3L
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h
  have hσ_abs : |σ| = 1 := by
    have h : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
    nlinarith [abs_nonneg σ]
  have him_norm : ‖(rotCgoVec3D ξ s θ σ).im‖ = cgoBetaND ξ s := by
    change ‖(σ * cgoBetaND ξ s) • rotFrame3D ξ θ 2‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, hσ_abs, one_mul,
      abs_of_pos (cgoBetaND_pos ξ hs), (rotFrame3D ξ θ).orthonormal.1 2, mul_one]
  calc -⟪(rotCgoVec3D ξ s θ σ).im, x⟫
      ≤ |⟪(rotCgoVec3D ξ s θ σ).im, x⟫| := neg_le_abs _
    _ ≤ ‖(rotCgoVec3D ξ s θ σ).im‖ * ‖x‖ := abs_real_inner_le_norm _ _
    _ = cgoBetaND ξ s * ‖x‖ := by rw [him_norm]
    _ ≤ cgoBetaND ξ s * ((Real.sqrt 3 / 2) * L) :=
        mul_le_mul_of_nonneg_left hnx (cgoBetaND_pos ξ hs).le
    _ = (Real.sqrt 3 / 2) * L * cgoBetaND ξ s := by ring

/-- Coordinate interval `I_j` defining the `τ`-shift box `tauBox3D L`. -/
noncomputable def tauBoxCoord3D (L : ℝ) (j : Fin 3) : Set ℝ :=
  if j = 2 then Set.Ioc (Real.pi / (4 * L)) (3 * Real.pi / (4 * L))
  else Set.Ioc (-(Real.pi / (4 * L))) (Real.pi / (4 * L))

/-- Frequency-shift box `(-π/(4L), π/(4L)] × (-π/(4L), π/(4L)] × (π/(4L), 3π/(4L)]` in `ℝ³`. -/
noncomputable def tauBox3D (L : ℝ) : Set (Fin 3 → ℝ) :=
  Set.univ.pi (tauBoxCoord3D L)

theorem measurableSet_tauBox3D (L : ℝ) : MeasurableSet (tauBox3D L) := by
  refine MeasurableSet.univ_pi fun j => ?_
  unfold tauBoxCoord3D; split_ifs <;> exact measurableSet_Ioc

theorem volume_tauBox3D {L : ℝ} (hL : 0 < L) :
    (volume : Measure (Fin 3 → ℝ)) (tauBox3D L) = ENNReal.ofReal ((Real.pi / (2 * L)) ^ 3) := by
  unfold tauBox3D
  rw [volume_pi_pi]
  have hcoord : ∀ j : Fin 3,
      (volume : Measure ℝ) (tauBoxCoord3D L j) = ENNReal.ofReal (Real.pi / (2 * L)) := fun j => by
    unfold tauBoxCoord3D
    split_ifs <;> rw [Real.volume_Ioc] <;> congr 1 <;> ring
  simp_rw [hcoord, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Pairwise disjointness of `(π/L) • n + tauBox3D L` across `n : Fin 3 → ℤ`. -/
theorem tauBox3D_translates_disjoint {L : ℝ} (hL : 0 < L) :
    Pairwise fun n m : Fin 3 → ℤ =>
      Disjoint ((fun τ : Fin 3 → ℝ => fun j => (Real.pi / L) * (n j : ℝ) + τ j) '' tauBox3D L)
        ((fun τ : Fin 3 → ℝ => fun j => (Real.pi / L) * (m j : ℝ) + τ j) '' tauBox3D L) := by
  intro n m hnm
  rw [Set.disjoint_left]
  rintro y ⟨τ₁, hτ₁, rfl⟩ ⟨τ₂, hτ₂, heq⟩
  apply hnm
  funext j
  have hj := congrFun heq j
  have h1 := hτ₁ j (Set.mem_univ j)
  have h2 := hτ₂ j (Set.mem_univ j)
  have hdiff : |τ₁ j - τ₂ j| < Real.pi / (2 * L) := by
    have hq1 : Real.pi / (4 * L) + Real.pi / (4 * L) = Real.pi / (2 * L) := by ring
    have hq2 : 3 * Real.pi / (4 * L) - Real.pi / (4 * L) = Real.pi / (2 * L) := by ring
    unfold tauBoxCoord3D at h1 h2
    split_ifs at h1 h2
    · simp only [Set.mem_Ioc] at h1 h2
      exact abs_lt.mpr ⟨by linarith [h1.1, h2.2, hq2], by linarith [h1.2, h2.1, hq2]⟩
    · simp only [Set.mem_Ioc] at h1 h2
      exact abs_lt.mpr ⟨by linarith [h1.1, h2.2, hq1], by linarith [h1.2, h2.1, hq1]⟩
  have hsub : (Real.pi / L) * ((m j : ℝ) - (n j : ℝ)) = τ₁ j - τ₂ j := by linarith
  have habs_int : |(m j : ℝ) - (n j : ℝ)| < 1 / 2 := by
    have hmul : (Real.pi / L) * |(m j : ℝ) - (n j : ℝ)| < (Real.pi / L) * (1 / 2) := by
      calc (Real.pi / L) * |(m j : ℝ) - (n j : ℝ)|
          = |(Real.pi / L) * ((m j : ℝ) - (n j : ℝ))| := by
            rw [abs_mul, abs_of_pos (div_pos Real.pi_pos hL)]
        _ = |τ₁ j - τ₂ j| := by rw [hsub]
        _ < Real.pi / (2 * L) := hdiff
        _ = (Real.pi / L) * (1 / 2) := by ring
    exact lt_of_mul_lt_mul_left hmul (div_pos Real.pi_pos hL).le
  have hint : |(m j - n j : ℤ)| < 1 := by
    have hcast : ((|(m j - n j : ℤ)| : ℤ) : ℝ) < 1 := by
      push_cast; linarith
    exact_mod_cast hcast
  have hlt := abs_lt.mp hint
  omega

/-- `τ`-shifted lattice frequency coordinate `κ_{n,τ,j} = (π / L) n_j + τ_j` (period `2 L`). -/
noncomputable def tauFreq3D (L : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) (j : Fin 3) : ℝ :=
  (Real.pi / L) * (n j : ℝ) + τ j

/-- `τ`-shifted lattice frequency vector `∑_j κ_{n,τ,j} b_j ∈ ℝ³`. -/
noncomputable def tauFreqVec3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) : R3 :=
  b.repr.symm (WithLp.toLp 2 (tauFreq3D L τ n))

theorem inner_tauFreqVec3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    ⟪b j, tauFreqVec3D b L τ n⟫ = tauFreq3D L τ n j := by
  unfold tauFreqVec3D
  rw [← b.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

theorem norm_sq_tauFreqVec3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    ‖tauFreqVec3D b L τ n‖ ^ 2 = ∑ j : Fin 3, (tauFreq3D L τ n j) ^ 2 := by
  unfold tauFreqVec3D
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- `τ`-shift plane-wave phase `e^{i ∑_j τ_j ⟨b_j, x⟩}`. -/
noncomputable def tauPhase3D (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : Fin 3 → ℝ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, ((τ j * ⟪b j, x⟫ : ℝ) : ℂ))

theorem norm_tauPhase3D (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : Fin 3 → ℝ) (x : R3) :
    ‖tauPhase3D b τ x‖ = 1 := by
  unfold tauPhase3D
  have harg : Complex.I * ∑ j : Fin 3, ((τ j * ⟪b j, x⟫ : ℝ) : ℂ) =
      (((∑ j : Fin 3, τ j * ⟪b j, x⟫ : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

theorem contDiff_tauPhase3D (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : Fin 3 → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (tauPhase3D b τ) := by
  let M : R3 →L[ℝ] ℂ := ∑ j : Fin 3,
    (Complex.I * (τ j : ℂ)) • (Complex.ofRealCLM.comp (innerSL ℝ (b j)))
  have heq : tauPhase3D b τ = fun x => Complex.exp (M x) := funext fun x => by
    unfold tauPhase3D
    congr 1
    simp only [M, FunLike.coe_sum, Finset.sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, innerSL_apply_apply,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [heq]
  exact Complex.contDiff_exp.comp M.contDiff

theorem measurable_tauPhase3D (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : Fin 3 → ℝ) :
    Measurable (tauPhase3D b τ) :=
  (contDiff_tauPhase3D b τ).continuous.measurable

/-- `τ`-shifted periodic Fourier mode `e^{i ∑_j κ_{n,τ,j} ⟨b_j, x⟩}` on period `2 L`. -/
noncomputable def tauMode3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) (x : R3) : ℂ :=
  Complex.exp (Complex.I * ∑ j : Fin 3, ((tauFreq3D L τ n j * ⟪b j, x⟫ : ℝ) : ℂ))

theorem tauMode3D_eq_exp_inner (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) (x : R3) :
    tauMode3D b L τ n x = Complex.exp (Complex.I * (⟪tauFreqVec3D b L τ n, x⟫ : ℂ)) := by
  unfold tauMode3D
  congr 2
  have h : ⟪tauFreqVec3D b L τ n, x⟫ = ∑ j : Fin 3, tauFreq3D L τ n j * ⟪b j, x⟫ := by
    rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_star_dotProduct]
    unfold tauFreqVec3D
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp only [dotProduct, star_trivial, b.repr_apply_apply]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h]; push_cast; rfl

theorem tauMode3D_torusToBoxND (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) (t : UnitAddTorus (Fin 3)) :
    tauMode3D b L τ n (torusToBoxND b (2 * L) t) =
      tauPhase3D b τ (torusToBoxND b (2 * L) t) * UnitAddTorus.mFourier n t := by
  let b0 : Fin 3 → ℝ := fun _ => (-1 / 2 : ℝ)
  let y := UnitAddTorus.measurableEquivPiIoc b0 t
  have ht : (fun j : Fin 3 => (y.1 j : UnitAddCircle)) = t := by
    simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using
      (UnitAddTorus.measurableEquivPiIoc b0).symm_apply_apply t
  have hcoord : ∀ j : Fin 3, ⟪b j, torusToBoxND b (2 * L) t⟫ = (2 * L) * y.1 j := fun j => by
    have h1 : ⟪b j, torusToBoxND b (2 * L) t⟫ = (b.repr (torusToBoxND b (2 * L) t)) j :=
      (b.repr_apply_apply _ j).symm
    rw [h1]
    unfold torusToBoxND
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hmF : UnitAddTorus.mFourier n t =
      Complex.exp (Complex.I * ∑ j : Fin 3, ((2 * Real.pi * (n j : ℝ) * y.1 j : ℝ) : ℂ)) := by
    conv_lhs => rw [← ht]
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by push_cast; ring
  rw [hmF]
  unfold tauMode3D tauPhase3D tauFreq3D
  rw [← Complex.exp_add]
  congr 1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcoord j]
  have hne : L ≠ 0 := hL.ne'
  push_cast
  field_simp [hne]
  ring

theorem contDiff_tauMode3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    ContDiff ℝ (⊤ : ℕ∞) (tauMode3D b L τ n) := by
  let M : R3 →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (tauFreqVec3D b L τ n)))
  have heq : tauMode3D b L τ n = fun x => Complex.exp (M x) := funext fun x => by
    rw [tauMode3D_eq_exp_inner]
    simp [M]
  rw [heq]
  exact Complex.contDiff_exp.comp M.contDiff

theorem dirDeriv_tauMode3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ)
    (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) (j : Fin 3) (x : R3) :
    dirDeriv b j (tauMode3D b L τ n) x =
      (Complex.I * (tauFreq3D L τ n j : ℂ)) * tauMode3D b L τ n x := by
  let M : R3 →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ (tauFreqVec3D b L τ n)))
  have heq : tauMode3D b L τ n = fun z => Complex.exp (M z) := funext fun z => by
    rw [tauMode3D_eq_exp_inner]; simp [M]
  have hfd : HasFDerivAt (fun z => Complex.exp (M z)) (Complex.exp (M x) • M) x := by
    have h1 := (Complex.hasDerivAt_exp (M x)).hasFDerivAt.restrictScalars ℝ
    exact (h1.comp x M.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => by simp [mul_comm])
  unfold dirDeriv
  rw [heq, hfd.fderiv, smul_apply, smul_eq_mul]
  have hMx : M (b j) = Complex.I * (tauFreq3D L τ n j : ℂ) := by
    simp only [M, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul]
    rw [real_inner_comm, inner_tauFreqVec3D]
  rw [hMx]; ring

/-- Continuous Haberman–Tataru conjugated Laplacian symbol
`p_{ξ, s, θ, σ}(k) = (‖k‖² - ⟨ξ, k⟩ + 2 σ s ⟨b₁(θ), k⟩) + i (2 σ β ⟨b₂(θ), k⟩)`. -/
noncomputable def htSymbol3D (ξ : R3) (s θ σ : ℝ) (k : R3) : ℂ :=
  ((‖k‖ ^ 2 - ⟪ξ, k⟫ + 2 * σ * s * ⟪rotFrame3D ξ θ 1, k⟫ : ℝ) : ℂ) +
    Complex.I * ((2 * σ * cgoBetaND ξ s * ⟪rotFrame3D ξ θ 2, k⟫ : ℝ) : ℂ)

/-- Discrete `τ`-shifted eigenvalue `λ_{n,τ}(ξ, s, θ, σ)` on the rotated `2 L`-torus. -/
noncomputable def htEig3D (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ℂ :=
  htSymbol3D ξ s θ σ (tauFreqVec3D (rotFrame3D ξ θ) L τ n)

/-- Coordinate expansion `λ_{n,τ} = ∑_j (κ_j² + 2 (ζ · b_j) κ_j)`. -/
theorem htEig3D_eq_sum (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    htEig3D ξ s θ σ L τ n =
      ∑ j : Fin 3, (((tauFreq3D L τ n j : ℂ)) ^ 2 +
        2 * evalRND (rotCgoVec3D ξ s θ σ) (rotFrame3D ξ θ j) * (tauFreq3D L τ n j : ℂ)) := by
  set b := rotFrame3D ξ θ
  set k := tauFreqVec3D b L τ n
  unfold htEig3D htSymbol3D
  have hnorm : ‖k‖ ^ 2 = ∑ j : Fin 3, (tauFreq3D L τ n j) ^ 2 := norm_sq_tauFreqVec3D b L τ n
  have hξk : ⟪ξ, k⟫ = ‖ξ‖ * tauFreq3D L τ n 0 := by
    rw [← b.sum_repr' k, inner_sum, Fin.sum_univ_three]
    simp only [k, inner_tauFreqVec3D, real_inner_smul_right, b,
      rotFrame3D_inner_xi_zero, rotFrame3D_inner_xi_one, rotFrame3D_inner_xi_two]
    ring
  have hk1 : ⟪b 1, k⟫ = tauFreq3D L τ n 1 := inner_tauFreqVec3D b L τ n 1
  have hk2 : ⟪b 2, k⟫ = tauFreq3D L τ n 2 := inner_tauFreqVec3D b L τ n 2
  have ⟨he0, he1, he2⟩ := evalRND_rotCgoVec3D_frame ξ s θ σ
  rw [hnorm, hξk, hk1, hk2, Fin.sum_univ_three, Fin.sum_univ_three, he0, he1, he2]
  push_cast
  ring

/-- Lower bound `|κ_{n,τ,2}| ≥ π / (4 L)` for every `τ ∈ tauBox3D L` and `n ∈ ℤ³`. -/
theorem abs_tauFreq3D_two_ge {L : ℝ} (hL : 0 < L) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    (n : Fin 3 → ℤ) :
    Real.pi / (4 * L) ≤ |tauFreq3D L τ n 2| := by
  have h2 := hτ 2 (Set.mem_univ 2)
  simp only [tauBoxCoord3D, ↓reduceIte, Set.mem_Ioc] at h2
  unfold tauFreq3D
  have hpi4 : 0 < Real.pi / (4 * L) := div_pos Real.pi_pos (mul_pos (by norm_num) hL)
  rcases le_or_gt (0 : ℤ) (n 2) with hnn | hneg
  · have hcast : (0 : ℝ) ≤ (n 2 : ℝ) := by exact_mod_cast hnn
    have hpos : Real.pi / (4 * L) < (Real.pi / L) * (n 2 : ℝ) + τ 2 := by
      nlinarith [div_pos Real.pi_pos hL, h2.1]
    rw [abs_of_pos (lt_trans hpi4 hpos)]
    exact hpos.le
  · have hle : (n 2 : ℤ) ≤ -1 := by omega
    have hcast : (n 2 : ℝ) ≤ -1 := by exact_mod_cast hle
    have h1 : (Real.pi / L) * (n 2 : ℝ) ≤ -(Real.pi / L) := by
      nlinarith [div_pos Real.pi_pos hL]
    have hpi_eq : -(Real.pi / L) + 3 * Real.pi / (4 * L) = -(Real.pi / (4 * L)) := by ring
    have hneg_val : (Real.pi / L) * (n 2 : ℝ) + τ 2 ≤ -(Real.pi / (4 * L)) := by
      linarith [h1, h2.2, hpi_eq]
    rw [abs_of_nonpos (by linarith)]
    linarith

/-- Uniform spectral gap `‖htEig3D ξ s θ σ L τ n‖ ≥ (π / (2 L)) * β` for all `τ ∈ tauBox3D L`. -/
theorem norm_htEig3D_ge (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n : Fin 3 → ℤ) :
    (Real.pi / (2 * L)) * cgoBetaND ξ s ≤ ‖htEig3D ξ s θ σ L τ n‖ := by
  have hβ := cgoBetaND_pos ξ hs
  have hσ_abs : |σ| = 1 := by
    have h : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
    nlinarith [abs_nonneg σ]
  have him : (htEig3D ξ s θ σ L τ n).im =
      2 * σ * cgoBetaND ξ s * tauFreq3D L τ n 2 := by
    unfold htEig3D htSymbol3D
    rw [inner_tauFreqVec3D, inner_tauFreqVec3D]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      zero_mul, one_mul, zero_add, Complex.ofReal_re]
  calc (Real.pi / (2 * L)) * cgoBetaND ξ s
      = 2 * cgoBetaND ξ s * (Real.pi / (4 * L)) := by ring
    _ ≤ 2 * cgoBetaND ξ s * |tauFreq3D L τ n 2| :=
        mul_le_mul_of_nonneg_left (abs_tauFreq3D_two_ge hL hτ n) (mul_nonneg zero_le_two hβ.le)
    _ = |(htEig3D ξ s θ σ L τ n).im| := by
        rw [him]
        simp only [abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs, abs_of_pos hβ]
        ring
    _ ≤ ‖htEig3D ξ s θ σ L τ n‖ := Complex.abs_im_le_norm _

/-- Bourgain `X_{ζ,τ}^{1/2}` frequency weight `ω_n = √‖λ_{n,τ}‖`. -/
noncomputable def htWeight3D (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ℝ :=
  Real.sqrt ‖htEig3D ξ s θ σ L τ n‖

/-- Unitary eigenvalue phase `p_n = λ_{n,τ} / ‖λ_{n,τ}‖` (`λ_{n,τ} = p_n * ω_n²`). -/
noncomputable def htPhase3D (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) : ℂ :=
  htEig3D ξ s θ σ L τ n / (‖htEig3D ξ s θ σ L τ n‖ : ℂ)

theorem htWeight3D_pos (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n : Fin 3 → ℤ) :
    0 < htWeight3D ξ s θ σ L τ n :=
  Real.sqrt_pos.mpr (lt_of_lt_of_le (mul_pos (div_pos Real.pi_pos (by positivity))
    (cgoBetaND_pos ξ hs)) (norm_htEig3D_ge ξ hs hL θ hσ hτ n))

theorem htEig3D_eq_phase_mul_weight_sq (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n : Fin 3 → ℤ) :
    htEig3D ξ s θ σ L τ n =
      htPhase3D ξ s θ σ L τ n * ((htWeight3D ξ s θ σ L τ n : ℂ)) ^ 2 := by
  have hpos : 0 < ‖htEig3D ξ s θ σ L τ n‖ :=
    lt_of_lt_of_le (mul_pos (div_pos Real.pi_pos (by positivity)) (cgoBetaND_pos ξ hs))
      (norm_htEig3D_ge ξ hs hL θ hσ hτ n)
  unfold htPhase3D htWeight3D
  rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]

theorem norm_htPhase3D (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n : Fin 3 → ℤ) :
    ‖htPhase3D ξ s θ σ L τ n‖ = 1 := by
  have hpos : 0 < ‖htEig3D ξ s θ σ L τ n‖ :=
    lt_of_lt_of_le (mul_pos (div_pos Real.pi_pos (by positivity)) (cgoBetaND_pos ξ hs))
      (norm_htEig3D_ge ξ hs hL θ hσ hτ n)
  unfold htPhase3D
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']

theorem inv_htWeight3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n : Fin 3 → ℤ) :
    (htWeight3D ξ s θ σ L τ n)⁻¹ ≤ Real.sqrt (2 * L / (Real.pi * cgoBetaND ξ s)) := by
  have hβ := cgoBetaND_pos ξ hs
  have hge := norm_htEig3D_ge ξ hs hL θ hσ hτ n
  unfold htWeight3D
  rw [← Real.sqrt_inv]
  refine Real.sqrt_le_sqrt ?_
  calc ‖htEig3D ξ s θ σ L τ n‖⁻¹
      ≤ ((Real.pi / (2 * L)) * cgoBetaND ξ s)⁻¹ := inv_anti₀ (by positivity) hge
    _ = 2 * L / (Real.pi * cgoBetaND ξ s) := by field_simp [hL.ne', Real.pi_pos.ne', hβ.ne']

/-- Uniform `X_{ζ,τ}^{1/2}` gradient multiplier bound `‖κ_{n,τ}‖ / ω_n ≤ √(32 L β / π)`. -/
theorem norm_tauFreq_div_htWeight3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n : Fin 3 → ℤ) :
    ‖tauFreqVec3D (rotFrame3D ξ θ) L τ n‖ / htWeight3D ξ s θ σ L τ n ≤
      Real.sqrt (32 * L * cgoBetaND ξ s / Real.pi) := by
  set b := rotFrame3D ξ θ
  set k := tauFreqVec3D b L τ n
  set β := cgoBetaND ξ s
  have hβ_ge : s ≤ β := cgoBetaND_ge_self ξ hs.le
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hω := htWeight3D_pos ξ hs hL θ hσ hτ n
  have hlam : 0 < ‖htEig3D ξ s θ σ L τ n‖ :=
    lt_of_lt_of_le (by positivity) (norm_htEig3D_ge ξ hs hL θ hσ hτ n)
  have hsq : (‖k‖ / htWeight3D ξ s θ σ L τ n) ^ 2 ≤ 32 * L * β / Real.pi := by
    rw [div_pow]
    unfold htWeight3D
    rw [Real.sq_sqrt hlam.le]
    rcases le_or_gt (4 * β) ‖k‖ with hbig | hsmall
    · have hσ_abs : |σ| = 1 := by
        have h : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
        nlinarith [abs_nonneg σ]
      have hre : (htEig3D ξ s θ σ L τ n).re =
          ‖k‖ ^ 2 - ⟪ξ, k⟫ + 2 * σ * s * ⟪b 1, k⟫ := by
        unfold htEig3D htSymbol3D
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
          Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, b, k]
      have h1 : |⟪ξ, k⟫| ≤ β * ‖k‖ :=
        (abs_real_inner_le_norm ξ k).trans
          (mul_le_mul_of_nonneg_right (hs_xi.trans hβ_ge) (norm_nonneg k))
      have h2 : |2 * σ * s * ⟪b 1, k⟫| ≤ 2 * β * ‖k‖ := by
        simp only [abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs, abs_of_pos hs, mul_one]
        have hc : |⟪b 1, k⟫| ≤ ‖k‖ := by
          calc _ ≤ ‖b 1‖ * ‖k‖ := abs_real_inner_le_norm _ _
            _ = ‖k‖ := by rw [b.orthonormal.1 1, one_mul]
        exact mul_le_mul (by linarith) hc (abs_nonneg _) (by positivity)
      have hre_ge : (1 / 4 : ℝ) * ‖k‖ ^ 2 ≤ (htEig3D ξ s θ σ L τ n).re := by
        rw [hre]
        have h1' := (abs_le.mp h1).2
        have h2' := (abs_le.mp h2).1
        nlinarith [norm_nonneg k]
      have hnorm_ge : (1 / 4 : ℝ) * ‖k‖ ^ 2 ≤ ‖htEig3D ξ s θ σ L τ n‖ :=
        hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
      have h4le : (4 : ℝ) ≤ 32 * L * β / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]
        have h1' : Real.pi ≤ 8 * L * β := by
          have := (div_le_iff₀ (by positivity : 0 < 8 * L)).mp (hs_L.trans hβ_ge)
          linarith
        linarith
      have hdiv4 : ‖k‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖ ≤ 4 := by
        rw [div_le_iff₀ hlam]; linarith
      exact hdiv4.trans h4le
    · have hge := norm_htEig3D_ge ξ hs hL θ hσ hτ n
      have hdiv : ‖k‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖ ≤ (4 * β) ^ 2 / ((Real.pi / (2 * L)) * β) :=
        div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg k) hsmall.le 2)
          (by positivity) hge
      refine hdiv.trans_eq ?_
      field_simp [hL.ne', Real.pi_pos.ne', hβ.ne']; ring
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (div_nonneg (norm_nonneg k) hω.le)] at h

/-- Exact `β`-canceling product bound `ω_n⁻¹ * (|κ_{m,τ,j}| / ω_m) ≤ 8 L / π`. -/
theorem inv_htWeight3D_mul_freq_div_htWeight3D_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L) (n m : Fin 3 → ℤ) (j : Fin 3) :
    (htWeight3D ξ s θ σ L τ n)⁻¹ * (|tauFreq3D L τ m j| / htWeight3D ξ s θ σ L τ m) ≤
      8 * L / Real.pi := by
  have hβ := cgoBetaND_pos ξ hs
  have h1 := inv_htWeight3D_le ξ hs hL θ hσ hτ n
  have h2_coord : |tauFreq3D L τ m j| ≤ ‖tauFreqVec3D (rotFrame3D ξ θ) L τ m‖ := by
    rw [← inner_tauFreqVec3D (rotFrame3D ξ θ) L τ m j]
    calc _ ≤ ‖rotFrame3D ξ θ j‖ * ‖tauFreqVec3D (rotFrame3D ξ θ) L τ m‖ :=
          abs_real_inner_le_norm _ _
      _ = _ := by rw [(rotFrame3D ξ θ).orthonormal.1 j, one_mul]
  have h2 : |tauFreq3D L τ m j| / htWeight3D ξ s θ σ L τ m ≤
      Real.sqrt (32 * L * cgoBetaND ξ s / Real.pi) :=
    (div_le_div_of_nonneg_right h2_coord (htWeight3D_pos ξ hs hL θ hσ hτ m).le).trans
      (norm_tauFreq_div_htWeight3D_le ξ hs hL hs_xi hs_L θ hσ hτ m)
  calc (htWeight3D ξ s θ σ L τ n)⁻¹ * (|tauFreq3D L τ m j| / htWeight3D ξ s θ σ L τ m)
      ≤ Real.sqrt (2 * L / (Real.pi * cgoBetaND ξ s)) *
          Real.sqrt (32 * L * cgoBetaND ξ s / Real.pi) :=
        mul_le_mul h1 h2 (div_nonneg (abs_nonneg _) (htWeight3D_pos ξ hs hL θ hσ hτ m).le)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt ((2 * L / (Real.pi * cgoBetaND ξ s)) * (32 * L * cgoBetaND ξ s / Real.pi)) :=
        (Real.sqrt_mul (by positivity) _).symm
    _ = Real.sqrt ((8 * L / Real.pi) ^ 2) := by
        congr 1; field_simp [Real.pi_pos.ne', hβ.ne']; ring
    _ = 8 * L / Real.pi := Real.sqrt_sq (by positivity)

end RotatedFramesAndBourgainWeights

/-! ## Section 2: Haberman–Tataru 2D + `τ`-Shift Averaging Theorem & Weighted Pigeonhole -/

section HabermanTataruAveraging

/-- Global `C¹` antiderivative `G(t) = sgn(t) log(1 + |t|)` of `1 / (1 + |t|)` on `ℝ`. -/
noncomputable def absLogAntideriv (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.log (1 + t) else -Real.log (1 - t)

/-- `absLogAntideriv` has exact derivative `1 / (1 + |t|)` at EVERY `t ∈ ℝ` (including `0`). -/
theorem hasDerivAt_absLogAntideriv (t : ℝ) :
    HasDerivAt absLogAntideriv (1 / (1 + |t|)) t := by
  rcases lt_trichotomy t 0 with hneg | rfl | hpos
  · have hev : absLogAntideriv =ᶠ[𝓝 t] fun s => -Real.log (1 - s) := by
      filter_upwards [gt_mem_nhds hneg] with s hs
      simp [absLogAntideriv, not_le.mpr hs]
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) (-((-1) / (1 - t))) t :=
      (h1.log (by linarith)).neg
    have h3 : -((-1 : ℝ) / (1 - t)) = 1 / (1 + |t|) := by
      rw [abs_of_neg hneg]; ring
    exact (h2.congr_of_eventuallyEq hev).congr_deriv h3
  · rw [abs_zero, add_zero, div_one, hasDerivAt_iff_tendsto_slope_zero]
    have hlog1 : Tendsto (fun h : ℝ => h⁻¹ * Real.log (1 + h)) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun s : ℝ => Real.log (1 + s)) 1 0 := by
        have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add 1
        simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
      have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
      simpa [smul_eq_mul] using ht
    have hlog2 : Tendsto (fun h : ℝ => h⁻¹ * (-Real.log (1 - h))) (𝓝[≠] 0) (𝓝 1) := by
      have hd : HasDerivAt (fun s : ℝ => -Real.log (1 - s)) 1 0 := by
        have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).const_sub 1
        refine (h1.log (by norm_num : (1 : ℝ) - 0 ≠ 0)).neg.congr_deriv (by norm_num)
      have ht := hasDerivAt_iff_tendsto_slope_zero.mp hd
      simpa [smul_eq_mul] using ht
    have h1r : Tendsto (fun h : ℝ => h⁻¹ • (absLogAntideriv (0 + h) - absLogAntideriv 0))
        (𝓝[>] 0) (𝓝 1) := by
      refine (hlog1.mono_left (nhdsWithin_mono 0 fun x hx =>
        Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
      simp [absLogAntideriv, hh.le, smul_eq_mul]
    have h1l : Tendsto (fun h : ℝ => h⁻¹ • (absLogAntideriv (0 + h) - absLogAntideriv 0))
        (𝓝[<] 0) (𝓝 1) := by
      refine (hlog2.mono_left (nhdsWithin_mono 0 fun x hx =>
        Set.mem_compl_singleton_iff.mpr (ne_of_lt hx))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h < 0)
      simp [absLogAntideriv, not_le.mpr hh, smul_eq_mul]
    rw [← nhdsLT_sup_nhdsGT]
    exact h1l.sup h1r
  · have hev : absLogAntideriv =ᶠ[𝓝 t] fun s => Real.log (1 + s) := by
      filter_upwards [lt_mem_nhds hpos] with s hs
      simp [absLogAntideriv, hs.le]
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t :=
      h1.log (by linarith)
    have h3 : 1 / (1 + t) = 1 / (1 + |t|) := by rw [abs_of_pos hpos]
    exact (h2.congr_of_eventuallyEq hev).congr_deriv h3

/-- Universal increment bound `G(x) - G(y) ≤ 2 log(1 + (x - y))` for all `y ≤ x`. -/
theorem absLogAntideriv_sub_le {y x : ℝ} (hyx : y ≤ x) :
    absLogAntideriv x - absLogAntideriv y ≤ 2 * Real.log (1 + (x - y)) := by
  have hlog_nn : 0 ≤ Real.log (1 + (x - y)) := Real.log_nonneg (by linarith)
  unfold absLogAntideriv
  by_cases hx : 0 ≤ x
  · by_cases hy : 0 ≤ y
    · simp only [hx, hy, ↓reduceIte]
      have h1 : Real.log (1 + x) - Real.log (1 + y) = Real.log ((1 + x) / (1 + y)) :=
        (Real.log_div (by linarith) (by linarith)).symm
      have h2 : (1 + x) / (1 + y) ≤ 1 + (x - y) := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      have h3 : Real.log ((1 + x) / (1 + y)) ≤ Real.log (1 + (x - y)) :=
        Real.log_le_log (by positivity) h2
      linarith
    · simp only [hx, hy, ↓reduceIte, sub_neg_eq_add]
      have h1 : Real.log (1 + x) ≤ Real.log (1 + (x - y)) :=
        Real.log_le_log (by linarith) (by linarith)
      have h2 : Real.log (1 - y) ≤ Real.log (1 + (x - y)) :=
        Real.log_le_log (by linarith) (by linarith)
      linarith
  · have hy : ¬ 0 ≤ y := fun h => hx (h.trans hyx)
    simp only [hx, hy, ↓reduceIte]
    have h1 : -Real.log (1 - x) - -Real.log (1 - y) = Real.log ((1 - y) / (1 - x)) := by
      rw [Real.log_div (by linarith) (by linarith)]; ring
    have h2 : (1 - y) / (1 - x) ≤ 1 + (x - y) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h3 : Real.log ((1 - y) / (1 - x)) ≤ Real.log (1 + (x - y)) :=
      Real.log_le_log (div_pos (by linarith) (by linarith)) h2
    linarith

/-- Exact 1D logarithmic integral bound
`∫_S^{2S} (|A + a s| + B)⁻¹ ds ≤ (2/|a|) log(1 + |a| S/B)`. -/
theorem integral_inv_abs_linear_add_le (A : ℝ) {a B S : ℝ} (ha : a ≠ 0) (hB : 0 < B) (hS : 0 < S) :
    ∫ s in S..(2 * S), (|A + a * s| + B)⁻¹ ≤ (2 / |a|) * Real.log (1 + |a| * S / B) := by
  let F : ℝ → ℝ := fun s => a⁻¹ * absLogAntideriv ((A + a * s) / B)
  have hderiv : ∀ s : ℝ, HasDerivAt F ((|A + a * s| + B)⁻¹) s := fun s => by
    have hl : HasDerivAt (fun u : ℝ => (A + a * u) / B) (a / B) s := by
      have h1 : HasDerivAt (fun u : ℝ => A + a * u) a s := by
        simpa using ((hasDerivAt_id s).const_mul a).const_add A
      exact h1.div_const B
    have hcomp := (hasDerivAt_absLogAntideriv ((A + a * s) / B)).comp s hl
    have hmul := hcomp.const_mul a⁻¹
    refine hmul.congr_deriv ?_
    rw [abs_div, abs_of_pos hB]
    have hden : |A + a * s| + B ≠ 0 := by positivity
    field_simp [ha, hB.ne', hden]; ring
  have hcont : Continuous (fun s : ℝ => (|A + a * s| + B)⁻¹) :=
    Continuous.inv₀
      (((continuous_const.add (continuous_const.mul continuous_id)).abs).add continuous_const)
      (fun s => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hderiv s)
    (hcont.intervalIntegrable S (2 * S))]
  rcases lt_or_gt_of_ne ha with haneg | hapos
  · have harg : (A + a * (2 * S)) / B ≤ (A + a * S) / B := by
      refine div_le_div_of_nonneg_right ?_ hB.le; nlinarith
    have hinc := absLogAntideriv_sub_le harg
    have hdiff : (A + a * S) / B - (A + a * (2 * S)) / B = |a| * S / B := by
      rw [abs_of_neg haneg]; ring
    rw [hdiff] at hinc
    have hF : F (2 * S) - F S = |a|⁻¹ *
        (absLogAntideriv ((A + a * S) / B) - absLogAntideriv ((A + a * (2 * S)) / B)) := by
      dsimp only [F]; rw [abs_of_neg haneg]; field_simp [haneg.ne]; ring
    rw [hF]
    calc |a|⁻¹ * (absLogAntideriv ((A + a * S) / B) - absLogAntideriv ((A + a * (2 * S)) / B))
        ≤ |a|⁻¹ * (2 * Real.log (1 + |a| * S / B)) :=
          mul_le_mul_of_nonneg_left hinc (inv_nonneg.mpr (abs_nonneg a))
      _ = (2 / |a|) * Real.log (1 + |a| * S / B) := by ring
  · have harg : (A + a * S) / B ≤ (A + a * (2 * S)) / B := by
      refine div_le_div_of_nonneg_right ?_ hB.le; nlinarith
    have hinc := absLogAntideriv_sub_le harg
    have hdiff : (A + a * (2 * S)) / B - (A + a * S) / B = |a| * S / B := by
      rw [abs_of_pos hapos]; ring
    rw [hdiff] at hinc
    have hF : F (2 * S) - F S = |a|⁻¹ *
        (absLogAntideriv ((A + a * (2 * S)) / B) - absLogAntideriv ((A + a * S) / B)) := by
      dsimp only [F]; rw [abs_of_pos hapos]; ring
    rw [hF]
    calc |a|⁻¹ * (absLogAntideriv ((A + a * (2 * S)) / B) - absLogAntideriv ((A + a * S) / B))
        ≤ |a|⁻¹ * (2 * Real.log (1 + |a| * S / B)) :=
          mul_le_mul_of_nonneg_left hinc (inv_nonneg.mpr (abs_nonneg a))
      _ = (2 / |a|) * Real.log (1 + |a| * S / B) := by ring

/-- Elementary bound `log(1 + x) ≤ 2 √x` for all `x ≥ 0`. -/
theorem log_one_add_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have h1 : Real.log (1 + x) = 2 * Real.log (Real.sqrt (1 + x)) := by
    rw [Real.log_sqrt (by linarith)]; ring
  have h2 : Real.log (Real.sqrt (1 + x)) ≤ Real.sqrt (1 + x) - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
  have h3 : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  linarith

/-- Quarter-period singular `ENNReal` integral `∫⁻_{(0, π/2]} (√(sin u))⁻¹ ≤ π`. -/
private lemma setLIntegral_inv_sqrt_sin_quarter_le :
    ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sqrt (Real.sin u))⁻¹) ≤
      ENNReal.ofReal Real.pi := by
  have hbound_u : ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sqrt u)⁻¹) ≤
      ENNReal.ofReal (2 * Real.sqrt (Real.pi / 2)) := by
    let s : ℕ → Set ℝ := fun n => Set.Ioc (Real.pi / (2 * ((n : ℝ) + 2))) (Real.pi / 2)
    have hUnion : Set.Ioc (0 : ℝ) (Real.pi / 2) = ⋃ n : ℕ, s n := by
      ext u; simp only [Set.mem_Ioc, Set.mem_iUnion, s]
      constructor
      · intro ⟨hu0, hupi⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / (2 * u))
        refine ⟨n, ?_, hupi⟩
        rw [div_lt_iff₀ (by positivity)]
        have h1 : Real.pi / (2 * u) < (n : ℝ) + 2 := by linarith
        have h2 := (div_lt_iff₀ (by positivity : 0 < 2 * u)).mp h1
        linarith
      · rintro ⟨n, h1, h2⟩
        exact ⟨lt_trans (by positivity) h1, h2⟩
    have hmono : Monotone s := fun m n hmn u hu => by
      refine ⟨lt_of_le_of_lt ?_ hu.1, hu.2⟩
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    rw [hUnion, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    refine iSup_le fun n => ?_
    set a := Real.pi / (2 * ((n : ℝ) + 2))
    have ha_pos : 0 < a := by positivity
    have ha_le : a ≤ Real.pi / 2 := by
      dsimp only [a]
      refine div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) ?_
      nlinarith
    have hcont : ContinuousOn (fun u : ℝ => (Real.sqrt u)⁻¹) (Set.Icc a (Real.pi / 2)) :=
      fun u hu => (Real.continuous_sqrt.continuousAt.inv₀
        (Real.sqrt_pos.mpr (lt_of_lt_of_le ha_pos hu.1)).ne').continuousWithinAt
    have hint : IntegrableOn (fun u : ℝ => (Real.sqrt u)⁻¹) (Set.Ioc a (Real.pi / 2)) volume :=
      (hcont.intervalIntegrable_of_Icc ha_le).1
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun u => inv_nonneg.mpr (Real.sqrt_nonneg u))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le ha_le]
    have hderiv : ∀ u ∈ Set.uIcc a (Real.pi / 2),
        HasDerivAt (fun t : ℝ => 2 * Real.sqrt t) ((Real.sqrt u)⁻¹) u := fun u hu => by
      rw [Set.uIcc_of_le ha_le] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha_pos hu.1
      have h := (Real.hasDerivAt_sqrt hu_pos.ne').const_mul 2
      refine h.congr_deriv ?_
      have hs := (Real.sqrt_pos.mpr hu_pos).ne'
      field_simp [hs]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc ha_le)]
    linarith [Real.sqrt_nonneg a]
  have hmono_pt : ∀ u ∈ Set.Ioc (0 : ℝ) (Real.pi / 2),
      ENNReal.ofReal ((Real.sqrt (Real.sin u))⁻¹) ≤
        ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ENNReal.ofReal ((Real.sqrt u)⁻¹) := by
    intro u hu
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu0 : 0 < u := hu.1
    have hsin : (2 / Real.pi) * u ≤ Real.sin u := Real.mul_le_sin hu0.le hu.2
    have h2pu : 0 < (2 / Real.pi) * u := mul_pos (div_pos zero_lt_two Real.pi_pos) hu0
    have h1 : Real.sqrt ((2 / Real.pi) * u) ≤ Real.sqrt (Real.sin u) := Real.sqrt_le_sqrt hsin
    have h2 : (Real.sqrt (Real.sin u))⁻¹ ≤ (Real.sqrt ((2 / Real.pi) * u))⁻¹ :=
      inv_anti₀ (Real.sqrt_pos.mpr h2pu) h1
    refine h2.trans_eq ?_
    rw [Real.sqrt_mul (div_pos zero_lt_two Real.pi_pos).le, mul_inv, ← Real.sqrt_inv, inv_div]
  calc ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sqrt (Real.sin u))⁻¹)
      ≤ ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2),
          ENNReal.ofReal (Real.sqrt (Real.pi / 2)) * ENNReal.ofReal ((Real.sqrt u)⁻¹) :=
        setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hmono_pt)
    _ = ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
          ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2), ENNReal.ofReal ((Real.sqrt u)⁻¹) :=
        lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / 2)) *
          ENNReal.ofReal (2 * Real.sqrt (Real.pi / 2)) :=
        mul_le_mul_of_nonneg_left hbound_u zero_le
    _ = ENNReal.ofReal Real.pi := by
        rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
        congr 1
        calc Real.sqrt (Real.pi / 2) * (2 * Real.sqrt (Real.pi / 2))
            = 2 * (Real.sqrt (Real.pi / 2) * Real.sqrt (Real.pi / 2)) := by ring
          _ = 2 * (Real.pi / 2) := by rw [Real.mul_self_sqrt (by positivity)]
          _ = Real.pi := by ring

/-- Full-period shifted singular `ENNReal` integral `∫⁻_{(0, 2π]} (√|sin(θ - φ)|)⁻¹ ≤ 4 π`. -/
theorem setLIntegral_inv_sqrt_sin_le (φ : ℝ) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal ((Real.sqrt |Real.sin (θ - φ)|)⁻¹) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  let f : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ((Real.sqrt |Real.sin u|)⁻¹)
  have hf_per : Function.Periodic f (2 * Real.pi) := fun u => by
    dsimp only [f]; rw [Real.sin_add_two_pi]
  have hf_pi : ∀ u, f (u + Real.pi) = f u := fun u => by
    dsimp only [f]; rw [Real.sin_add_pi, abs_neg]
  have hadd_Ioc : ∀ a b d : ℝ,
      ∫⁻ u in Set.Ioc a b, f (u + d) = ∫⁻ v in Set.Ioc (a + d) (b + d), f v := fun a b d => by
    have hpre : (fun u : ℝ => u + d) ⁻¹' Set.Ioc (a + d) (b + d) = Set.Ioc a b := by
      ext u; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have h := (measurePreserving_add_right (volume : Measure ℝ) d).setLIntegral_comp_preimage_emb
      (Homeomorph.addRight d).measurableEmbedding f (Set.Ioc (a + d) (b + d))
    simpa only [hpre, Function.comp_apply] using h
  have hshift : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (θ - φ) =
      ∫⁻ u in Set.Ioc (0 : ℝ) (2 * Real.pi), f u := by
    have h1 : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (θ - φ) =
        ∫⁻ u in Set.Ioc (-φ) (2 * Real.pi - φ), f u := by
      have h0 : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (θ - φ) =
          ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (θ + (-φ)) :=
        setLIntegral_congr_fun measurableSet_Ioc fun θ _ => by rw [sub_eq_add_neg]
      rw [h0, hadd_Ioc 0 (2 * Real.pi) (-φ), zero_add, ← sub_eq_add_neg]
    rw [h1]
    set k : ℤ := ⌊-φ / (2 * Real.pi)⌋
    set c : ℝ := -φ - (k : ℝ) * (2 * Real.pi)
    have hc0 : 0 ≤ c := by
      have hle : (k : ℝ) ≤ -φ / (2 * Real.pi) := Int.floor_le _
      have hmul := (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hle
      dsimp only [c]; linarith
    have hc1 : c < 2 * Real.pi := by
      have hlt : -φ / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hlt
      dsimp only [c]; linarith
    have htr : ∫⁻ u in Set.Ioc (-φ) (2 * Real.pi - φ), f u =
        ∫⁻ u in Set.Ioc c (c + 2 * Real.pi), f u := by
      have hsh := (hadd_Ioc c (c + 2 * Real.pi) ((k : ℝ) * (2 * Real.pi))).symm
      rw [show c + (k : ℝ) * (2 * Real.pi) = -φ by dsimp only [c]; ring,
        show c + 2 * Real.pi + (k : ℝ) * (2 * Real.pi) = 2 * Real.pi - φ by dsimp only [c]; ring]
        at hsh
      rw [hsh]
      exact setLIntegral_congr_fun measurableSet_Ioc fun v _ => hf_per.int_mul k v
    rw [htr]
    have hsplit1 : Set.Ioc c (c + 2 * Real.pi) =
        Set.Ioc c (2 * Real.pi) ∪ Set.Ioc (2 * Real.pi) (c + 2 * Real.pi) :=
      (Set.Ioc_union_Ioc_eq_Ioc hc1.le (by linarith)).symm
    have hsplit2 : Set.Ioc (0 : ℝ) (2 * Real.pi) =
        Set.Ioc 0 c ∪ Set.Ioc c (2 * Real.pi) :=
      (Set.Ioc_union_Ioc_eq_Ioc hc0 hc1.le).symm
    rw [hsplit1, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),
      hsplit2, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
    congr 1
    have hsh2 := (hadd_Ioc 0 c (2 * Real.pi)).symm
    rw [zero_add] at hsh2
    rw [hsh2]
    exact setLIntegral_congr_fun measurableSet_Ioc fun v _ => hf_per v
  change ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), f (θ - φ) ≤ _
  rw [hshift]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Set.Ioc (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 Real.pi ∪ Set.Ioc Real.pi (2 * Real.pi) :=
    (Set.Ioc_union_Ioc_eq_Ioc hpi.le (by linarith)).symm
  have h2 : Set.Ioc (0 : ℝ) Real.pi =
      Set.Ioc 0 (Real.pi / 2) ∪ Set.Ioc (Real.pi / 2) Real.pi :=
    (Set.Ioc_union_Ioc_eq_Ioc (by positivity) (by linarith)).symm
  have hπ_shift : ∫⁻ u in Set.Ioc Real.pi (2 * Real.pi), f u =
      ∫⁻ u in Set.Ioc (0 : ℝ) Real.pi, f u := by
    have hsh := (hadd_Ioc 0 Real.pi Real.pi).symm
    rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at hsh
    rw [hsh]
    exact setLIntegral_congr_fun measurableSet_Ioc fun v _ => hf_pi v
  have hhalf_sym : ∫⁻ u in Set.Ioc (Real.pi / 2) Real.pi, f u =
      ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2), f u := by
    have hpre : (fun v : ℝ => Real.pi - v) ⁻¹' Set.Ioc (Real.pi / 2) Real.pi =
        Set.Ico 0 (Real.pi / 2) := by
      ext v; simp only [Set.mem_preimage, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hneg_map : ∫⁻ u in Set.Ioc (Real.pi / 2) Real.pi, f u =
        ∫⁻ v in Set.Ico (0 : ℝ) (Real.pi / 2), f (Real.pi - v) := by
      have h := (Measure.measurePreserving_sub_left (volume : Measure ℝ) Real.pi
        ).setLIntegral_comp_preimage_emb (Homeomorph.subLeft Real.pi).measurableEmbedding f
        (Set.Ioc (Real.pi / 2) Real.pi)
      simpa only [hpre, Function.comp_apply] using h.symm
    rw [hneg_map, setLIntegral_congr Ico_ae_eq_Ioc]
    refine setLIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    dsimp only [f]; rw [Real.sin_pi_sub]
  have hq : ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2), f u ≤ ENNReal.ofReal Real.pi := by
    refine (setLIntegral_congr_fun measurableSet_Ioc fun u hu => ?_).trans_le
      setLIntegral_inv_sqrt_sin_quarter_le
    dsimp only [f]
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le (by linarith [hu.2, hpi]))]
  rw [h1, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), hπ_shift,
    h2, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), hhalf_sym]
  set Q := ∫⁻ u in Set.Ioc (0 : ℝ) (Real.pi / 2), f u
  calc (Q + Q) + (Q + Q)
      ≤ (ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi) +
          (ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi) :=
        add_le_add (add_le_add hq hq) (add_le_add hq hq)
    _ = ENNReal.ofReal (4 * Real.pi) := by
        rw [← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- Explicit 2D averaging constant `C_avg(L) = max (2 L / π) 200`. -/
noncomputable def htPointwiseAvgConst (L : ℝ) : ℝ :=
  max (2 * L / Real.pi) 200

/-- **Pointwise Haberman–Tataru 2D Averaging Bound (Pure 1D Calculus + `ENNReal` Tonelli):**
For EVERY `k ∈ ℝ³`, `σ² = 1`, and `S ≥ max 1 (max (8 ‖ξ‖) ((8 ‖ξ‖)²))`,
`∫⁻_{θ ∈ (0,2π]} ∫⁻_{s ∈ (S,2S]} (‖k‖² / max(‖p_{ξ,s,θ,σ}(k)‖, (π/(2L)) s)) ≤ C_avg(L) · 2π S`. -/
theorem ht_pointwise_2d_avg_bound_3D (ξ : R3) {L S σ : ℝ} (hL : 0 < L)
    (hS1 : 1 ≤ S) (hSxi1 : 8 * ‖ξ‖ ≤ S) (hSxi2 : (8 * ‖ξ‖) ^ 2 ≤ S) (hσ : σ ^ 2 = 1) (k : R3) :
    ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Set.Ioc S (2 * S),
        ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) ≤
      ENNReal.ofReal (htPointwiseAvgConst L * (2 * Real.pi * S)) := by
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hσ_abs : |σ| = 1 := by
    have h : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
    nlinarith [abs_nonneg σ]
  have hvol_box : ∀ C : ℝ, 0 ≤ C →
      ∫⁻ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ _s in Set.Ioc S (2 * S), ENNReal.ofReal C =
        ENNReal.ofReal (C * (2 * Real.pi * S)) := fun C hC => by
    simp only [setLIntegral_const, Real.volume_Ioc]
    rw [show 2 * S - S = S by ring, sub_zero, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_mul (mul_nonneg hC hS.le)]
    congr 1; ring
  have hconst_le : ∀ C : ℝ, 0 ≤ C → C ≤ htPointwiseAvgConst L →
      (∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), ∀ s ∈ Set.Ioc S (2 * S),
        ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s) ≤ C) →
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Set.Ioc S (2 * S),
          ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) ≤
        ENNReal.ofReal (htPointwiseAvgConst L * (2 * Real.pi * S)) := fun C hC hCmax hpt => by
    calc _ ≤ ∫⁻ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ _s in Set.Ioc S (2 * S),
              ENNReal.ofReal C := by
            refine setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun θ hθ => ?_)
            exact setLIntegral_mono_ae' measurableSet_Ioc
              (Eventually.of_forall fun s hs => ENNReal.ofReal_le_ofReal (hpt θ hθ s hs))
      _ = ENNReal.ofReal (C * (2 * Real.pi * S)) := hvol_box C hC
      _ ≤ ENNReal.ofReal (htPointwiseAvgConst L * (2 * Real.pi * S)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCmax (by positivity))
  -- Case 1: ‖k‖ ≤ √S
  by_cases hk_small : ‖k‖ ≤ Real.sqrt S
  · refine hconst_le (2 * L / Real.pi) (by positivity) (le_max_left _ _) fun θ _ s hs => ?_
    have hk2 : ‖k‖ ^ 2 ≤ S := by
      calc ‖k‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg k) hk_small 2
        _ = S := Real.sq_sqrt hS.le
    have hden : (Real.pi / (2 * L)) * S ≤ max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s) :=
      (mul_le_mul_of_nonneg_left hs.1.le (by positivity)).trans (le_max_right _ _)
    calc ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)
        ≤ S / ((Real.pi / (2 * L)) * S) :=
          div_le_div₀ hS.le hk2 (by positivity) hden
      _ = 2 * L / Real.pi := by field_simp [hS.ne', Real.pi_pos.ne', hL.ne']
  push Not at hk_small
  -- Case 2: ‖k‖ ≥ 16 S
  by_cases hk_big : 16 * S ≤ ‖k‖
  · refine hconst_le 2 zero_le_two (le_trans (by norm_num) (le_max_right _ _)) fun θ _ s hs => ?_
    have hre : (1 / 2 : ℝ) * ‖k‖ ^ 2 ≤ (htSymbol3D ξ s θ σ k).re := by
      unfold htSymbol3D
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      have h1 : |⟪ξ, k⟫| ≤ ‖ξ‖ * ‖k‖ := abs_real_inner_le_norm ξ k
      have h2 : |⟪rotFrame3D ξ θ 1, k⟫| ≤ ‖k‖ := by
        calc _ ≤ ‖rotFrame3D ξ θ 1‖ * ‖k‖ := abs_real_inner_le_norm _ _
          _ = ‖k‖ := by rw [(rotFrame3D ξ θ).orthonormal.1 1, one_mul]
      have h3 : |2 * σ * s * ⟪rotFrame3D ξ θ 1, k⟫| ≤ 4 * S * ‖k‖ := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, hσ_abs,
          abs_of_pos (lt_trans hS hs.1), mul_one]
        calc 2 * s * |⟪rotFrame3D ξ θ 1, k⟫| ≤ 2 * (2 * S) * ‖k‖ :=
              mul_le_mul (by linarith [hs.2]) h2 (abs_nonneg _) (by positivity)
          _ = 4 * S * ‖k‖ := by ring
      have h1' := (abs_le.mp h1).2
      have h3' := (abs_le.mp h3).1
      nlinarith [norm_nonneg k, norm_nonneg ξ]
    have hden : (1 / 2 : ℝ) * ‖k‖ ^ 2 ≤ max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s) :=
      (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))).trans (le_max_left _ _)
    have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le (by positivity) hk_big
    calc ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)
        ≤ ‖k‖ ^ 2 / ((1 / 2 : ℝ) * ‖k‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ = 2 := by field_simp [hk_pos.ne']
  push Not at hk_big
  -- Set cylindrical coordinates (c₁, c₂) of k in the fixed frame b₀ = cgoFrameND hd3 ξ
  set b₀ := cgoFrameND hd3 ξ
  set c₁ := ⟪b₀ 1, k⟫
  set c₂ := ⟪b₀ 2, k⟫
  set r := Real.sqrt (c₁ ^ 2 + c₂ ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hinner1 : ∀ θ : ℝ, ⟪rotFrame3D ξ θ 1, k⟫ = c₁ * Real.cos θ + c₂ * Real.sin θ := fun θ => by
    rw [rotFrame3D_one, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hinner2 : ∀ θ : ℝ, ⟪rotFrame3D ξ θ 2, k⟫ = -c₁ * Real.sin θ + c₂ * Real.cos θ := fun θ => by
    rw [rotFrame3D_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hA_lo : (7 / 8 : ℝ) * ‖k‖ ^ 2 ≤ ‖k‖ ^ 2 - ⟪ξ, k⟫ := by
    have h8xi : 8 * ‖ξ‖ ≤ ‖k‖ := by
      have hsq : (8 * ‖ξ‖) ^ 2 ≤ ‖k‖ ^ 2 :=
        hSxi2.trans ((Real.sq_sqrt hS.le).symm.trans_le
          (pow_le_pow_left₀ (Real.sqrt_nonneg S) hk_small.le 2))
      nlinarith [norm_nonneg ξ, norm_nonneg k]
    have h1 := (abs_le.mp (abs_real_inner_le_norm ξ k)).2
    nlinarith [norm_nonneg k]
  -- Case 3: 4 S r ≤ (3 / 8) ‖k‖²
  by_cases hr_small : 4 * S * r ≤ (3 / 8 : ℝ) * ‖k‖ ^ 2
  · refine hconst_le 2 zero_le_two (le_trans (by norm_num) (le_max_right _ _)) fun θ _ s hs => ?_
    have hcs_r : |⟪rotFrame3D ξ θ 1, k⟫| ≤ r := by
      rw [hinner1 θ]
      have hsq : (c₁ * Real.cos θ + c₂ * Real.sin θ) ^ 2 ≤ r ^ 2 := by
        dsimp only [r]
        rw [Real.sq_sqrt (by positivity : 0 ≤ c₁ ^ 2 + c₂ ^ 2)]
        have h1 : (c₁ * Real.cos θ + c₂ * Real.sin θ) ^ 2 +
            (-c₁ * Real.sin θ + c₂ * Real.cos θ) ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
          linear_combination (c₁ ^ 2 + c₂ ^ 2) * Real.cos_sq_add_sin_sq θ
        nlinarith [sq_nonneg (-c₁ * Real.sin θ + c₂ * Real.cos θ)]
      have h := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hr_nn] at h
    have h2s : |2 * σ * s * ⟪rotFrame3D ξ θ 1, k⟫| ≤ 4 * S * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, hσ_abs,
        abs_of_pos (lt_trans hS hs.1), mul_one]
      calc 2 * s * |⟪rotFrame3D ξ θ 1, k⟫| ≤ 2 * (2 * S) * r :=
            mul_le_mul (by linarith [hs.2]) hcs_r (abs_nonneg _) (by positivity)
        _ = 4 * S * r := by ring
    have hre : (1 / 2 : ℝ) * ‖k‖ ^ 2 ≤ (htSymbol3D ξ s θ σ k).re := by
      unfold htSymbol3D
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero]
      linarith [(abs_le.mp h2s).1]
    have hden : (1 / 2 : ℝ) * ‖k‖ ^ 2 ≤ max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s) :=
      (hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))).trans (le_max_left _ _)
    have hk_pos : 0 < ‖k‖ := lt_of_le_of_lt (Real.sqrt_nonneg S) hk_small
    calc ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)
        ≤ ‖k‖ ^ 2 / ((1 / 2 : ℝ) * ‖k‖ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ = 2 := by field_simp [hk_pos.ne']
  -- Case 4 (Haberman–Tataru resonance case): 4 S r > (3 / 8) ‖k‖²
  push Not at hr_small
  have hk_pos : 0 < ‖k‖ := lt_of_le_of_lt (Real.sqrt_nonneg S) hk_small
  have hr_pos : 0 < r := by
    by_contra hle; push Not at hle
    have hr0 : r = 0 := le_antisymm hle hr_nn
    rw [hr0, mul_zero] at hr_small
    nlinarith [sq_pos_of_pos hk_pos]
  have hk2_le_rS : ‖k‖ ^ 2 ≤ (32 / 3 : ℝ) * (r * S) := by linarith
  -- Polar angle φ for (c₁, c₂) using Complex.arg
  set z : ℂ := (c₁ : ℂ) + Complex.I * (c₂ : ℂ)
  have hz_norm : ‖z‖ = r := by
    have hsq : ‖z‖ ^ 2 = r ^ 2 := by
      dsimp only [z, r]
      rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity : 0 ≤ c₁ ^ 2 + c₂ ^ 2)]
      simp [sq]
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg z), Real.sqrt_sq hr_nn] at h
  set φ : ℝ := Complex.arg z
  have hc1_eq : c₁ = r * Real.cos φ := by
    have h := Complex.cos_arg (show z ≠ 0 by intro hz0; rw [hz0, norm_zero] at hz_norm; linarith)
    have hre : z.re = c₁ := by simp [z]
    rw [hre, hz_norm] at h
    field_simp [hr_pos.ne'] at h ⊢; linarith
  have hc2_eq : c₂ = r * Real.sin φ := by
    have h := Complex.sin_arg z
    have him : z.im = c₂ := by simp [z]
    rw [him, hz_norm] at h
    field_simp [hr_pos.ne'] at h ⊢; linarith
  have h1_pol : ∀ θ : ℝ, ⟪rotFrame3D ξ θ 1, k⟫ = r * Real.cos (θ - φ) := fun θ => by
    rw [hinner1 θ, hc1_eq, hc2_eq, Real.cos_sub]; ring
  have h2_pol : ∀ θ : ℝ, ⟪rotFrame3D ξ θ 2, k⟫ = -(r * Real.sin (θ - φ)) := fun θ => by
    rw [hinner2 θ, hc1_eq, hc2_eq, Real.sin_sub]; ring
  set A : ℝ := ‖k‖ ^ 2 - ⟪ξ, k⟫
  -- Pointwise-in-θ bound on the inner s-integral for every θ with sin(θ - φ) ≠ 0
  have hinner_s : ∀ θ : ℝ, Real.sin (θ - φ) ≠ 0 →
      ∫⁻ s in Set.Ioc S (2 * S),
          ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) ≤
        ENNReal.ofReal ((32 / 3 : ℝ) * S) +
          ENNReal.ofReal ((256 / 3 : ℝ) * S) *
            ENNReal.ofReal ((Real.sqrt |Real.sin (θ - φ)|)⁻¹) := by
    intro θ hsin_ne
    have hsin_pos : 0 < |Real.sin (θ - φ)| := abs_pos.mpr hsin_ne
    by_cases hcos : |Real.cos (θ - φ)| ≤ 1 / 2
    · have hsin_ge : 1 / 2 ≤ |Real.sin (θ - φ)| := by
        have hsq : |Real.cos (θ - φ)| ^ 2 + |Real.sin (θ - φ)| ^ 2 = 1 := by
          rw [sq_abs, sq_abs, Real.cos_sq_add_sin_sq]
        have hc2 : |Real.cos (θ - φ)| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hcos 2
        nlinarith [abs_nonneg (Real.sin (θ - φ))]
      have hpt : ∀ s ∈ Set.Ioc S (2 * S),
          ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s) ≤ (32 / 3 : ℝ) := by
        intro s hs
        have him_ge : r * S ≤ ‖htSymbol3D ξ s θ σ k‖ := by
          have hs_pos : 0 < s := lt_trans hS hs.1
          have hβ_pos : 0 < cgoBetaND ξ s := cgoBetaND_pos ξ hs_pos
          have him : (htSymbol3D ξ s θ σ k).im =
              -(2 * σ * cgoBetaND ξ s * r * Real.sin (θ - φ)) := by
            unfold htSymbol3D; rw [h2_pol θ]
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
            ring
          have hβ_ge : S ≤ cgoBetaND ξ s := hs.1.le.trans (cgoBetaND_ge_self ξ hs_pos.le)
          calc r * S = 2 * S * r * (1 / 2) := by ring
            _ ≤ 2 * cgoBetaND ξ s * r * |Real.sin (θ - φ)| := by
                refine mul_le_mul ?_ hsin_ge (by norm_num)
                  (mul_nonneg (mul_nonneg zero_le_two hβ_pos.le) hr_pos.le)
                exact mul_le_mul_of_nonneg_right (by linarith) hr_pos.le
            _ = |(htSymbol3D ξ s θ σ k).im| := by
                rw [him]
                simp only [abs_neg, abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs,
                  abs_of_pos hβ_pos, abs_of_pos hr_pos]
                ring
            _ ≤ ‖htSymbol3D ξ s θ σ k‖ := Complex.abs_im_le_norm _
        calc ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)
            ≤ ‖k‖ ^ 2 / (r * S) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                (him_ge.trans (le_max_left _ _))
          _ ≤ 32 / 3 := by rw [div_le_iff₀ (by positivity)]; exact hk2_le_rS
      calc _ ≤ ∫⁻ _s in Set.Ioc S (2 * S), ENNReal.ofReal (32 / 3 : ℝ) :=
              setLIntegral_mono_ae' measurableSet_Ioc
                (Eventually.of_forall fun s hs => ENNReal.ofReal_le_ofReal (hpt s hs))
        _ = ENNReal.ofReal ((32 / 3 : ℝ) * S) := by
              rw [setLIntegral_const, Real.volume_Ioc, show 2 * S - S = S by ring,
                ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32 / 3)]
        _ ≤ _ := le_self_add
    · push Not at hcos
      set a := 2 * σ * r * Real.cos (θ - φ)
      set B := 2 * S * r * |Real.sin (θ - φ)|
      have hB : 0 < B := by positivity
      have ha_abs : r < |a| := by
        dsimp only [a]
        simp only [abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs, abs_of_pos hr_pos, mul_one]
        nlinarith
      have ha_ne : a ≠ 0 := fun h0 => by rw [h0, abs_zero] at ha_abs; linarith
      have hpt : ∀ s ∈ Set.Ioc S (2 * S),
          ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s) ≤
            (2 * ‖k‖ ^ 2) * (|A + a * s| + B)⁻¹ := by
        intro s hs
        have hs_pos : 0 < s := lt_trans hS hs.1
        have hβ_pos : 0 < cgoBetaND ξ s := cgoBetaND_pos ξ hs_pos
        have hre_eq : (htSymbol3D ξ s θ σ k).re = A + a * s := by
          unfold htSymbol3D; rw [h1_pol θ]
          simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
            Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, A, a]
          ring
        have him_ge : B ≤ |(htSymbol3D ξ s θ σ k).im| := by
          have him : (htSymbol3D ξ s θ σ k).im =
              -(2 * σ * cgoBetaND ξ s * r * Real.sin (θ - φ)) := by
            unfold htSymbol3D; rw [h2_pol θ]
            simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
              Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
            ring
          have hβ_ge : S ≤ cgoBetaND ξ s := hs.1.le.trans (cgoBetaND_ge_self ξ hs_pos.le)
          rw [him]
          simp only [abs_neg, abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs, abs_of_pos hβ_pos,
            abs_of_pos hr_pos, mul_one]
          dsimp only [B]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hr_pos.le) (abs_nonneg _)
        have hnorm_ge : (1 / 2 : ℝ) * (|A + a * s| + B) ≤ ‖htSymbol3D ξ s θ σ k‖ := by
          have h1 : |A + a * s| ≤ ‖htSymbol3D ξ s θ σ k‖ :=
            hre_eq ▸ Complex.abs_re_le_norm _
          have h2 : B ≤ ‖htSymbol3D ξ s θ σ k‖ := him_ge.trans (Complex.abs_im_le_norm _)
          linarith
        calc ‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)
            ≤ ‖k‖ ^ 2 / ((1 / 2 : ℝ) * (|A + a * s| + B)) :=
              div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
                (hnorm_ge.trans (le_max_left _ _))
          _ = (2 * ‖k‖ ^ 2) * (|A + a * s| + B)⁻¹ := by rw [div_eq_mul_inv, mul_inv]; ring
      have hcont : Continuous (fun s : ℝ => (|A + a * s| + B)⁻¹) :=
        Continuous.inv₀
          (((continuous_const.add (continuous_const.mul continuous_id)).abs).add continuous_const)
          (fun s => by positivity)
      have hint : IntegrableOn (fun s : ℝ => (|A + a * s| + B)⁻¹) (Set.Ioc S (2 * S)) volume :=
        (hcont.intervalIntegrable S (2 * S)).1
      have hratio : |a| * S / B ≤ |Real.sin (θ - φ)|⁻¹ := by
        dsimp only [a, B]
        simp only [abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs, abs_of_pos hr_pos, mul_one]
        have hcos1 : |Real.cos (θ - φ)| ≤ 1 := Real.abs_cos_le_one _
        calc 2 * r * |Real.cos (θ - φ)| * S / (2 * S * r * |Real.sin (θ - φ)|)
            = |Real.cos (θ - φ)| / |Real.sin (θ - φ)| := by
              field_simp [hr_pos.ne', hS.ne', hsin_pos.ne']
          _ ≤ 1 / |Real.sin (θ - φ)| := div_le_div_of_nonneg_right hcos1 hsin_pos.le
          _ = |Real.sin (θ - φ)|⁻¹ := one_div _
      have hint_bd : (2 * ‖k‖ ^ 2) * ∫ s in S..(2 * S), (|A + a * s| + B)⁻¹ ≤
          ((256 / 3 : ℝ) * S) * (Real.sqrt |Real.sin (θ - φ)|)⁻¹ := by
        have h1 := integral_inv_abs_linear_add_le A ha_ne hB hS
        have h2 : Real.log (1 + |a| * S / B) ≤ 2 * (Real.sqrt |Real.sin (θ - φ)|)⁻¹ := by
          calc Real.log (1 + |a| * S / B)
              ≤ Real.log (1 + |Real.sin (θ - φ)|⁻¹) :=
                Real.log_le_log (by positivity) (by linarith)
            _ ≤ 2 * Real.sqrt (|Real.sin (θ - φ)|⁻¹) :=
                log_one_add_le_two_sqrt (inv_nonneg.mpr hsin_pos.le)
            _ = 2 * (Real.sqrt |Real.sin (θ - φ)|)⁻¹ := by rw [Real.sqrt_inv]
        have h3 : (2 * ‖k‖ ^ 2) * (2 / |a|) ≤ (128 / 3 : ℝ) * S := by
          have ha_inv : 2 / |a| ≤ 2 / r := div_le_div_of_nonneg_left zero_le_two hr_pos ha_abs.le
          calc (2 * ‖k‖ ^ 2) * (2 / |a|)
              ≤ (2 * ‖k‖ ^ 2) * (2 / r) :=
                mul_le_mul_of_nonneg_left ha_inv (by positivity)
            _ = 4 * ‖k‖ ^ 2 / r := by ring
            _ ≤ 4 * ((32 / 3 : ℝ) * (r * S)) / r :=
                div_le_div_of_nonneg_right (by linarith) hr_pos.le
            _ = (128 / 3 : ℝ) * S := by field_simp [hr_pos.ne']; ring
        have hlog_nn : 0 ≤ Real.log (1 + |a| * S / B) :=
          Real.log_nonneg (by linarith [div_nonneg (mul_nonneg (abs_nonneg a) hS.le) hB.le])
        calc (2 * ‖k‖ ^ 2) * ∫ s in S..(2 * S), (|A + a * s| + B)⁻¹
            ≤ (2 * ‖k‖ ^ 2) * ((2 / |a|) * Real.log (1 + |a| * S / B)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ((2 * ‖k‖ ^ 2) * (2 / |a|)) * Real.log (1 + |a| * S / B) := by ring
          _ ≤ ((128 / 3 : ℝ) * S) * (2 * (Real.sqrt |Real.sin (θ - φ)|)⁻¹) :=
              mul_le_mul h3 h2 hlog_nn (by positivity)
          _ = ((256 / 3 : ℝ) * S) * (Real.sqrt |Real.sin (θ - φ)|)⁻¹ := by ring
      calc ∫⁻ s in Set.Ioc S (2 * S),
              ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s))
          ≤ ∫⁻ s in Set.Ioc S (2 * S), ENNReal.ofReal ((2 * ‖k‖ ^ 2) * (|A + a * s| + B)⁻¹) :=
            setLIntegral_mono_ae' measurableSet_Ioc
              (Eventually.of_forall fun s hs => ENNReal.ofReal_le_ofReal (hpt s hs))
        _ = ENNReal.ofReal (∫ s in Set.Ioc S (2 * S), (2 * ‖k‖ ^ 2) * (|A + a * s| + B)⁻¹) :=
            (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
              (Eventually.of_forall fun s => by positivity)).symm
        _ = ENNReal.ofReal ((2 * ‖k‖ ^ 2) * ∫ s in S..(2 * S), (|A + a * s| + B)⁻¹) := by
            rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith : S ≤ 2 * S)]
        _ ≤ ENNReal.ofReal (((256 / 3 : ℝ) * S) * (Real.sqrt |Real.sin (θ - φ)|)⁻¹) :=
            ENNReal.ofReal_le_ofReal hint_bd
        _ = ENNReal.ofReal ((256 / 3 : ℝ) * S) *
              ENNReal.ofReal ((Real.sqrt |Real.sin (θ - φ)|)⁻¹) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal ((32 / 3 : ℝ) * S) +
              ENNReal.ofReal ((256 / 3 : ℝ) * S) *
                ENNReal.ofReal ((Real.sqrt |Real.sin (θ - φ)|)⁻¹) :=
            le_add_self
  have hae_sin : ∀ᵐ θ ∂volume, Real.sin (θ - φ) ≠ 0 := by
    have hcnt : Set.Countable {θ : ℝ | Real.sin (θ - φ) = 0} := by
      have hsub : {θ : ℝ | Real.sin (θ - φ) = 0} ⊆
          Set.range (fun n : ℤ => φ + (n : ℝ) * Real.pi) := by
        intro θ hθ
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hθ
        exact ⟨n, by linarith⟩
      exact (Set.countable_range _).mono hsub
    exact ae_iff.mpr (by simpa [Classical.not_not] using hcnt.measure_zero volume)
  have hθ_step : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Set.Ioc S (2 * S),
        ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) ≤
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (ENNReal.ofReal ((32 / 3 : ℝ) * S) +
          ENNReal.ofReal ((256 / 3 : ℝ) * S) *
            ENNReal.ofReal ((Real.sqrt |Real.sin (θ - φ)|)⁻¹)) := by
    refine setLIntegral_mono_ae' measurableSet_Ioc ?_
    filter_upwards [hae_sin] with θ hne _
    exact hinner_s θ hne
  refine hθ_step.trans ?_
  rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, sub_zero,
    lintegral_const_mul _ (by fun_prop)]
  calc ENNReal.ofReal ((32 / 3 : ℝ) * S) * ENNReal.ofReal (2 * Real.pi) +
        ENNReal.ofReal ((256 / 3 : ℝ) * S) *
          ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal ((Real.sqrt |Real.sin (θ - φ)|)⁻¹)
      ≤ ENNReal.ofReal ((32 / 3 : ℝ) * S) * ENNReal.ofReal (2 * Real.pi) +
          ENNReal.ofReal ((256 / 3 : ℝ) * S) * ENNReal.ofReal (4 * Real.pi) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (setLIntegral_inv_sqrt_sin_le φ) zero_le)
    _ = ENNReal.ofReal ((544 / 3 : ℝ) * (2 * Real.pi * S)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (htPointwiseAvgConst L * (2 * Real.pi * S)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          ((by norm_num : (544 / 3 : ℝ) ≤ 200).trans (le_max_right _ _)) (by positivity))

/-- Plancherel `L²` norm identity `∫ ‖𝓕 f ζ‖² = ∫_{Q_L} ‖f x‖²` for continuous functions
vanishing outside `boxSetND b3 L`. -/
theorem plancherel_norm_sq_fourier_3D {L : ℝ} {f : R3 → ℂ} (hf : Continuous f)
    (hzero : ∀ x, x ∉ boxSetND b3 L → f x = 0) :
    Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume ∧
      ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 = ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 := by
  have hind : f = (boxSetND b3 L).indicator f := funext fun x => by
    by_cases hx : x ∈ boxSetND b3 L <;> simp [hx, hzero]
  have hf1 : Integrable f volume := by
    rw [hind]
    exact (integrableOn_boxSetND_of_continuous b3 L hf).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hf2 : MemLp f 2 volume := by
    rw [hind]
    exact (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet).mpr
      (memLp_two_μBox3_of_continuous L hf)
  let fL : L2R 3 := hf2.toLp f
  have hFf := fourier_ae_eq_L2_Rd hf1 hf2
  have hint_c : Integrable (fun ζ : R3 => conj (𝓕 f ζ) * 𝓕 f ζ) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) (𝓕 fL : L2R 3) (𝓕 fL : L2R 3)).congr ?_
    filter_upwards [hFf] with ζ h1
    rw [RCLike.inner_apply, mul_comm, ← h1]
  have hint_r : Integrable (fun ζ : R3 => ‖𝓕 f ζ‖ ^ 2) volume := by
    refine hint_c.re.congr (Eventually.of_forall fun ζ => ?_)
    dsimp only
    rw [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
  refine ⟨hint_r, ?_⟩
  have hpl_c : ∫ ζ : R3, conj (𝓕 f ζ) * 𝓕 f ζ = ∫ x : R3, conj (f x) * f x := by
    have h1 : inner ℂ (𝓕 fL : L2R 3) (𝓕 fL : L2R 3) = inner ℂ fL fL :=
      (Lp.fourierTransformₗᵢ R3 ℂ).inner_map_map fL fL
    have eL : ∫ ζ : R3, conj (𝓕 f ζ) * 𝓕 f ζ = inner ℂ (𝓕 fL : L2R 3) (𝓕 fL : L2R 3) := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hFf] with ζ h1
      rw [RCLike.inner_apply, mul_comm, ← h1]
    have eR : ∫ x : R3, conj (f x) * f x = inner ℂ fL fL := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf2.coeFn_toLp] with x h1
      rw [RCLike.inner_apply, mul_comm, h1]
    rw [eL, eR, h1]
  have hre := congrArg (RCLike.re (K := ℂ)) hpl_c
  rw [← integral_re hint_c] at hre
  have hint_fx : Integrable (fun x : R3 => conj (f x) * f x) volume := by
    refine (L2.integrable_inner (𝕜 := ℂ) fL fL).congr ?_
    filter_upwards [hf2.coeFn_toLp] with x h1
    rw [RCLike.inner_apply, mul_comm, h1]
  rw [← integral_re hint_fx] at hre
  have hL : ∫ ζ : R3, RCLike.re (conj (𝓕 f ζ) * 𝓕 f ζ) = ∫ ζ : R3, ‖𝓕 f ζ‖ ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun ζ => by
      dsimp only
      rw [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re])
  have hR : ∫ x : R3, RCLike.re (conj (f x) * f x) = ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 := by
    rw [← integral_indicator (measurableSet_boxSetND b3 L)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex, Complex.ofReal_re]
    by_cases hx : x ∈ boxSetND b3 L <;> simp [hx, hzero]
  rw [← hL, ← hR, hre]

/-- Discrete-to-continuous Haberman–Tataru `X_{ζ,τ}^{-1/2}` energy functional for a compactly
supported `f : R3 → ℂ`:
`htEnergy3D ξ s θ σ L τ f = ∑'_n (‖κ_{n,τ}‖² / ‖λ_{n,τ}‖) * ‖(2L)⁻³ 𝓕 f ((2π)⁻¹ κ_{n,τ}(θ))‖²`. -/
noncomputable def htEnergy3D (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ) (f : R3 → ℂ) : ℝ≥0∞ :=
  ∑' n : Fin 3 → ℤ, ENNReal.ofReal
    ((‖tauFreqVec3D (rotFrame3D ξ θ) L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
      ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
        𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D (rotFrame3D ξ θ) L τ n)‖ ^ 2)

/-- Explicit Haberman–Tataru global averaging constant `C_HT(L) = (2π)³ (2L)⁻⁶ C_avg(L)`. -/
noncomputable def htAvgConst3D (L : ℝ) : ℝ :=
  (2 * Real.pi) ^ 3 * ((2 * L) ^ 6)⁻¹ * htPointwiseAvgConst L

private lemma continuous_htSymbol3D_prod (ξ : R3) (σ : ℝ) :
    Continuous (fun p : (ℝ × ℝ) × R3 => htSymbol3D ξ p.1.1 p.1.2 σ p.2) := by
  have hp1 : Continuous (fun p : (ℝ × ℝ) × R3 => p.1.1) := continuous_fst.comp continuous_fst
  have hp2 : Continuous (fun p : (ℝ × ℝ) × R3 => p.1.2) := continuous_snd.comp continuous_fst
  have hnorm2_R3 : Continuous (fun k : R3 => ‖k‖ ^ 2) := continuous_norm.pow 2
  have hxi_R3 : Continuous (fun k : R3 => ⟪ξ, k⟫) := continuous_const.inner continuous_id
  have hi1_R3 : Continuous (fun k : R3 => ⟪cgoFrameND hd3 ξ 1, k⟫) :=
    continuous_const.inner continuous_id
  have hi2_R3 : Continuous (fun k : R3 => ⟪cgoFrameND hd3 ξ 2, k⟫) :=
    continuous_const.inner continuous_id
  have hi1 : Continuous (fun p : (ℝ × ℝ) × R3 => ⟪cgoFrameND hd3 ξ 1, p.2⟫) :=
    hi1_R3.comp continuous_snd
  have hi2 : Continuous (fun p : (ℝ × ℝ) × R3 => ⟪cgoFrameND hd3 ξ 2, p.2⟫) :=
    hi2_R3.comp continuous_snd
  have hb1 : Continuous (fun p : (ℝ × ℝ) × R3 => ⟪rotFrame3D ξ p.1.2 1, p.2⟫) := by
    have heq : (fun p : (ℝ × ℝ) × R3 => ⟪rotFrame3D ξ p.1.2 1, p.2⟫) =
        fun p => Real.cos p.1.2 * ⟪cgoFrameND hd3 ξ 1, p.2⟫ +
          Real.sin p.1.2 * ⟪cgoFrameND hd3 ξ 2, p.2⟫ := funext fun p => by
      rw [rotFrame3D_one, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [heq]
    exact ((Real.continuous_cos.comp hp2).mul hi1).add ((Real.continuous_sin.comp hp2).mul hi2)
  have hb2 : Continuous (fun p : (ℝ × ℝ) × R3 => ⟪rotFrame3D ξ p.1.2 2, p.2⟫) := by
    have heq : (fun p : (ℝ × ℝ) × R3 => ⟪rotFrame3D ξ p.1.2 2, p.2⟫) =
        fun p => (-Real.sin p.1.2) * ⟪cgoFrameND hd3 ξ 1, p.2⟫ +
          Real.cos p.1.2 * ⟪cgoFrameND hd3 ξ 2, p.2⟫ := funext fun p => by
      rw [rotFrame3D_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [heq]
    exact ((Real.continuous_sin.comp hp2).neg.mul hi1).add ((Real.continuous_cos.comp hp2).mul hi2)
  have hbeta : Continuous (fun p : (ℝ × ℝ) × R3 => cgoBetaND ξ p.1.1) :=
    Real.continuous_sqrt.comp ((hp1.pow 2).add continuous_const)
  have hre_c : Continuous (fun p : (ℝ × ℝ) × R3 =>
      ‖p.2‖ ^ 2 - ⟪ξ, p.2⟫ + 2 * σ * p.1.1 * ⟪rotFrame3D ξ p.1.2 1, p.2⟫) :=
    ((hnorm2_R3.comp continuous_snd).sub (hxi_R3.comp continuous_snd)).add
      ((continuous_const.mul hp1).mul hb1)
  have him_c : Continuous (fun p : (ℝ × ℝ) × R3 =>
      2 * σ * cgoBetaND ξ p.1.1 * ⟪rotFrame3D ξ p.1.2 2, p.2⟫) :=
    (continuous_const.mul hbeta).mul hb2
  unfold htSymbol3D
  exact (Complex.continuous_ofReal.comp hre_c).add
    (continuous_const.mul (Complex.continuous_ofReal.comp him_c))

private lemma continuous_htFourierSq_R3 {L : ℝ} {f : R3 → ℂ} (hf : Continuous f)
    (hzero : ∀ x, x ∉ boxSetND b3 L → f x = 0) :
    Continuous (fun k : R3 =>
      ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) := by
  have hind : f = (boxSetND b3 L).indicator f := funext fun x => by
    by_cases hx : x ∈ boxSetND b3 L <;> simp [hx, hzero]
  have hf1 : Integrable f volume := by
    rw [hind]
    exact (integrableOn_boxSetND_of_continuous b3 L hf).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  have h1 : Continuous (fun k : R3 => 𝓕 f ((2 * Real.pi)⁻¹ • k)) :=
    hFf_cont.comp (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))
  have h2 : Continuous (fun k : R3 => (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)) :=
    continuous_const.mul h1
  exact h2.norm.pow 2

private lemma haberman_tataru_tau_tile_le (ξ : R3) {L s σ : ℝ} (hL : 0 < L)
    (hs_pos : 0 < s) (hσ : σ ^ 2 = 1) (θ : ℝ) {f : R3 → ℂ}
    (hf : Continuous f) (hzero : ∀ x, x ∉ boxSetND b3 L → f x = 0) :
    ∫⁻ τ in tauBox3D L, htEnergy3D ξ s θ σ L τ f ≤
      ∫⁻ k : R3, ENNReal.ofReal
        ((‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) *
          ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) := by
  let K : R3 → ℝ≥0∞ := fun k =>
    ENNReal.ofReal
      ((‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) *
        ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2)
  have hsym_k : Continuous (fun k : R3 => htSymbol3D ξ s θ σ k) := by
    unfold htSymbol3D
    have hre : Continuous (fun k : R3 =>
        ‖k‖ ^ 2 - ⟪ξ, k⟫ + 2 * σ * s * ⟪rotFrame3D ξ θ 1, k⟫) :=
      ((continuous_norm.pow 2).sub (continuous_const.inner continuous_id)).add
        (continuous_const.mul (continuous_const.inner continuous_id))
    have him : Continuous (fun k : R3 =>
        2 * σ * cgoBetaND ξ s * ⟪rotFrame3D ξ θ 2, k⟫) :=
      continuous_const.mul (continuous_const.inner continuous_id)
    exact (Complex.continuous_ofReal.comp hre).add
      (continuous_const.mul (Complex.continuous_ofReal.comp him))
  have hK_meas : Measurable K := by
    dsimp only [K]
    exact ENNReal.measurable_ofReal.comp
      (((continuous_norm.pow 2).measurable.div (hsym_k.norm.measurable.max measurable_const)).mul
        (continuous_htFourierSq_R3 hf hzero).measurable)
  set b := rotFrame3D ξ θ
  let T : (Fin 3 → ℝ) → R3 := fun y => b.repr.symm (WithLp.toLp 2 y)
  have hT_mp : MeasurePreserving T (volume : Measure (Fin 3 → ℝ)) (volume : Measure R3) :=
    b.measurePreserving_repr_symm.comp (PiLp.volume_preserving_toLp (Fin 3))
  have hKT_meas : Measurable (fun y : Fin 3 → ℝ => K (T y)) := hK_meas.comp hT_mp.measurable
  have hterm_le : ∀ n : Fin 3 → ℤ, ∀ τ ∈ tauBox3D L,
      ENNReal.ofReal ((‖tauFreqVec3D b L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
        ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖ ^ 2) ≤
      K (T (fun j => (Real.pi / L) * (n j : ℝ) + τ j)) := fun n τ hτ => by
    dsimp only [K, T]
    have hk_eq : b.repr.symm (WithLp.toLp 2 fun j => (Real.pi / L) * (n j : ℝ) + τ j) =
        tauFreqVec3D b L τ n := rfl
    rw [hk_eq]
    have hge : (Real.pi / (2 * L)) * s ≤ ‖htEig3D ξ s θ σ L τ n‖ :=
      (mul_le_mul_of_nonneg_left (cgoBetaND_ge_self ξ hs_pos.le) (by positivity)).trans
        (norm_htEig3D_ge ξ hs_pos hL θ hσ hτ n)
    have hmax : max ‖htSymbol3D ξ s θ σ (tauFreqVec3D b L τ n)‖ ((Real.pi / (2 * L)) * s) =
        ‖htEig3D ξ s θ σ L τ n‖ := max_eq_left hge
    rw [hmax]
  have h_tsum : ∫⁻ τ in tauBox3D L, htEnergy3D ξ s θ σ L τ f ≤
      ∑' n : Fin 3 → ℤ, ∫⁻ τ in tauBox3D L,
        K (T (fun j => (Real.pi / L) * (n j : ℝ) + τ j)) := by
    have hmono : ∫⁻ τ in tauBox3D L, htEnergy3D ξ s θ σ L τ f ≤
        ∫⁻ τ in tauBox3D L, ∑' n : Fin 3 → ℤ,
          K (T (fun j => (Real.pi / L) * (n j : ℝ) + τ j)) :=
      setLIntegral_mono_ae' (measurableSet_tauBox3D L)
        (Eventually.of_forall fun τ hτ => tsum_le_tsum fun n => hterm_le n τ hτ)
    refine hmono.trans_eq (lintegral_tsum fun n => ?_)
    have hsh_meas : Measurable (fun τ : Fin 3 → ℝ => fun j => (Real.pi / L) * (n j : ℝ) + τ j) :=
      Measurable.of_eval fun j => measurable_const.add (measurable_pi_apply j)
    exact (hKT_meas.comp hsh_meas).aemeasurable
  refine h_tsum.trans ?_
  let sh : (Fin 3 → ℤ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun n τ j => (Real.pi / L) * (n j : ℝ) + τ j
  have hsh_int : ∀ n : Fin 3 → ℤ,
      ∫⁻ τ in tauBox3D L, K (T (sh n τ)) = ∫⁻ y in sh n '' tauBox3D L, K (T y) := fun n => by
    let c : Fin 3 → ℝ := fun j => (Real.pi / L) * (n j : ℝ)
    have hpre : (fun τ : Fin 3 → ℝ => c + τ) ⁻¹' (sh n '' tauBox3D L) = tauBox3D L := by
      ext τ; simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨τ', hτ', heq⟩
        have : τ' = τ := funext fun j => by
          have hj := congrFun heq j; dsimp only [sh, c, Pi.add_apply] at hj; linarith
        rwa [← this]
      · exact fun h => ⟨τ, h, rfl⟩
    have hca : ∀ τ : Fin 3 → ℝ, c + τ = sh n τ := fun _ => rfl
    have h := (measurePreserving_add_left (volume : Measure (Fin 3 → ℝ)) c
      ).setLIntegral_comp_preimage_emb (Homeomorph.addLeft c).measurableEmbedding
      (fun y => K (T y)) (sh n '' tauBox3D L)
    rw [hpre] at h
    simpa only [Function.comp_apply, hca] using h
  simp_rw [show ∀ n : Fin 3 → ℤ,
    (∫⁻ τ in tauBox3D L, K (T (fun j => (Real.pi / L) * (n j : ℝ) + τ j))) =
      ∫⁻ y in sh n '' tauBox3D L, K (T y) from hsh_int]
  have him_meas : ∀ n : Fin 3 → ℤ, MeasurableSet (sh n '' tauBox3D L) := fun n => by
    have hpre_inv : sh n '' tauBox3D L =
        (fun y : Fin 3 → ℝ => fun j => y j - (Real.pi / L) * (n j : ℝ)) ⁻¹' tauBox3D L := by
      ext y; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨τ, hτ, rfl⟩
        have : (fun j => sh n τ j - (Real.pi / L) * (n j : ℝ)) = τ := funext fun j => by
          dsimp only [sh]; ring
        rwa [this]
      · intro hy
        refine ⟨fun j => y j - (Real.pi / L) * (n j : ℝ), hy, funext fun j => ?_⟩
        dsimp only [sh]; ring
    rw [hpre_inv]
    exact (Measurable.of_eval fun j => (measurable_pi_apply j).sub measurable_const)
      (measurableSet_tauBox3D L)
  rw [← lintegral_iUnion him_meas (tauBox3D_translates_disjoint hL)]
  calc ∫⁻ y in ⋃ n : Fin 3 → ℤ, sh n '' tauBox3D L, K (T y)
      ≤ ∫⁻ y : Fin 3 → ℝ, K (T y) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ k : R3, K k := hT_mp.lintegral_comp_emb (by
        rw [show T = b.repr.symm ∘ (WithLp.toLp 2) from rfl]
        exact b.repr.symm.toHomeomorph.measurableEmbedding.comp
          (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.measurableEmbedding) K

/-- **Haberman–Tataru 3D Averaging Theorem (Full 3D `τ`-Shift + `(s, θ)` Integral):**
For any continuous `f : R3 → ℂ` vanishing outside `boxSetND b3 L`, `σ² = 1`, and
`S ≥ max 1 (max (8 ‖ξ‖) ((8 ‖ξ‖)²))`,
`∫⁻_{s ∈ (S,2S]} ∫⁻_{θ ∈ (0,2π]} ∫⁻_{τ ∈ tauBox3D L} htEnergy3D ξ s θ σ L τ f
  ≤ ENNReal.ofReal (htAvgConst3D L * (2 π S) * ∫_{Q_L} ‖f x‖²)`. -/
theorem haberman_tataru_avg_bound_3D (ξ : R3) {L S σ : ℝ} (hL : 0 < L)
    (hS1 : 1 ≤ S) (hSxi1 : 8 * ‖ξ‖ ≤ S) (hSxi2 : (8 * ‖ξ‖) ^ 2 ≤ S) (hσ : σ ^ 2 = 1)
    {f : R3 → ℂ} (hf : Continuous f) (hzero : ∀ x, x ∉ boxSetND b3 L → f x = 0) :
    ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ τ in tauBox3D L, htEnergy3D ξ s θ σ L τ f ≤
      ENNReal.ofReal (htAvgConst3D L * (2 * Real.pi * S) * ∫ x in boxSetND b3 L, ‖f x‖ ^ 2) := by
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hind : f = (boxSetND b3 L).indicator f := funext fun x => by
    by_cases hx : x ∈ boxSetND b3 L <;> simp [hx, hzero]
  have hf1 : Integrable f volume := by
    rw [hind]
    exact (integrableOn_boxSetND_of_continuous b3 L hf).integrable_indicator
      (measurableSet_boxSetND b3 L)
  have hFf_cont : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf1
  let K : ℝ → ℝ → R3 → ℝ≥0∞ := fun s θ k =>
    ENNReal.ofReal
      ((‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) *
        ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2)
  have hsym_cont := continuous_htSymbol3D_prod ξ σ
  have hF2_R3 := continuous_htFourierSq_R3 hf hzero
  have hK_meas : Measurable (fun p : (ℝ × ℝ) × R3 => K p.1.1 p.1.2 p.2) := by
    dsimp only [K]
    have hnum : Measurable (fun p : (ℝ × ℝ) × R3 => ‖p.2‖ ^ 2) :=
      ((continuous_norm.pow 2).comp continuous_snd).measurable
    have hden : Measurable (fun p : (ℝ × ℝ) × R3 =>
        max ‖htSymbol3D ξ p.1.1 p.1.2 σ p.2‖ ((Real.pi / (2 * L)) * p.1.1)) :=
      hsym_cont.norm.measurable.max (measurable_const.mul (measurable_fst.comp measurable_fst))
    exact ENNReal.measurable_ofReal.comp
      ((hnum.div hden).mul (hF2_R3.comp continuous_snd).measurable)
  have hstep1 : ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ τ in tauBox3D L, htEnergy3D ξ s θ σ L τ f ≤
      ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ k : R3, K s θ k :=
    setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs =>
      setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun θ _ =>
        haberman_tataru_tau_tile_le ξ hL (lt_trans hS hs.1) hσ θ hf hzero))
  refine hstep1.trans ?_
  have hswap1 : ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ k : R3, K s θ k =
      ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ k : R3, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), K s θ k :=
    setLIntegral_congr_fun measurableSet_Ioc fun s _ =>
      lintegral_lintegral_swap
        (hK_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  have hswap2 : ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ k : R3,
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), K s θ k =
      ∫⁻ k : R3, ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), K s θ k := by
    refine lintegral_lintegral_swap ?_
    have hm : Measurable (fun p : ℝ × R3 => ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), K p.1 θ p.2) :=
      Measurable.lintegral_prod_right'
        (hK_meas.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst)))
    exact hm.aemeasurable
  have hswap3 : ∀ k : R3,
      ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), K s θ k =
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Set.Ioc S (2 * S), K s θ k := fun k =>
    lintegral_lintegral_swap
      (hK_meas.comp ((measurable_fst.prodMk measurable_snd).prodMk measurable_const)).aemeasurable
  rw [hswap1, hswap2]
  simp_rw [hswap3]
  have hfactor : ∀ k : R3,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Set.Ioc S (2 * S), K s θ k ≤
        ENNReal.ofReal (htPointwiseAvgConst L * (2 * Real.pi * S)) *
          ENNReal.ofReal (‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) := by
    intro k
    have hK_eq : ∀ θ s, K s θ k =
        ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) *
          ENNReal.ofReal (‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) := by
      intro θ s; dsimp only [K]
      rw [ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (le_max_of_le_left (norm_nonneg _)))]
    simp_rw [hK_eq]
    have hsym_2d : Continuous (fun p : ℝ × ℝ => htSymbol3D ξ p.2 p.1 σ k) := by
      have hb1 : Continuous (fun p : ℝ × ℝ => ⟪rotFrame3D ξ p.1 1, k⟫) := by
        have heq : (fun p : ℝ × ℝ => ⟪rotFrame3D ξ p.1 1, k⟫) =
            fun p => Real.cos p.1 * ⟪cgoFrameND hd3 ξ 1, k⟫ +
              Real.sin p.1 * ⟪cgoFrameND hd3 ξ 2, k⟫ := funext fun p => by
          rw [rotFrame3D_one, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rw [heq]
        exact ((Real.continuous_cos.comp continuous_fst).mul continuous_const).add
          ((Real.continuous_sin.comp continuous_fst).mul continuous_const)
      have hb2 : Continuous (fun p : ℝ × ℝ => ⟪rotFrame3D ξ p.1 2, k⟫) := by
        have heq : (fun p : ℝ × ℝ => ⟪rotFrame3D ξ p.1 2, k⟫) =
            fun p => (-Real.sin p.1) * ⟪cgoFrameND hd3 ξ 1, k⟫ +
              Real.cos p.1 * ⟪cgoFrameND hd3 ξ 2, k⟫ := funext fun p => by
          rw [rotFrame3D_two, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rw [heq]
        exact ((Real.continuous_sin.comp continuous_fst).neg.mul continuous_const).add
          ((Real.continuous_cos.comp continuous_fst).mul continuous_const)
      have hbeta : Continuous (fun p : ℝ × ℝ => cgoBetaND ξ p.2) :=
        Real.continuous_sqrt.comp ((continuous_snd.pow 2).add continuous_const)
      unfold htSymbol3D
      exact (Complex.continuous_ofReal.comp
        (continuous_const.add ((continuous_const.mul continuous_snd).mul hb1))).add
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul hbeta).mul hb2)))
    have hm_inner : ∀ θ : ℝ,
        ∫⁻ s in Set.Ioc S (2 * S),
          ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s)) *
            ENNReal.ofReal (‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) =
        (∫⁻ s in Set.Ioc S (2 * S),
          ENNReal.ofReal (‖k‖ ^ 2 / max ‖htSymbol3D ξ s θ σ k‖ ((Real.pi / (2 * L)) * s))) *
          ENNReal.ofReal (‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) :=
      fun θ => lintegral_mul_const _ (by
        have h : Continuous (fun s : ℝ => htSymbol3D ξ s θ σ k) :=
          hsym_2d.comp (continuous_const.prodMk continuous_id)
        exact ENNReal.measurable_ofReal.comp
          (measurable_const.div (h.norm.measurable.max (measurable_const.mul measurable_id))))
    simp_rw [hm_inner]
    rw [lintegral_mul_const _ (by
      have hm2 : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal
            (‖k‖ ^ 2 / max ‖htSymbol3D ξ p.2 p.1 σ k‖ ((Real.pi / (2 * L)) * p.2))) :=
        ENNReal.measurable_ofReal.comp
          (measurable_const.div (hsym_2d.norm.measurable.max (measurable_const.mul measurable_snd)))
      exact hm2.lintegral_prod_right')]
    exact mul_le_mul_of_nonneg_right
      (ht_pointwise_2d_avg_bound_3D ξ hL hS1 hSxi1 hSxi2 hσ k) zero_le
  calc ∫⁻ k : R3, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ s in Set.Ioc S (2 * S), K s θ k
      ≤ ∫⁻ k : R3, ENNReal.ofReal (htPointwiseAvgConst L * (2 * Real.pi * S)) *
          ENNReal.ofReal (‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) :=
        lintegral_mono hfactor
    _ = ENNReal.ofReal (htPointwiseAvgConst L * (2 * Real.pi * S)) *
          ∫⁻ k : R3, ENNReal.ofReal (‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) :=
        lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hF2_R3.measurable)
    _ = ENNReal.ofReal (htAvgConst3D L * (2 * Real.pi * S) *
          ∫ x in boxSetND b3 L, ‖f x‖ ^ 2) := by
        have hpull : ∀ k : R3,
            ENNReal.ofReal (‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) =
              ENNReal.ofReal (((2 * L) ^ 6)⁻¹) *
                ENNReal.ofReal (‖𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) := fun k => by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by positivity : 0 < (2 * L) ^ 3), mul_pow, inv_pow]
          ring
        simp_rw [hpull]
        have hFf_sc : Measurable (fun k : R3 => ENNReal.ofReal (‖𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2)) :=
          ENNReal.measurable_ofReal.comp
            ((hFf_cont.comp (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ))).norm.pow 2).measurable
        rw [lintegral_const_mul _ hFf_sc]
        have hscale : ∫⁻ k : R3, ENNReal.ofReal (‖𝓕 f ((2 * Real.pi)⁻¹ • k)‖ ^ 2) =
            ENNReal.ofReal ((2 * Real.pi) ^ 3) * ∫⁻ ζ : R3, ENNReal.ofReal (‖𝓕 f ζ‖ ^ 2) := by
          have hc : (2 * Real.pi)⁻¹ ≠ (0 : ℝ) := by positivity
          have hsm : Measurable (fun k : R3 => (2 * Real.pi)⁻¹ • k) :=
            (continuous_const_smul ((2 * Real.pi)⁻¹ : ℝ)).measurable
          have hmap : Measure.map (fun k : R3 => (2 * Real.pi)⁻¹ • k) (volume : Measure R3) =
              ENNReal.ofReal ((2 * Real.pi) ^ 3) • (volume : Measure R3) := by
            refine Measure.ext fun s hs => ?_
            rw [Measure.map_apply hsm hs, smul_apply, smul_eq_mul,
              Measure.addHaar_preimage_smul volume hc s, finrank_euclideanSpace_fin,
              inv_pow, inv_inv, abs_of_pos (by positivity)]
          have hg_m : Measurable (fun ζ : R3 => ENNReal.ofReal (‖𝓕 f ζ‖ ^ 2)) :=
            ENNReal.measurable_ofReal.comp (hFf_cont.norm.pow 2).measurable
          rw [← lintegral_map hg_m hsm, hmap, lintegral_smul_measure, smul_eq_mul]
        have ⟨hint_Ff, hpl⟩ := plancherel_norm_sq_fourier_3D hf hzero
        have hFf_eq : ∫⁻ ζ : R3, ENNReal.ofReal (‖𝓕 f ζ‖ ^ 2) =
            ENNReal.ofReal (∫ x in boxSetND b3 L, ‖f x‖ ^ 2) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint_Ff
            (Eventually.of_forall fun _ => sq_nonneg _), hpl]
        rw [hscale, hFf_eq]
        have hI_nn : 0 ≤ ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 :=
          setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
        have hC_nn : 0 ≤ htPointwiseAvgConst L := le_trans (by norm_num) (le_max_right _ _)
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; unfold htAvgConst3D; ring

private lemma measurable_htEnergy3D_prod (ξ : R3) (L σ : ℝ) {f : R3 → ℂ}
    (hf : Continuous f) (hz : ∀ x, x ∉ boxSetND b3 L → f x = 0) :
    Measurable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => htEnergy3D ξ p.1.1 p.1.2 σ L p.2 f) := by
  have hnorm2_R3 : Continuous (fun k : R3 => ‖k‖ ^ 2) := continuous_norm.pow 2
  have hxi_R3 : Continuous (fun k : R3 => ⟪ξ, k⟫) := continuous_const.inner continuous_id
  have hF2_R3 := continuous_htFourierSq_R3 hf hz
  have hp1 : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => p.1.1) :=
    continuous_fst.comp continuous_fst
  have hp2 : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => p.1.2) :=
    continuous_snd.comp continuous_fst
  have hterm_m : ∀ n : Fin 3 → ℤ,
      Measurable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
        ENNReal.ofReal
          ((‖tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n‖ ^ 2 /
            ‖htEig3D ξ p.1.1 p.1.2 σ L p.2 n‖) *
            ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
              𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n)‖ ^ 2)) := by
    intro n
    have hτj : ∀ j : Fin 3, Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
        tauFreq3D L p.2 n j) := fun j =>
      continuous_const.add ((continuous_apply j).comp continuous_snd)
    have hk_cont : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
        tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n) := by
      have heq : (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
          tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n) =
          fun p => tauFreq3D L p.2 n 0 • cgoFrameND hd3 ξ 0 +
            tauFreq3D L p.2 n 1 • (Real.cos p.1.2 • cgoFrameND hd3 ξ 1 +
              Real.sin p.1.2 • cgoFrameND hd3 ξ 2) +
            tauFreq3D L p.2 n 2 • ((-Real.sin p.1.2) • cgoFrameND hd3 ξ 1 +
              Real.cos p.1.2 • cgoFrameND hd3 ξ 2) := funext fun p => by
        set b := rotFrame3D ξ p.1.2
        have h1 := (b.sum_repr' (tauFreqVec3D b L p.2 n)).symm
        rw [Fin.sum_univ_three, inner_tauFreqVec3D, inner_tauFreqVec3D, inner_tauFreqVec3D] at h1
        simp only [b, rotFrame3D_zero, rotFrame3D_one, rotFrame3D_two] at h1
        exact h1
      rw [heq]
      have hc1 : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
          Real.cos p.1.2 • cgoFrameND hd3 ξ 1 + Real.sin p.1.2 • cgoFrameND hd3 ξ 2) :=
        ((Real.continuous_cos.comp hp2).smul continuous_const).add
          ((Real.continuous_sin.comp hp2).smul continuous_const)
      have hc2 : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
          (-Real.sin p.1.2) • cgoFrameND hd3 ξ 1 + Real.cos p.1.2 • cgoFrameND hd3 ξ 2) :=
        (((Real.continuous_sin.comp hp2).neg).smul continuous_const).add
          ((Real.continuous_cos.comp hp2).smul continuous_const)
      exact (((hτj 0).smul continuous_const).add ((hτj 1).smul hc1)).add ((hτj 2).smul hc2)
    have heig_cont : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
        htEig3D ξ p.1.1 p.1.2 σ L p.2 n) := by
      have heq : (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => htEig3D ξ p.1.1 p.1.2 σ L p.2 n) =
          fun p => ((‖tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n‖ ^ 2 -
            ⟪ξ, tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n⟫ +
            2 * σ * p.1.1 * tauFreq3D L p.2 n 1 : ℝ) : ℂ) +
            Complex.I * ((2 * σ * cgoBetaND ξ p.1.1 * tauFreq3D L p.2 n 2 : ℝ) : ℂ) :=
        funext fun p => by
          unfold htEig3D htSymbol3D; rw [inner_tauFreqVec3D, inner_tauFreqVec3D]
      rw [heq]
      have hbeta : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => cgoBetaND ξ p.1.1) :=
        Real.continuous_sqrt.comp ((hp1.pow 2).add continuous_const)
      have hre_c : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
          ‖tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n‖ ^ 2 -
            ⟪ξ, tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n⟫ +
            2 * σ * p.1.1 * tauFreq3D L p.2 n 1) :=
        ((hnorm2_R3.comp hk_cont).sub (hxi_R3.comp hk_cont)).add
          ((continuous_const.mul hp1).mul (hτj 1))
      have him_c : Continuous (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
          2 * σ * cgoBetaND ξ p.1.1 * tauFreq3D L p.2 n 2) :=
        (continuous_const.mul hbeta).mul (hτj 2)
      exact (Complex.continuous_ofReal.comp hre_c).add
        (continuous_const.mul (Complex.continuous_ofReal.comp him_c))
    exact ENNReal.measurable_ofReal.comp
      (((hnorm2_R3.comp hk_cont).measurable.div heig_cont.norm.measurable).mul
        (hF2_R3.comp hk_cont).measurable)
  have hsup : (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => htEnergy3D ξ p.1.1 p.1.2 σ L p.2 f) =
      fun p => ⨆ s : Finset (Fin 3 → ℤ), ∑ n ∈ s,
        ENNReal.ofReal
          ((‖tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n‖ ^ 2 /
            ‖htEig3D ξ p.1.1 p.1.2 σ L p.2 n‖) *
            ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
              𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D (rotFrame3D ξ p.1.2) L p.2 n)‖ ^ 2) :=
    funext fun p => tsum_eq_iSup_sum
  rw [hsup]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun n _ => hterm_m n

private lemma lintegral_triple_sum_push (L S : ℝ)
    (F : Fin 3 → ℝ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞) (c : ℝ≥0∞)
    (hFm : ∀ j, Measurable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => F j p.1.1 p.1.2 p.2)) :
    ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ τ in tauBox3D L, c * ∑ j : Fin 3, F j s θ τ =
    c * ∑ j : Fin 3, ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ τ in tauBox3D L, F j s θ τ := by
  have h1 : ∀ s θ, ∫⁻ τ in tauBox3D L, c * ∑ j : Fin 3, F j s θ τ =
      c * ∑ j : Fin 3, ∫⁻ τ in tauBox3D L, F j s θ τ := fun s θ => by
    have hm1 : ∀ j : Fin 3, Measurable (fun τ : Fin 3 → ℝ => F j s θ τ) := fun j =>
      (hFm j).comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm1 j),
      lintegral_finsetSum _ fun j _ => hm1 j]
  simp_rw [h1]
  have h2 : ∀ s, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        c * ∑ j : Fin 3, ∫⁻ τ in tauBox3D L, F j s θ τ =
      c * ∑ j : Fin 3, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ τ in tauBox3D L, F j s θ τ := fun s => by
    have hm2 : ∀ j, Measurable (fun θ : ℝ => ∫⁻ τ in tauBox3D L, F j s θ τ) := fun j =>
      ((hFm j).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        ).lintegral_prod_right'
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm2 j),
      lintegral_finsetSum _ fun j _ => hm2 j]
  simp_rw [h2]
  have hm3 : ∀ j, Measurable (fun s : ℝ => ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ τ in tauBox3D L, F j s θ τ) := fun j =>
    (hFm j).lintegral_prod_right'.lintegral_prod_right'
  rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm3 j),
    lintegral_finsetSum _ fun j _ => hm3 j]

private lemma lintegral_triple_add (L S : ℝ)
    (A B : ℝ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞)
    (hAm : Measurable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => A p.1.1 p.1.2 p.2)) :
    ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ τ in tauBox3D L, (A s θ τ + B s θ τ) =
    (∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ τ in tauBox3D L, A s θ τ) +
    (∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
      ∫⁻ τ in tauBox3D L, B s θ τ) := by
  have h1 : ∀ s θ, ∫⁻ τ in tauBox3D L, (A s θ τ + B s θ τ) =
      (∫⁻ τ in tauBox3D L, A s θ τ) + ∫⁻ τ in tauBox3D L, B s θ τ := fun s θ =>
    lintegral_add_left
      (hAm.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)) _
  simp_rw [h1]
  have h2 : ∀ s, ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ((∫⁻ τ in tauBox3D L, A s θ τ) + ∫⁻ τ in tauBox3D L, B s θ τ) =
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ τ in tauBox3D L, A s θ τ) +
      (∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ τ in tauBox3D L, B s θ τ) := fun s =>
    lintegral_add_left
      ((hAm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        ).lintegral_prod_right') _
  simp_rw [h2]
  exact lintegral_add_left (hAm.lintegral_prod_right'.lintegral_prod_right') _

/-- **Weighted Simultaneous `ENNReal` Pigeonhole for Haberman–Tataru Parameters:**
Given two sets of 3 "small" compactly supported functions `d₁, d₂` (`∫ ‖d_j‖² ≤ δ²`) and one set
of 3 "order-one" functions `g` (`∫ ‖g_j‖² ≤ M²`), for ANY `S ≥ max 1 (max (8 ‖ξ‖) ((8 ‖ξ‖)²))`,
there exists a SINGLE triple `(s, θ, τ) ∈ (S, 2S] × (0, 2π] × tauBox3D L` where simultaneously:
- `htEnergy3D ξ s θ 1 L τ (d₁ j) ≤ C_p * δ²`,
- `htEnergy3D ξ s θ (-1) L τ (d₂ j) ≤ C_p * δ²`,
- `htEnergy3D ξ s θ 1 L τ (g j) ≤ C_p * M²`,
- `htEnergy3D ξ s θ (-1) L τ (g j) ≤ C_p * M²`,
for all `j : Fin 3`, where `C_p = 24 * (2 L / π)³ * htAvgConst3D L` is independent of `S, δ, M`! -/
theorem exists_good_ht_params_3D (ξ : R3) {L S δ M : ℝ} (hL : 0 < L)
    (hS1 : 1 ≤ S) (hSxi1 : 8 * ‖ξ‖ ≤ S) (hSxi2 : (8 * ‖ξ‖) ^ 2 ≤ S)
    (hδ : 0 < δ) (hM : 0 < M)
    {d₁ d₂ g : Fin 3 → R3 → ℂ}
    (hd₁_c : ∀ j, Continuous (d₁ j)) (hd₂_c : ∀ j, Continuous (d₂ j)) (hg_c : ∀ j, Continuous (g j))
    (hd₁_z : ∀ j x, x ∉ boxSetND b3 L → d₁ j x = 0)
    (hd₂_z : ∀ j x, x ∉ boxSetND b3 L → d₂ j x = 0)
    (hg_z : ∀ j x, x ∉ boxSetND b3 L → g j x = 0)
    (hd₁_L2 : ∀ j, ∫ x in boxSetND b3 L, ‖d₁ j x‖ ^ 2 ≤ δ ^ 2)
    (hd₂_L2 : ∀ j, ∫ x in boxSetND b3 L, ‖d₂ j x‖ ^ 2 ≤ δ ^ 2)
    (hg_L2 : ∀ j, ∫ x in boxSetND b3 L, ‖g j x‖ ^ 2 ≤ M ^ 2) :
    let C_p : ℝ := 24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L
    ∃ s ∈ Set.Ioc S (2 * S), ∃ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), ∃ τ ∈ tauBox3D L,
      (∀ j : Fin 3, htEnergy3D ξ s θ 1 L τ (d₁ j) ≤ ENNReal.ofReal (C_p * δ ^ 2)) ∧
      (∀ j : Fin 3, htEnergy3D ξ s θ (-1) L τ (d₂ j) ≤ ENNReal.ofReal (C_p * δ ^ 2)) ∧
      (∀ j : Fin 3, htEnergy3D ξ s θ 1 L τ (g j) ≤ ENNReal.ofReal (C_p * M ^ 2)) ∧
      (∀ j : Fin 3, htEnergy3D ξ s θ (-1) L τ (g j) ≤ ENNReal.ofReal (C_p * M ^ 2)) := by
  intro C_p
  have hS : 0 < S := lt_of_lt_of_le zero_lt_one hS1
  have hCavg_pos : 0 < htAvgConst3D L := by
    unfold htAvgConst3D htPointwiseAvgConst
    have h200 : (0 : ℝ) < max (2 * L / Real.pi) 200 :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  let S₁ : ℝ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞ := fun s θ τ =>
    ENNReal.ofReal (δ ^ 2)⁻¹ * ∑ j : Fin 3, htEnergy3D ξ s θ 1 L τ (d₁ j)
  let S₂ : ℝ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞ := fun s θ τ =>
    ENNReal.ofReal (δ ^ 2)⁻¹ * ∑ j : Fin 3, htEnergy3D ξ s θ (-1) L τ (d₂ j)
  let S₃ : ℝ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞ := fun s θ τ =>
    ENNReal.ofReal (M ^ 2)⁻¹ * ∑ j : Fin 3, htEnergy3D ξ s θ 1 L τ (g j)
  let S₄ : ℝ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞ := fun s θ τ =>
    ENNReal.ofReal (M ^ 2)⁻¹ * ∑ j : Fin 3, htEnergy3D ξ s θ (-1) L τ (g j)
  let H : ℝ → ℝ → (Fin 3 → ℝ) → ℝ≥0∞ := fun s θ τ => S₁ s θ τ + S₂ s θ τ + S₃ s θ τ + S₄ s θ τ
  have hterm_bd : ∀ {f : R3 → ℂ} {σ B : ℝ}, σ ^ 2 = 1 → 0 < B → Continuous f →
      (∀ x, x ∉ boxSetND b3 L → f x = 0) → (∫ x in boxSetND b3 L, ‖f x‖ ^ 2 ≤ B ^ 2) →
      ENNReal.ofReal (B ^ 2)⁻¹ *
        ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ∫⁻ τ in tauBox3D L, htEnergy3D ξ s θ σ L τ f ≤
      ENNReal.ofReal (htAvgConst3D L * (2 * Real.pi * S)) := fun {f σ B} hσ hB hf hz hL2 => by
    have h1 := haberman_tataru_avg_bound_3D ξ hL hS1 hSxi1 hSxi2 hσ hf hz
    calc ENNReal.ofReal (B ^ 2)⁻¹ * _
        ≤ ENNReal.ofReal (B ^ 2)⁻¹ *
            ENNReal.ofReal (htAvgConst3D L * (2 * Real.pi * S) * ∫ x in boxSetND b3 L, ‖f x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 zero_le
      _ ≤ ENNReal.ofReal (B ^ 2)⁻¹ *
            ENNReal.ofReal (htAvgConst3D L * (2 * Real.pi * S) * B ^ 2) :=
          mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hL2 (by positivity))) zero_le
      _ = ENNReal.ofReal (htAvgConst3D L * (2 * Real.pi * S)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hB.ne']
  have hS1m : Measurable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => S₁ p.1.1 p.1.2 p.2) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_htEnergy3D_prod ξ L 1 (hd₁_c j) (hd₁_z j))
  have hS2m : Measurable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => S₂ p.1.1 p.1.2 p.2) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_htEnergy3D_prod ξ L (-1) (hd₂_c j) (hd₂_z j))
  have hS3m : Measurable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => S₃ p.1.1 p.1.2 p.2) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ =>
      measurable_htEnergy3D_prod ξ L 1 (hg_c j) (hg_z j))
  have hblock : ∀ {F : Fin 3 → R3 → ℂ} {σ B : ℝ}, σ ^ 2 = 1 → 0 < B →
      (∀ j, Continuous (F j)) → (∀ j x, x ∉ boxSetND b3 L → F j x = 0) →
      (∀ j, ∫ x in boxSetND b3 L, ‖F j x‖ ^ 2 ≤ B ^ 2) →
      ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ τ in tauBox3D L, ENNReal.ofReal (B ^ 2)⁻¹ *
          ∑ j : Fin 3, htEnergy3D ξ s θ σ L τ (F j) ≤
      ENNReal.ofReal (3 * htAvgConst3D L * (2 * Real.pi * S)) :=
    fun {F σ B} hσ hB hFc hFz hFL2 => by
      rw [lintegral_triple_sum_push L S (fun j s θ τ => htEnergy3D ξ s θ σ L τ (F j)) _
        fun j => measurable_htEnergy3D_prod ξ L σ (hFc j) (hFz j), Finset.mul_sum]
      calc ∑ j : Fin 3, _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (htAvgConst3D L * (2 * Real.pi * S)) :=
            Finset.sum_le_sum fun j _ => hterm_bd hσ hB (hFc j) (hFz j) (hFL2 j)
        _ = ENNReal.ofReal (3 * htAvgConst3D L * (2 * Real.pi * S)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
              ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
            congr 1; ring
  have hH_le : ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∫⁻ τ in tauBox3D L, H s θ τ ≤
      ENNReal.ofReal (12 * htAvgConst3D L * (2 * Real.pi * S)) := by
    dsimp only [H]
    rw [lintegral_triple_add L S _ _ ((hS1m.add hS2m).add hS3m),
      lintegral_triple_add L S _ _ (hS1m.add hS2m), lintegral_triple_add L S _ _ hS1m]
    calc _ ≤ ((ENNReal.ofReal (3 * htAvgConst3D L * (2 * Real.pi * S)) +
              ENNReal.ofReal (3 * htAvgConst3D L * (2 * Real.pi * S))) +
              ENNReal.ofReal (3 * htAvgConst3D L * (2 * Real.pi * S))) +
              ENNReal.ofReal (3 * htAvgConst3D L * (2 * Real.pi * S)) :=
          add_le_add (add_le_add (add_le_add
            (hblock (by norm_num) hδ hd₁_c hd₁_z hd₁_L2)
            (hblock (by norm_num) hδ hd₂_c hd₂_z hd₂_L2))
            (hblock (by norm_num) hM hg_c hg_z hg_L2))
            (hblock (by norm_num) hM hg_c hg_z hg_L2)
      _ = ENNReal.ofReal (12 * htAvgConst3D L * (2 * Real.pi * S)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have hex : ∃ s ∈ Set.Ioc S (2 * S), ∃ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi), ∃ τ ∈ tauBox3D L,
      H s θ τ ≤ ENNReal.ofReal C_p := by
    by_contra hall
    push Not at hall
    have hlow : ENNReal.ofReal (24 * htAvgConst3D L * (2 * Real.pi * S)) ≤
        ∫⁻ s in Set.Ioc S (2 * S), ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          ∫⁻ τ in tauBox3D L, H s θ τ := by
      have h1 : ∀ s ∈ Set.Ioc S (2 * S), ∀ θ ∈ Set.Ioc (0 : ℝ) (2 * Real.pi),
          ENNReal.ofReal (24 * htAvgConst3D L) ≤ ∫⁻ τ in tauBox3D L, H s θ τ := by
        intro s hs θ hθ
        have hconst : ∫⁻ _τ in tauBox3D L, ENNReal.ofReal C_p =
            ENNReal.ofReal (24 * htAvgConst3D L) := by
          rw [setLIntegral_const, volume_tauBox3D hL, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; dsimp only [C_p]
          field_simp [hL.ne', Real.pi_pos.ne']
        rw [← hconst]
        exact setLIntegral_mono_ae' (measurableSet_tauBox3D L)
          (Eventually.of_forall fun τ hτ => (hall s hs θ hθ τ hτ).le)
      have h2 : ∀ s ∈ Set.Ioc S (2 * S),
          ENNReal.ofReal (24 * htAvgConst3D L * (2 * Real.pi)) ≤
            ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ∫⁻ τ in tauBox3D L, H s θ τ := by
        intro s hs
        have hconst : ∫⁻ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (24 * htAvgConst3D L) =
            ENNReal.ofReal (24 * htAvgConst3D L * (2 * Real.pi)) := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
        rw [← hconst]
        exact setLIntegral_mono_ae' measurableSet_Ioc
          (Eventually.of_forall fun θ hθ => h1 s hs θ hθ)
      have hconst : ∫⁻ _s in Set.Ioc S (2 * S),
            ENNReal.ofReal (24 * htAvgConst3D L * (2 * Real.pi)) =
          ENNReal.ofReal (24 * htAvgConst3D L * (2 * Real.pi * S)) := by
        rw [setLIntegral_const, Real.volume_Ioc, show 2 * S - S = S by ring,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [← hconst]
      exact setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall fun s hs => h2 s hs)
    have hcontra := hlow.trans hH_le
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcontra
    nlinarith [mul_pos hCavg_pos (by positivity : 0 < 2 * Real.pi * S)]
  obtain ⟨s, hs, θ, hθ, τ, hτ, hH⟩ := hex
  have hextract : ∀ {x : ℝ≥0∞} {B : ℝ}, 0 < B →
      ENNReal.ofReal (B ^ 2)⁻¹ * x ≤ ENNReal.ofReal C_p → x ≤ ENNReal.ofReal (C_p * B ^ 2) := by
    intro x B hB h1
    have h2 := mul_le_mul_of_nonneg_left h1 (zero_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal (B ^ 2))
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg B), mul_inv_cancel₀ (pow_pos hB 2).ne',
      ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (sq_nonneg B), mul_comm] at h2
    exact h2
  refine ⟨s, hs, θ, hθ, τ, hτ, fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_⟩
  · refine hextract hδ ?_
    calc ENNReal.ofReal (δ ^ 2)⁻¹ * htEnergy3D ξ s θ 1 L τ (d₁ j)
        ≤ S₁ s θ τ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k => htEnergy3D ξ s θ 1 L τ (d₁ k))
              (fun _ _ => zero_le) (Finset.mem_univ j)) zero_le
      _ ≤ H s θ τ := le_trans le_self_add (le_trans le_self_add le_self_add)
      _ ≤ ENNReal.ofReal C_p := hH
  · refine hextract hδ ?_
    calc ENNReal.ofReal (δ ^ 2)⁻¹ * htEnergy3D ξ s θ (-1) L τ (d₂ j)
        ≤ S₂ s θ τ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k => htEnergy3D ξ s θ (-1) L τ (d₂ k))
              (fun _ _ => zero_le) (Finset.mem_univ j)) zero_le
      _ ≤ H s θ τ := le_trans le_add_self (le_trans le_self_add le_self_add)
      _ ≤ ENNReal.ofReal C_p := hH
  · refine hextract hM ?_
    calc ENNReal.ofReal (M ^ 2)⁻¹ * htEnergy3D ξ s θ 1 L τ (g j)
        ≤ S₃ s θ τ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k => htEnergy3D ξ s θ 1 L τ (g k))
              (fun _ _ => zero_le) (Finset.mem_univ j)) zero_le
      _ ≤ H s θ τ := le_trans le_add_self le_self_add
      _ ≤ ENNReal.ofReal C_p := hH
  · refine hextract hM ?_
    calc ENNReal.ofReal (M ^ 2)⁻¹ * htEnergy3D ξ s θ (-1) L τ (g j)
        ≤ S₄ s θ τ := mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (f := fun k => htEnergy3D ξ s θ (-1) L τ (g k))
              (fun _ _ => zero_le) (Finset.mem_univ j)) zero_le
      _ ≤ H s θ τ := le_add_self
      _ ≤ ENNReal.ofReal C_p := hH

end HabermanTataruAveraging

/-! ## Section 3: Exact `C¹` `X_{ζ,τ}^{1/2}` Contraction & Weak `H¹` Quasimodes -/

section C1ExactQuasimode

/-- Real-valued continuous functions are integrable on `boxSetND b L`. -/
private lemma integrableOn_boxSetND_real_of_continuous (b : OrthonormalBasis (Fin 3) ℝ R3)
    (L : ℝ) {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b L) volume :=
  (integrableOn_boxSetND_of_continuous b L (Complex.continuous_ofReal.comp hf)).re

/-- Logarithmic gradient component `a_k(x) = ∂_k γ(x) / (2 γ(x))` of a `C¹` conductivity `γ`. -/
noncomputable def b3GradLog (γ : R3 → ℝ) (k : Fin 3) (x : R3) : ℝ :=
  fderiv ℝ γ x (b3 k) / (2 * γ x)

theorem continuous_b3GradLog {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x)
    (k : Fin 3) : Continuous (b3GradLog γ k) :=
  ((ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
    (hγ.continuous_fderiv one_ne_zero)).div
    (continuous_const.mul hγ.continuous) (fun x => mul_ne_zero two_ne_zero (hγ_pos x).ne')

theorem fderiv_eq_zero_of_notMem_closedBall_sub_one {R : ℝ} {γ : R3 → ℝ}
    (hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    {x : R3} (hx : R < ‖x‖) :
    fderiv ℝ γ x = 0 := by
  have hev : γ =ᶠ[𝓝 x] Function.const R3 (1 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have hny : R < ‖y‖ := by
      have htri := norm_sub_norm_le x y
      linarith
    have hnot : y ∉ Metric.closedBall (0 : R3) R := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hz : γ y - 1 = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) fun h => hnot (hsupp h)
    dsimp only [Function.const_apply]; linarith
  rw [hev.fderiv_eq, fderiv_const]; rfl

theorem fderiv_eq_zero_of_eq_zero_outside {R : ℝ} {g : R3 → ℝ}
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0) {x : R3} (hx : R < ‖x‖) :
    fderiv ℝ g x = 0 := by
  have hev : g =ᶠ[𝓝 x] Function.const R3 (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x (sub_pos.mpr hx)] with y hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    exact hsupp y (by have := norm_sub_norm_le x y; linarith)
  rw [hev.fderiv_eq, fderiv_const]; rfl

theorem b3GradLog_eq_zero_of_notMem_closedBall {R : ℝ} {γ : R3 → ℝ}
    (hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (k : Fin 3) {x : R3} (hx : R < ‖x‖) :
    b3GradLog γ k x = 0 := by
  unfold b3GradLog
  rw [fderiv_eq_zero_of_notMem_closedBall_sub_one hsupp hx]
  simp

theorem mollify3D_eq_zero_outside {R r : ℝ} (hr : 0 < r) {f : R3 → ℝ}
    (hsupp : ∀ x : R3, R < ‖x‖ → f x = 0) {x : R3} (hx : R + Real.sqrt 3 * r < ‖x‖) :
    mollify3D r f x = 0 := by
  unfold mollify3D
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  dsimp only [Pi.zero_apply]
  rcases lt_or_ge (Real.sqrt 3 * r) ‖y‖ with hy | hy
  · rw [polyMollifier3D_eq_zero_of_norm_gt hr hy, zero_mul]
  · have hxy : R < ‖x - y‖ := by
      have htri := norm_sub_norm_le x y
      linarith
    rw [hsupp (x - y) hxy, mul_zero]

/-- **Pure `C⁰` Heine–Cantor Uniform Mollification Approximation (ZERO Hölder Modulus):**
for ANY continuous compactly supported `f : R3 → ℝ` and ANY `ε > 0`, there exists `r₀ > 0`
such that `|mollify3D r f x - f x| ≤ ε` uniformly for all `r ∈ (0, r₀)` and all `x : R3`. -/
theorem mollify3D_uniform_approx_C0 {R ε : ℝ} (_hR : 0 ≤ R) (hε : 0 < ε) {f : R3 → ℝ}
    (hf : Continuous f) (hsupp : ∀ x : R3, R < ‖x‖ → f x = 0) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀, ∀ x : R3, |mollify3D r f x - f x| ≤ ε := by
  have huc : UniformContinuousOn f (Metric.closedBall (0 : R3) (R + 1)) :=
    (isCompact_closedBall (0 : R3) (R + 1)).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  have hsq3_lt2 : Real.sqrt 3 < 2 := by
    have h : Real.sqrt 3 < Real.sqrt 4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rwa [show Real.sqrt 4 = 2 by norm_num] at h
  refine ⟨min (δ / 2) (1 / 4), lt_min (by positivity) (by norm_num), fun r ⟨hr, hr_lt⟩ x => ?_⟩
  have hsr_lt_δ : Real.sqrt 3 * r < δ := by
    have hr1 : r < δ / 2 := lt_of_lt_of_le hr_lt (min_le_left _ _)
    nlinarith [Real.sqrt_nonneg 3]
  have hsr_lt_half : Real.sqrt 3 * r < 1 / 2 := by
    have hr2 : r < 1 / 4 := lt_of_lt_of_le hr_lt (min_le_right _ _)
    nlinarith [Real.sqrt_nonneg 3]
  have hphi := integrable_polyMollifier3D hr
  have h1 := integral_polyMollifier3D_eq_one hr
  have hpt : ∀ y : R3, |polyMollifier3D r y * (f (x - y) - f x)| ≤ polyMollifier3D r y * ε := by
    intro y
    rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hr y)]
    rcases lt_or_ge (Real.sqrt 3 * r) ‖y‖ with hy | hy
    · rw [polyMollifier3D_eq_zero_of_norm_gt hr hy, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (polyMollifier3D_nonneg hr y)
      rcases lt_or_ge (R + Real.sqrt 3 * r) ‖x‖ with hxbig | hxsmall
      · have hx1 : R < ‖x‖ := by nlinarith [Real.sqrt_nonneg 3]
        have hx2 : R < ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
        rw [hsupp x hx1, hsupp (x - y) hx2, sub_self, abs_zero]
        exact hε.le
      · have hxm : x ∈ Metric.closedBall (0 : R3) (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        have hxym : x - y ∈ Metric.closedBall (0 : R3) (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri := norm_sub_le x y
          linarith
        have hdist : dist (x - y) x < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hy.trans_lt hsr_lt_δ
        have hlt := hδ (x - y) hxym x hxm hdist
        rw [Real.dist_eq] at hlt
        exact hlt.le
  have hdiff_int : Integrable (fun y : R3 => polyMollifier3D r y * (f (x - y) - f x)) volume := by
    refine (hphi.mul_const ε).mono'
      (hphi.aestronglyMeasurable.mul
        (((hf.comp (continuous_const.sub continuous_id)).sub continuous_const
          ).aestronglyMeasurable))
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]; exact hpt y
  have hsub_eq : mollify3D r f x - f x =
      ∫ y : R3, polyMollifier3D r y * (f (x - y) - f x) := by
    have hconst : f x = ∫ y : R3, polyMollifier3D r y * f x := by
      rw [integral_mul_const, h1, one_mul]
    have hm_int : Integrable (fun y : R3 => polyMollifier3D r y * f (x - y)) volume := by
      have hsum := hdiff_int.add (hphi.mul_const (f x))
      refine hsum.congr (Eventually.of_forall fun y => by simp only [Pi.add_apply]; ring)
    unfold mollify3D
    conv_lhs => rw [hconst]
    rw [← integral_sub hm_int (hphi.mul_const (f x))]
    refine integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [hsub_eq]
  calc |∫ y : R3, polyMollifier3D r y * (f (x - y) - f x)|
      ≤ ∫ y : R3, |polyMollifier3D r y * (f (x - y) - f x)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : R3, polyMollifier3D r y * ε :=
        integral_mono hdiff_int.abs (hphi.mul_const ε) hpt
    _ = ε := by rw [integral_mul_const, h1, one_mul]

theorem contDiff_realCondSqrt_C1 {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) :
    ContDiff ℝ 1 (realCondSqrt γ) := by
  have heq : realCondSqrt γ = fun x => Complex.ofRealCLM (Real.sqrt (γ x)) := rfl
  rw [heq]
  exact Complex.ofRealCLM.contDiff.comp (hγ.sqrt fun x => (hγ_pos x).ne')

theorem contDiff_inv_realCondSqrt_C1 {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) :
    ContDiff ℝ 1 (fun x => (realCondSqrt γ x)⁻¹) :=
  (contDiff_realCondSqrt_C1 hγ hγ_pos).inv (realCondSqrt_ne_zero hγ_pos)

theorem dirDeriv_realCondSqrt_C1 (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) (x : R3) :
    dirDeriv b j (realCondSqrt γ) x =
      ((fderiv ℝ γ x (b j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x := by
  have hs_pos : 0 < Real.sqrt (γ x) := Real.sqrt_pos.mpr (hγ_pos x)
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (γ x))) (γ x) :=
    Real.hasDerivAt_sqrt (hγ_pos x).ne'
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp (γ x) h1.hasFDerivAt).comp x
    (hγ.differentiable one_ne_zero x).hasFDerivAt
  have hfun : realCondSqrt γ = (Complex.ofRealCLM ∘ Real.sqrt) ∘ γ := rfl
  unfold dirDeriv
  rw [hfun, h2.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Function.comp_apply]
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp [hs_pos.ne', (hγ_pos x).ne']
  rw [Real.sq_sqrt (hγ_pos x).le]

theorem dirDeriv_inv_realCondSqrt_C1 (b : OrthonormalBasis (Fin 3) ℝ R3) (j : Fin 3)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) (x : R3) :
    dirDeriv b j (fun z => (realCondSqrt γ z)⁻¹) x =
      -((fderiv ℝ γ x (b j) / (2 * γ x) : ℝ) : ℂ) * (realCondSqrt γ x)⁻¹ := by
  have hs_ne : realCondSqrt γ x ≠ 0 := realCondSqrt_ne_zero hγ_pos x
  have hinv := ((hasDerivAt_inv hs_ne).hasFDerivAt.restrictScalars ℝ).comp x
    ((contDiff_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x).hasFDerivAt
  have hfun : (fun z => (realCondSqrt γ z)⁻¹) = (fun y : ℂ => y⁻¹) ∘ realCondSqrt γ := rfl
  unfold dirDeriv
  rw [hfun, hinv.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ (realCondSqrt γ) x (b j) * (-(realCondSqrt γ x ^ 2)⁻¹) = _
  have hd := dirDeriv_realCondSqrt_C1 b j hγ hγ_pos x
  unfold dirDeriv at hd
  rw [hd]
  field_simp [hs_ne]

/-- **Exact `C¹` Compact-Support `H¹₀(Q_L)` Membership:**
any `C¹` real function vanishing outside `closedBall 0 R` (`2 R < L`) lies in `H10Box3 L hL`,
proved by `C⁰` uniform mollification of `g` and `∇g` via `fderiv_mollify3D_comm_C1`. -/
theorem embH1_mem_H10Box3_of_C1_compact_support {R L : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g)
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0) :
    embH1 L hL g hg ∈ H10Box3 L hL := by
  change embH1 L hL g hg ∈ (H10Box3 L hL : Set (H1Box3 L))
  rw [← (isClosed_H10Box3 L hL).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨Cg, hCg_bd⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hCg_all : ∀ z : R3, |g z| ≤ max Cg 0 := fun z => by
    rcases le_or_gt ‖z‖ R with hz | hz
    · have hm : z ∈ Metric.closedBall (0 : R3) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      have h := (hCg_bd z hm).trans (le_max_left Cg 0)
      rwa [Real.norm_eq_abs] at h
    · rw [hsupp z hz, abs_zero]; exact le_max_right _ _
  obtain ⟨Mg, hMg_bd⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hg.continuous_fderiv one_ne_zero).continuousOn
  have hMg_all : ∀ z : R3, ‖fderiv ℝ g z‖ ≤ max Mg 0 := fun z => by
    rcases le_or_gt ‖z‖ R with hz | hz
    · have hm : z ∈ Metric.closedBall (0 : R3) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      exact (hMg_bd z hm).trans (le_max_left _ _)
    · rw [fderiv_eq_zero_of_eq_zero_outside hsupp hz, norm_zero]; exact le_max_right _ _
  let δ : ℝ := ε / (4 * Real.sqrt ((2 * L) ^ 3))
  have hδ : 0 < δ := by positivity
  obtain ⟨r_g, hr_g, happrox_g⟩ := mollify3D_uniform_approx_C0 hR hδ hg.continuous hsupp
  have hdj_cont : ∀ j : Fin 3, Continuous (fun x => fderiv ℝ g x (b3 j)) := fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hdj_supp : ∀ j : Fin 3, ∀ x : R3, R < ‖x‖ → fderiv ℝ g x (b3 j) = 0 := fun j x hx => by
    rw [fderiv_eq_zero_of_eq_zero_outside hsupp hx]; rfl
  obtain ⟨r₀, hr₀, happrox₀⟩ := mollify3D_uniform_approx_C0 hR hδ (hdj_cont 0) (hdj_supp 0)
  obtain ⟨r₁, hr₁, happrox₁⟩ := mollify3D_uniform_approx_C0 hR hδ (hdj_cont 1) (hdj_supp 1)
  obtain ⟨r₂, hr₂, happrox₂⟩ := mollify3D_uniform_approx_C0 hR hδ (hdj_cont 2) (hdj_supp 2)
  let r_gap : ℝ := (L / 2 - R) / (2 * Real.sqrt 3)
  have hr_gap : 0 < r_gap := by
    have h1 : 0 < L / 2 - R := by linarith
    positivity
  let r : ℝ := min (min r_g r_gap) (min r₀ (min r₁ r₂)) / 2
  have hr : 0 < r := by positivity
  have hr_lt_g : r < r_g := by
    have h1 : min (min r_g r_gap) (min r₀ (min r₁ r₂)) ≤ r_g :=
      (min_le_left _ _).trans (min_le_left _ _)
    dsimp only [r]; linarith
  have hr_lt_gap : r < r_gap := by
    have h1 : min (min r_g r_gap) (min r₀ (min r₁ r₂)) ≤ r_gap :=
      (min_le_left _ _).trans (min_le_right _ _)
    dsimp only [r]; linarith
  have hr_lt_0 : r < r₀ := by
    have h1 : min (min r_g r_gap) (min r₀ (min r₁ r₂)) ≤ r₀ :=
      (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [r]; linarith
  have hr_lt_1 : r < r₁ := by
    have h1 : min (min r_g r_gap) (min r₀ (min r₁ r₂)) ≤ r₁ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [r]; linarith
  have hr_lt_2 : r < r₂ := by
    have h1 : min (min r_g r_gap) (min r₀ (min r₁ r₂)) ≤ r₂ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    dsimp only [r]; linarith
  have hgr_c2 : ContDiff ℝ 2 (mollify3D r g) :=
    (contDiff_mollify3D_two hr (le_max_right Cg 0) hg.continuous.aestronglyMeasurable hCg_all).1
  have hgr_bdry : VanishesBoxBdryR L (mollify3D r g) := fun k y _ => by
    have hloc : ∀ t : ℝ, |t| = L / 2 → mollify3D r g (boxPoint b3 k t y) = 0 := fun t ht => by
      refine mollify3D_eq_zero_outside hr hsupp ?_
      have hnorm_ge : L / 2 ≤ ‖boxPoint b3 k t y‖ := by
        calc L / 2 = |⟪b3 k, boxPoint b3 k t y⟫| := by rw [boxPoint_inner_same, ht]
          _ ≤ ‖b3 k‖ * ‖boxPoint b3 k t y‖ := abs_real_inner_le_norm _ _
          _ = ‖boxPoint b3 k t y‖ := by rw [b3.orthonormal.1 k, one_mul]
      have hsr : Real.sqrt 3 * r < (L / 2 - R) / 2 := by
        have h1 : Real.sqrt 3 * r < Real.sqrt 3 * r_gap :=
          mul_lt_mul_of_pos_left hr_lt_gap (Real.sqrt_pos.mpr (by norm_num))
        have h2 : Real.sqrt 3 * r_gap = (L / 2 - R) / 2 := by
          dsimp only [r_gap]; field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        linarith
      linarith
    exact ⟨hloc (L / 2) (abs_of_pos (by linarith)),
      hloc (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩
  let V := embH1 L hL (mollify3D r g) (hgr_c2.of_le (by norm_num))
  refine ⟨V, embH1_mem_H10Box3 hL hgr_c2 hgr_bdry, ?_⟩
  rw [dist_eq_norm, ← embH1_sub hL hg (hgr_c2.of_le (by norm_num))]
  have hsq_lt : ‖embH1 L hL (g - mollify3D r g) (hg.sub (hgr_c2.of_le (by norm_num)))‖ ^ 2 <
      ε ^ 2 := by
    rw [h1_norm_sq_eq, h1ValNormSq_embH1, h1GradNormSq_embH1]
    have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
      have h1 := setIntegral_boxSetND_b3_le_torus (0 : R3) hL
        (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
      simpa [Measure.real] using h1
    have hval_le : ∫ x in boxSetND b3 L, ((g - mollify3D r g) x) ^ 2 ≤ (2 * L) ^ 3 * δ ^ 2 := by
      have h1 : ∫ x in boxSetND b3 L, ((g - mollify3D r g) x) ^ 2 ≤
          ∫ _x in boxSetND b3 L, δ ^ 2 := by
        refine setIntegral_mono_on
          (integrableOn_boxSetND_real_of_continuous b3 L
            ((hg.continuous.sub hgr_c2.continuous).pow 2))
          (integrableOn_boxSetND_real_of_continuous b3 L continuous_const)
          (measurableSet_boxSetND b3 L) fun x _ => ?_
        rw [Pi.sub_apply, ← sq_abs, abs_sub_comm]
        exact pow_le_pow_left₀ (abs_nonneg _) (happrox_g r ⟨hr, hr_lt_g⟩ x) 2
      calc _ ≤ ∫ _x in boxSetND b3 L, δ ^ 2 := h1
        _ = (∫ _x in boxSetND b3 L, (1 : ℝ)) * δ ^ 2 := by
            rw [← integral_mul_const]; simp
        _ ≤ (2 * L) ^ 3 * δ ^ 2 := mul_le_mul_of_nonneg_right hvol (sq_nonneg δ)
    have hgrad_le : ∫ x in boxSetND b3 L,
          ∑ j : Fin 3, (gradVec (g - mollify3D r g) x j) ^ 2 ≤
        (2 * L) ^ 3 * (3 * δ ^ 2) := by
      have hb3_eq : ∀ j : Fin 3, b3 j = EuclideanSpace.single j (1 : ℝ) := fun j => by
        ext k; simp [b3, EuclideanSpace.basisFun_apply]
      have hpt : ∀ x ∈ boxSetND b3 L,
          ∑ j : Fin 3, (gradVec (g - mollify3D r g) x j) ^ 2 ≤ 3 * δ ^ 2 := fun x _ => by
        have hterm : ∀ j : Fin 3, (gradVec (g - mollify3D r g) x j) ^ 2 ≤ δ ^ 2 := fun j => by
          unfold gradVec
          rw [← hb3_eq j,
            fderiv_sub (hg.differentiable one_ne_zero x)
              ((hgr_c2.of_le (by norm_num)).differentiable one_ne_zero x),
            sub_apply,
            fderiv_mollify3D_comm_C1 hr (le_max_right Cg 0) (le_max_right Mg 0) hg hCg_all
              hMg_all j x,
            ← sq_abs, abs_sub_comm]
          have hj_bd :
              |mollify3D r (fun z => fderiv ℝ g z (b3 j)) x - fderiv ℝ g x (b3 j)| ≤ δ := by
            fin_cases j
            · exact happrox₀ r ⟨hr, hr_lt_0⟩ x
            · exact happrox₁ r ⟨hr, hr_lt_1⟩ x
            · exact happrox₂ r ⟨hr, hr_lt_2⟩ x
          exact pow_le_pow_left₀ (abs_nonneg _) hj_bd 2
        calc ∑ j : Fin 3, (gradVec (g - mollify3D r g) x j) ^ 2
            ≤ ∑ _j : Fin 3, δ ^ 2 := Finset.sum_le_sum fun j _ => hterm j
          _ = 3 * δ ^ 2 := by simp
      have h1 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec (g - mollify3D r g) x j) ^ 2 ≤
          ∫ _x in boxSetND b3 L, (3 * δ ^ 2) :=
        setIntegral_mono_on
          (integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
            (continuous_gradVec_coord_h1 (hg.sub (hgr_c2.of_le (by norm_num))) j).pow 2))
          (integrableOn_boxSetND_real_of_continuous b3 L continuous_const)
          (measurableSet_boxSetND b3 L) hpt
      calc _ ≤ ∫ _x in boxSetND b3 L, (3 * δ ^ 2) := h1
        _ = (∫ _x in boxSetND b3 L, (1 : ℝ)) * (3 * δ ^ 2) := by
            rw [← integral_mul_const]; simp
        _ ≤ (2 * L) ^ 3 * (3 * δ ^ 2) := mul_le_mul_of_nonneg_right hvol (by positivity)
    have h4 : (2 * L) ^ 3 * δ ^ 2 + (2 * L) ^ 3 * (3 * δ ^ 2) = ε ^ 2 / 4 := by
      dsimp only [δ]
      rw [div_pow, mul_pow (4 : ℝ), Real.sq_sqrt (by positivity : 0 ≤ (2 * L) ^ 3)]
      have hne : (2 * L) ^ 3 ≠ 0 := by positivity
      field_simp [hne]; ring
    nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (embH1 L hL (g - mollify3D r g) (hg.sub (hgr_c2.of_le (by norm_num))))]

/-- **Weak `H¹₀(Q_L)` Elliptic Lift Error from a Weak Residual Bound (`ContDiff ℝ 1 u`):**
exact `C¹` refinement of `weak_H1_lift_grad_err_of_residual` requiring only `ContDiff ℝ 1 u`. -/
theorem weak_H1_lift_grad_err_of_residual_C1 {L c_min C_max R_res : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hR_nn : 0 ≤ R_res)
    {γ : R3 → ℝ} (hγ_cont : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    {u : R3 → ℂ} (hu : ContDiff ℝ 1 u)
    (hres : ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
      ‖∫ x in boxSetND b3 L, (γ x : ℂ) *
          ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ)‖ ≤
        R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖) :
    let U := embH1C L hL u hu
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
    have hur : ContDiff ℝ 1 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
    have hui : ContDiff ℝ 1 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
    have h1 := h1AnisoBilin_embH1 hL (isoMat3 γ) hur (he.of_le (by norm_num))
    have h2 := h1AnisoBilin_embH1 hL (isoMat3 γ) hui (he.of_le (by norm_num))
    have hre_d : ∀ j x, gradVec (fun z => (u z).re) x j = (dirDeriv b3 j u x).re := fun j x => by
      unfold gradVec dirDeriv
      have h := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
      change (fderiv ℝ (Complex.reCLM ∘ u) x) (EuclideanSpace.single j 1) = _
      rw [h.fderiv, ← hb3_eq j]; rfl
    have him_d : ∀ j x, gradVec (fun z => (u z).im) x j = (dirDeriv b3 j u x).im := fun j x => by
      unfold gradVec dirDeriv
      have h := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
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
      have hi_r := integrableOn_boxSetND_real_of_continuous b3 L hcr
      have hi_i := integrableOn_boxSetND_real_of_continuous b3 L hci
      have hr_eq := (Complex.ofRealCLM.integral_comp_comm hi_r).symm
      have hi_eq := (Complex.ofRealCLM.integral_comp_comm hi_i).symm
      simp only [Complex.ofRealCLM_apply] at hr_eq hi_eq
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
    refine ⟨?_, ?_⟩
    · have h1 := Complex.abs_re_le_norm
        (((h1AnisoBilin L (isoMat3 γ) U.1 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) +
          Complex.I *
            ((h1AnisoBilin L (isoMat3 γ) U.2 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ))
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero] at h1
      exact h1.trans hbd
    · have h1 := Complex.abs_im_le_norm
        (((h1AnisoBilin L (isoMat3 γ) U.1 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ) +
          Complex.I *
            ((h1AnisoBilin L (isoMat3 γ) U.2 (embH1 L hL e (he.of_le (by norm_num))) : ℝ) : ℂ))
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_re, one_mul, zero_add] at h1
      exact h1.trans hbd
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
      have heq_bil : h1AnisoBilin L (isoMat3 γ) (a - alift) (a - alift) =
          h1AnisoBilin L (isoMat3 γ) a (a - alift) := by
        rw [h1AnisoBilin_sub_left hc_min hA_cont hE,
          weakAnisoDirichletLift_harmonic hL hc_min hA_cont hE a _ hdiff_mem, sub_zero]
      calc c_min * h1GradNormSq L (a - alift)
          ≤ h1AnisoBilin L (isoMat3 γ) (a - alift) (a - alift) := hell
        _ = h1AnisoBilin L (isoMat3 γ) a (a - alift) := heq_bil
        _ ≤ |h1AnisoBilin L (isoMat3 γ) a (a - alift)| := le_abs_self _
        _ ≤ R_res * ‖a - alift‖ := hall (a - alift) hdiff_mem
        _ ≤ R_res * (Real.sqrt (1 + L ^ 2 / 12) * Real.sqrt (h1GradNormSq L (a - alift))) :=
            mul_le_mul_of_nonneg_left hnorm_le hR_nn
        _ = R_res * Real.sqrt (1 + L ^ 2 / 12) * Real.sqrt (h1GradNormSq L (a - alift)) := by ring
    have hg_nn : 0 ≤ h1GradNormSq L (a - alift) := sq_nonneg _
    rcases eq_or_lt_of_le hg_nn with h0 | hpos
    · rw [← h0]; positivity
    · have hrt_pos : 0 < Real.sqrt (h1GradNormSq L (a - alift)) := Real.sqrt_pos.mpr hpos
      have hdiv : c_min * Real.sqrt (h1GradNormSq L (a - alift)) ≤
          R_res * Real.sqrt (1 + L ^ 2 / 12) := by
        have hmul : (c_min * Real.sqrt (h1GradNormSq L (a - alift))) *
              Real.sqrt (h1GradNormSq L (a - alift)) ≤
            (R_res * Real.sqrt (1 + L ^ 2 / 12)) * Real.sqrt (h1GradNormSq L (a - alift)) := by
          calc _ = c_min * (Real.sqrt (h1GradNormSq L (a - alift)) ^ 2) := by ring
            _ = c_min * h1GradNormSq L (a - alift) := by rw [Real.sq_sqrt hg_nn]
            _ ≤ _ := hlin
        exact le_of_mul_le_mul_right hmul hrt_pos
      have hrt_le : Real.sqrt (h1GradNormSq L (a - alift)) ≤
          (R_res / c_min) * Real.sqrt (1 + L ^ 2 / 12) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc_min]; linarith
      calc h1GradNormSq L (a - alift)
          = (Real.sqrt (h1GradNormSq L (a - alift))) ^ 2 := (Real.sq_sqrt hg_nn).symm
        _ ≤ ((R_res / c_min) * Real.sqrt (1 + L ^ 2 / 12)) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt_le 2
        _ = (1 + L ^ 2 / 12) * (R_res / c_min) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + L ^ 2 / 12)]; ring
  unfold h1GradNormSqC
  have h1 := hsingle U.1 (fun e he hbe => (hcomp_bound e he hbe).1)
  have h2 := hsingle U.2 (fun e he hbe => (hcomp_bound e he hbe).2)
  dsimp only [Ulift, weakAnisoDirichletLiftC]
  linarith

/-- Boundedness of continuous functions pulled back via `torusToBoxND b L`. -/
private lemma exists_bound_torusToBoxND_ht (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    {g : R3 → ℂ} (hg : Continuous g) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : UnitAddTorus (Fin 3), ‖g (torusToBoxND b L t)‖ ≤ B := by
  have hsub : Set.range (torusToBoxND b L) ⊆ Metric.closedBall (0 : R3) (Real.sqrt 3 * L) := by
    rintro _ ⟨t, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖torusToBoxND b L t‖ ^ 2 ≤ (Real.sqrt 3 * L) ^ 2 := by
      rw [← b.repr.norm_map, EuclideanSpace.norm_sq_eq]
      have ht : ∀ j : Fin 3, ‖b.repr (torusToBoxND b L t) j‖ ^ 2 ≤ L ^ 2 := fun j => by
        have hcoord : b.repr (torusToBoxND b L t) j =
            L * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j := by
          unfold torusToBoxND; rw [LinearIsometryEquiv.apply_symm_apply]
        rw [hcoord, Real.norm_eq_abs, sq_abs]
        have hI := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).2 j
        have habs : |(UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j| ≤
            1 := abs_le.mpr ⟨by linarith [hI.1], by linarith [hI.2]⟩
        have hsq1 : ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j) ^ 2
            ≤ 1 := by
          rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (one_pow 2)
        rw [mul_pow]; exact (mul_le_mul_of_nonneg_left hsq1 (sq_nonneg L)).trans_eq (mul_one _)
      calc ∑ j : Fin 3, ‖b.repr (torusToBoxND b L t) j‖ ^ 2
          ≤ ∑ _j : Fin 3, L ^ 2 := Finset.sum_le_sum fun j _ => ht j
        _ = 3 * L ^ 2 := by simp
        _ = (Real.sqrt 3 * L) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) (Real.sqrt 3 * L)).exists_bound_of_continuousOn
    hg.continuousOn
  exact ⟨max B 0, le_max_right _ _, fun t => (hB _ (hsub ⟨t, rfl⟩)).trans (le_max_left _ _)⟩

/-- `MemLp 2` of a continuous function restricted to `boxSetND b3 L` with `conj(tauPhase3D)` on
`L2TorusND 3`. -/
private lemma memLp_torus_indicator_tau (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ} (hL : 0 < L)
    (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f) :
    MemLp (fun t => (boxSetND b3 L).indicator
        (fun z => conj (tauPhase3D b τ z) * f z) (torusToBoxND b (2 * L) t)) 2
      (torusMeasureND 3) := by
  have h2L : 0 < 2 * L := by positivity
  obtain ⟨B, hBnn, hB⟩ := exists_bound_torusToBoxND_ht b h2L hf
  have hmeas : AEStronglyMeasurable (fun t => (boxSetND b3 L).indicator
      (fun z => conj (tauPhase3D b τ z) * f z) (torusToBoxND b (2 * L) t))
      (torusMeasureND 3) := by
    have hinner : Measurable (fun z : R3 => conj (tauPhase3D b τ z) * f z) :=
      (Complex.continuous_conj.measurable.comp (measurable_tauPhase3D b τ)).mul hf.measurable
    exact ((hinner.indicator (measurableSet_boxSetND b3 L)).comp
      (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable
  refine MemLp.of_bound hmeas B (Eventually.of_forall fun t => ?_)
  by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
  · rw [Set.indicator_of_mem hm, norm_mul, RCLike.norm_conj, norm_tauPhase3D, one_mul]
    exact hB t
  · rw [Set.indicator_of_notMem hm, norm_zero]; exact hBnn

/-- `L2TorusND 3` inner product identity for a box-indicator function with `tauPhase3D`. -/
private lemma inner_l2Torus_tau_box_indicator (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g)
    (gLp : L2TorusND 3)
    (hg_ae : (gLp : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        g (torusToBoxND b (2 * L) t)) :
    inner ℂ ((memLp_torus_indicator_tau b hL τ hf).toLp _) gLp =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b3 L, conj (f x) * g x := by
  have h2L : 0 < 2 * L := by positivity
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ (((memLp_torus_indicator_tau b hL τ hf).toLp _) t) (gLp t)) =ᵐ[
      torusMeasureND 3]
      fun t => (boxSetND b3 L).indicator (fun z => conj (f z) * g z)
        (torusToBoxND b (2 * L) t) := by
    filter_upwards [(memLp_torus_indicator_tau b hL τ hf).coeFn_toLp, hg_ae] with t h1 h2
    rw [h1, h2, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) t
    set tp := tauPhase3D b τ x
    by_cases hm : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply]
      have hmul : tp * conj tp = 1 := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_tauPhase3D]; norm_num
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
    Set.inter_eq_left.mpr (boxSetND_b3_subset_any_2L b hL), Complex.real_smul,
    Complex.ofReal_inv]

/-- `L2TorusND 3` inner product of two box-indicator functions with `tauPhase3D`. -/
private lemma inner_l2Torus_tau_box_indicator_both (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f g : R3 → ℂ} (hf : Continuous f) (hg : Continuous g) :
    inner ℂ ((memLp_torus_indicator_tau b hL τ hf).toLp _)
        ((memLp_torus_indicator_tau b hL τ hg).toLp _) =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b3 L, conj (f x) * g x := by
  have h2L : 0 < 2 * L := by positivity
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ (((memLp_torus_indicator_tau b hL τ hf).toLp _) t)
        (((memLp_torus_indicator_tau b hL τ hg).toLp _) t)) =ᵐ[torusMeasureND 3]
      fun t => (boxSetND b3 L).indicator (fun z => conj (f z) * g z)
        (torusToBoxND b (2 * L) t) := by
    filter_upwards [(memLp_torus_indicator_tau b hL τ hf).coeFn_toLp,
      (memLp_torus_indicator_tau b hL τ hg).coeFn_toLp] with t h1 h2
    rw [h1, h2, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) t
    set tp := tauPhase3D b τ x
    by_cases hm : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, Set.indicator_of_mem hm, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hmul : tp * conj tp = 1 := by
        rw [Complex.mul_conj', ← Complex.ofReal_pow, norm_tauPhase3D]; norm_num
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
    Set.inter_eq_left.mpr (boxSetND_b3_subset_any_2L b hL), Complex.real_smul,
    Complex.ofReal_inv]

/-- Exact torus Fourier coefficient of a `tauPhase3D`-shifted box indicator as a box integral. -/
private lemma repr_torus_indicator_tau_eq_box (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_tau b hL τ hf).toLp _) n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
        ∫ x in boxSetND b3 L, conj (tauMode3D b L τ n x) * f x := by
  have h2L : 0 < 2 * L := by positivity
  rw [HilbertBasis.repr_apply_apply, UnitAddTorus.coe_mFourierBasis, MeasureTheory.L2.inner_def]
  have hae : (fun t => inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) t)
      (((memLp_torus_indicator_tau b hL τ hf).toLp _) t)) =ᵐ[torusMeasureND 3]
      fun t => (boxSetND b3 L).indicator
        (fun z => conj (tauMode3D b L τ n z) * f z) (torusToBoxND b (2 * L) t) := by
    filter_upwards [UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n,
      (memLp_torus_indicator_tau b hL τ hf).coeFn_toLp] with t hm h1
    rw [hm, h1, RCLike.inner_apply']
    set x := torusToBoxND b (2 * L) t
    by_cases hxm : x ∈ boxSetND b3 L
    · rw [Set.indicator_of_mem hxm, Set.indicator_of_mem hxm,
        tauMode3D_torusToBoxND b hL τ n t, map_mul]
      change conj (UnitAddTorus.mFourier n t) * (conj (tauPhase3D b τ x) * f x) =
        (conj (tauPhase3D b τ x) * conj (UnitAddTorus.mFourier n t)) * f x
      ring
    · simp [hxm]
  change ∫ t, inner ℂ ((UnitAddTorus.mFourierLp (d := Fin 3) 2 n) t)
      (((memLp_torus_indicator_tau b hL τ hf).toLp _) t) ∂(torusMeasureND 3) = _
  rw [integral_congr_ae hae]
  have hmeas_ind : AEStronglyMeasurable
      ((boxSetND b3 L).indicator (fun z : R3 => conj (tauMode3D b L τ n z) * f z))
      (volume.restrict (boxSetND b (2 * L))) :=
    (((Complex.continuous_conj.comp (contDiff_tauMode3D b L τ n).continuous).mul
      hf).measurable.indicator (measurableSet_boxSetND b3 L)).aestronglyMeasurable
  rw [integral_torusToBoxND b h2L hmeas_ind, integral_indicator (measurableSet_boxSetND b3 L),
    Measure.restrict_restrict (measurableSet_boxSetND b3 L),
    Set.inter_eq_left.mpr (boxSetND_b3_subset_any_2L b hL), Complex.real_smul,
    Complex.ofReal_inv]

/-- Exact identity between `tauPhase3D`-shifted torus Fourier coefficients and the continuous
Euclidean Fourier transform `𝓕 f ((2π)⁻¹ • κ_{n,τ})`. -/
private lemma repr_torus_indicator_tau_eq_fourier (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {f : R3 → ℂ} (hf : Continuous f)
    (hf_z : ∀ x, x ∉ boxSetND b3 L → f x = 0) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_tau b hL τ hf).toLp _) n =
      (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 f ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n) := by
  rw [repr_torus_indicator_tau_eq_box b hL τ hf n]
  congr 1
  rw [Real.fourier_eq', ← integral_indicator (measurableSet_boxSetND b3 L)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ boxSetND b3 L
  · dsimp only
    rw [Set.indicator_of_mem hx, tauMode3D_eq_exp_inner, ← Complex.exp_conj, map_mul,
      Complex.conj_I, Complex.conj_ofReal, smul_eq_mul]
    congr 2
    rw [real_inner_smul_right, real_inner_comm x (tauFreqVec3D b L τ n)]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hpi]
  · dsimp only
    rw [Set.indicator_of_notMem hx, hf_z x hx, smul_zero]

/-- Exact derivative multiplier on `tauPhase3D`-shifted torus Fourier coefficients for `C¹`
functions vanishing on `∂(boxSetND b3 L)`. -/
private lemma repr_torus_indicator_tau_dirDeriv_eq (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) {φ : R3 → ℂ} (hφ : ContDiff ℝ 1 φ)
    (hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0)
    (j : Fin 3) (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        ((memLp_torus_indicator_tau b hL τ
          (show Continuous (dirDeriv b j φ) from
            (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
              (hφ.continuous_fderiv one_ne_zero))).toLp _) n =
      (Complex.I * (tauFreq3D L τ n j : ℂ)) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          ((memLp_torus_indicator_tau b hL τ hφ.continuous).toLp _) n := by
  have hdφ_c : Continuous (dirDeriv b j φ) :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  rw [repr_torus_indicator_tau_eq_box b hL τ hdφ_c n,
    repr_torus_indicator_tau_eq_box b hL τ hφ.continuous n]
  have hmode_c1 : ContDiff ℝ 1 (fun z => conj (tauMode3D b L τ n z)) :=
    Complex.conjCLE.contDiff.comp ((contDiff_tauMode3D b L τ n).of_le (by simp))
  have hibp := box_ibp_C1_vec_3D hL (b j) hmode_c1 hφ hφ_bdry
  have hd_mode : ∀ x : R3,
      fderiv ℝ (fun z => conj (tauMode3D b L τ n z)) x (b j) =
        -(Complex.I * (tauFreq3D L τ n j : ℂ)) * conj (tauMode3D b L τ n x) := fun x => by
    change dirDeriv b j (fun z => conj (tauMode3D b L τ n z)) x = _
    rw [dirDeriv_conj_eq b j ((contDiff_tauMode3D b L τ n).of_le (by simp)) x,
      dirDeriv_tauMode3D b L τ n j x, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  change (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
      ∫ x in boxSetND b3 L, conj (tauMode3D b L τ n x) * fderiv ℝ φ x (b j) = _
  rw [hibp]
  have hcongr : ∫ x in boxSetND b3 L,
        fderiv ℝ (fun z => conj (tauMode3D b L τ n z)) x (b j) * φ x =
      -(Complex.I * (tauFreq3D L τ n j : ℂ)) *
        ∫ x in boxSetND b3 L, conj (tauMode3D b L τ n x) * φ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hd_mode x]; ring
  rw [hcongr]; ring

/-- Finite-Fourier `τ`-shifted CGO remainder `ψ_F(x) = ∑_{n ∈ F} c_n e^{i ⟨κ_{n,τ}, x⟩}`. -/
noncomputable def tauFinRem3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : Fin 3 → ℝ)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x : R3) : ℂ :=
  ∑ n ∈ F, c n * tauMode3D b L τ n x

/-- Finite-Fourier `τ`-shifted CGO wave `v_F(x) = e^{i ζ·x} (1 + ψ_F(x))`. -/
noncomputable def tauFinWave3D (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (x : R3) : ℂ :=
  cgoPlaneWaveND (rotCgoVec3D ξ s θ σ) x * (1 + tauFinRem3D (rotFrame3D ξ θ) L τ F c x)

theorem contDiff_tauFinRem3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : Fin 3 → ℝ)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (tauFinRem3D b L τ F c) :=
  ContDiff.sum fun n _ => contDiff_const.mul (contDiff_tauMode3D b L τ n)

theorem contDiff_tauFinWave3D (ξ : R3) (s θ σ L : ℝ) (τ : Fin 3 → ℝ)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    ContDiff ℝ 2 (tauFinWave3D ξ s θ σ L τ F c) :=
  (contDiff_cgoPlaneWaveND (rotCgoVec3D ξ s θ σ)).mul
    (contDiff_const.add ((contDiff_tauFinRem3D (rotFrame3D ξ θ) L τ F c).of_le (by simp)))

theorem dirDeriv_tauFinRem3D (b : OrthonormalBasis (Fin 3) ℝ R3) (L : ℝ) (τ : Fin 3 → ℝ)
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) (j : Fin 3) (x : R3) :
    dirDeriv b j (tauFinRem3D b L τ F c) x =
      ∑ n ∈ F, (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) * tauMode3D b L τ n x := by
  have hfd : HasFDerivAt (tauFinRem3D b L τ F c)
      (∑ n ∈ F, fderiv ℝ (fun z => c n * tauMode3D b L τ n z) x) x := by
    have hsum : tauFinRem3D b L τ F c = ∑ n ∈ F, fun z => c n * tauMode3D b L τ n z := by
      funext z; simp [tauFinRem3D]
    rw [hsum]
    exact HasFDerivAt.sum fun n _ =>
      ((contDiff_const.mul (contDiff_tauMode3D b L τ n)).differentiable (by simp) x).hasFDerivAt
  unfold dirDeriv
  rw [hfd.fderiv, sum_apply]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h1 := dirDeriv_const_mul b j (c n) ((contDiff_tauMode3D b L τ n).differentiable (by simp) x)
  unfold dirDeriv at h1
  have h2 := dirDeriv_tauMode3D b L τ n j x
  unfold dirDeriv at h2
  rw [h1, h2]; ring

/-- Exact Fourier coordinates of a finite `mFourierBasis` linear combination. -/
private lemma repr_finset_sum_mFourier_ht (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ)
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
private lemma repr_finset_sum_mFourierLp_ht (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ)
    (n : Fin 3 → ℤ) :
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
        (∑ m ∈ F, a m • UnitAddTorus.mFourierLp (d := Fin 3) 2 m) n =
      if n ∈ F then a n else 0 := by
  have heq : (∑ m ∈ F, a m • UnitAddTorus.mFourierLp (d := Fin 3) 2 m) =
      ∑ m ∈ F, a m • UnitAddTorus.mFourierBasis (d := Fin 3) m :=
    Finset.sum_congr rfl fun m _ => by rw [UnitAddTorus.coe_mFourierBasis]
  rw [heq]; exact repr_finset_sum_mFourier_ht F a n

/-- Almost-everywhere evaluation of a finite `mFourierLp` sum in terms of `tauMode3D`. -/
private lemma ae_finset_sum_mFourier_tauMode (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) (F : Finset (Fin 3 → ℤ)) (a : (Fin 3 → ℤ) → ℂ) :
    ((∑ n ∈ F, a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2TorusND 3) :
        UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        ∑ n ∈ F, a n * tauMode3D b L τ n (torusToBoxND b (2 * L) t) := by
  have hsum_ae : ∀ (S : Finset (Fin 3 → ℤ)) (g : (Fin 3 → ℤ) → L2TorusND 3),
      ((∑ n ∈ S, g n : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => ∑ n ∈ S, (g n : UnitAddTorus (Fin 3) → ℂ) t := fun S g => by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with t ht
      exact ht
    | @insert m s hm ih =>
      rw [Finset.sum_insert hm]
      filter_upwards [Lp.coeFn_add (g m) (∑ n ∈ s, g n), ih] with t hadd hih
      rw [hadd, Pi.add_apply, hih, Finset.sum_insert hm]
  have hterm_ae : ∀ n : Fin 3 → ℤ,
      ((a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n : L2TorusND 3) :
          UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          (a n * tauMode3D b L τ n (torusToBoxND b (2 * L) t)) := fun n => by
    filter_upwards [Lp.coeFn_smul (a n) (UnitAddTorus.mFourierLp (d := Fin 3) 2 n),
      UnitAddTorus.coeFn_mFourierLp (d := Fin 3) 2 n] with t h1 h2
    rw [h1, Pi.smul_apply, smul_eq_mul, h2, tauMode3D_torusToBoxND b hL τ n t]
    have hmul : conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        tauPhase3D b τ (torusToBoxND b (2 * L) t) = 1 := by
      rw [mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, norm_tauPhase3D]; norm_num
    linear_combination (a n * UnitAddTorus.mFourier n t) * hmul.symm
  have hall := (ae_ball_iff F.countable_toSet).mpr fun n _ => hterm_ae n
  filter_upwards [hsum_ae F (fun n => a n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n), hall]
    with t hs ha
  rw [hs, Finset.sum_congr rfl ha, ← Finset.mul_sum]

/-- Finite partial sum of squared coordinates in `l2Zd 3` is bounded by `‖w‖²`. -/
private lemma sum_sq_le_norm_sq_l2Zd_ht (F : Finset (Fin 3 → ℤ)) (w : l2Zd 3) :
    ∑ n ∈ F, ‖w n‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  have hsq : ‖w‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖w n‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
    simpa using h
  have hs_s : Summable fun n : Fin 3 → ℤ => ‖w n‖ ^ 2 := by
    simpa using w.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  rw [hsq]
  exact hs_s.sum_le_tsum F (fun _ _ => sq_nonneg _)

/-- Comparison of a nonnegative box integral on `boxSetND b3 L` with the `2 L`-torus integral
in ANY orthonormal frame `b`. -/
theorem setIntegral_boxSetND_b3_le_torus_any (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f) (hnn : ∀ x, 0 ≤ f x) :
    ∫ x in boxSetND b3 L, f x ≤
      (2 * L) ^ 3 * ∫ t, f (torusToBoxND b (2 * L) t) ∂(torusMeasureND 3) := by
  have h2L : 0 < 2 * L := by positivity
  have h1 : ∫ x in boxSetND b3 L, f x ≤ ∫ x in boxSetND b (2 * L), f x :=
    setIntegral_mono_set (integrableOn_boxSetND_real_of_continuous b (2 * L) hf)
      (Eventually.of_forall hnn)
      (Eventually.of_forall fun _ hx => boxSetND_b3_subset_any_2L b hL hx)
  have h2 : ∫ t, f (torusToBoxND b (2 * L) t) ∂(torusMeasureND 3) =
      ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b (2 * L), f x := by
    have h := integral_torusToBoxND b h2L hf.aestronglyMeasurable
    simpa [smul_eq_mul] using h
  rw [h2, ← mul_assoc, mul_inv_cancel₀ (by positivity : (2 * L) ^ 3 ≠ 0), one_mul]
  exact h1

/-- Exact `L²(Q_L)` bound for `tauFinRem3D` via Parseval on `L2TorusND 3`. -/
theorem integral_norm_sq_tauFinRem3D_box_le (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    ∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F c x‖ ^ 2 ≤
      (2 * L) ^ 3 * ∑ n ∈ F, ‖c n‖ ^ 2 := by
  have hle : ∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F c x‖ ^ 2 ≤
      (2 * L) ^ 3 * ∫ t, ‖tauFinRem3D b L τ F c (torusToBoxND b (2 * L) t)‖ ^ 2
        ∂(torusMeasureND 3) :=
    setIntegral_boxSetND_b3_le_torus_any b hL
      ((contDiff_tauFinRem3D b L τ F c).continuous.norm.pow 2) (fun _ => sq_nonneg _)
  let gLp : L2TorusND 3 := ∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
  have hae : (fun t => ‖tauFinRem3D b L τ F c (torusToBoxND b (2 * L) t)‖ ^ 2) =ᵐ[
      torusMeasureND 3] fun t => ‖(gLp : UnitAddTorus (Fin 3) → ℂ) t‖ ^ 2 := by
    filter_upwards [ae_finset_sum_mFourier_tauMode b hL τ F c] with t ht
    rw [ht, norm_mul, RCLike.norm_conj, norm_tauPhase3D, one_mul]; rfl
  have hnorm_eq : ‖gLp‖ ^ 2 =
      ∫ t, ‖(gLp : UnitAddTorus (Fin 3) → ℂ) t‖ ^ 2 ∂(torusMeasureND 3) := by
    have h1 : ‖gLp‖ ^ 2 = RCLike.re (inner ℂ gLp gLp) :=
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) gLp
    rw [h1, MeasureTheory.L2.inner_def]
    have hint : Integrable (fun t => inner ℂ (gLp t) (gLp t)) (torusMeasureND 3) :=
      L2.integrable_inner (𝕜 := ℂ) gLp gLp
    rw [← integral_re hint]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    exact (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (gLp t)).symm
  have hparseval : ‖gLp‖ ^ 2 = ∑ n ∈ F, ‖c n‖ ^ 2 := by
    rw [← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map gLp]
    have hsq : ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr gLp‖ ^ 2 =
        ∑' n : Fin 3 → ℤ, ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr gLp n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
        ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr gLp)
      simpa using h
    rw [hsq]
    have hterm : ∀ n : Fin 3 → ℤ,
        ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr gLp n‖ ^ 2 =
          if n ∈ F then ‖c n‖ ^ 2 else 0 := fun n => by
      rw [repr_finset_sum_mFourierLp_ht F c n]
      by_cases hn : n ∈ F <;> simp [hn]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := F) fun n hn => by simp [hn]]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  rw [integral_congr_ae hae, ← hnorm_eq, hparseval] at hle
  exact hle

/-- Exact `L²(Q_L)` gradient bound for `tauFinRem3D` via Parseval on `L2TorusND 3`. -/
theorem integral_norm_sq_dirDeriv_tauFinRem3D_box_le (b : OrthonormalBasis (Fin 3) ℝ R3) {L : ℝ}
    (hL : 0 < L) (τ : Fin 3 → ℝ) (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ) :
    ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b j (tauFinRem3D b L τ F c) x‖ ^ 2 ≤
      (2 * L) ^ 3 * ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2 := by
  have hint_j : ∀ j : Fin 3, IntegrableOn
      (fun x => ‖dirDeriv b j (tauFinRem3D b L τ F c) x‖ ^ 2) (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_real_of_continuous b3 L
      ((((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (((contDiff_tauFinRem3D b L τ F c).of_le (by simp)).continuous_fderiv one_ne_zero)
        ).norm).pow 2)
  rw [integral_finsetSum _ (fun j _ => hint_j j)]
  have hj_le : ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, ‖dirDeriv b j (tauFinRem3D b L τ F c) x‖ ^ 2 ≤
        (2 * L) ^ 3 * ∑ n ∈ F, (tauFreq3D L τ n j) ^ 2 * ‖c n‖ ^ 2 := fun j => by
    have heq : ∀ x, dirDeriv b j (tauFinRem3D b L τ F c) x =
        tauFinRem3D b L τ F (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) * c n) x := fun x =>
      dirDeriv_tauFinRem3D b L τ F c j x
    simp_rw [heq]
    refine (integral_norm_sq_tauFinRem3D_box_le b hL τ F _).trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  calc ∑ j : Fin 3, ∫ x in boxSetND b3 L, ‖dirDeriv b j (tauFinRem3D b L τ F c) x‖ ^ 2
      ≤ ∑ j : Fin 3, (2 * L) ^ 3 * ∑ n ∈ F, (tauFreq3D L τ n j) ^ 2 * ‖c n‖ ^ 2 :=
        Finset.sum_le_sum fun j _ => hj_le j
    _ = (2 * L) ^ 3 * ∑ n ∈ F, (∑ j : Fin 3, (tauFreq3D L τ n j) ^ 2) * ‖c n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
    _ = (2 * L) ^ 3 * ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun n _ => by rw [norm_sq_tauFreqVec3D]

/-- **`F`-Independent `H¹(Q_L)` Gradient Norm Bound for `u_F = (√γ)⁻¹ v_F`:**
controls `h1GradNormSqC L (embH1C L hL u_F hu)` purely from `∑_{n ∈ F} ω_n² ‖c_n‖² ≤ B_w²`
(independent of `F`, `θ`, `τ`, and the truncation tolerance `ε_lift`), preventing circularity
in the weak-`H¹` DtN Alessandrini passage. -/
theorem tau_fin_wave_h1_grad_bound_3D (ξ : R3) {L s c_min C_max M₁ B_w : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hc_min : 0 < c_min) (_hM₁ : 0 ≤ M₁) (_hBw : 0 ≤ B_w)
    (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hγ_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁)
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hc_w : ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2) :
    let v := tauFinWave3D ξ s θ σ L τ F c
    let u := fun x => (realCondSqrt γ x)⁻¹ * v x
    have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
    have hu : ContDiff ℝ 1 u :=
      (contDiff_inv_realCondSqrt_C1 hγ hγ_pos).mul
        ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))
    let β := cgoBetaND ξ s
    let ρ_sq := (2 * L / (Real.pi * β)) * B_w ^ 2
    let G_sq := (32 * L * β / Real.pi) * B_w ^ 2
    h1GradNormSqC L (embH1C L hL u hu) ≤
      ((3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + ρ_sq)) +
        (2 / c_min) * (2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq))) *
        Real.exp (Real.sqrt 3 * L * β) := by
  intro v u hγ_pos hu β ρ_sq G_sq
  set b := rotFrame3D ξ θ
  set ζ := rotCgoVec3D ξ s θ σ
  set ψ := tauFinRem3D b L τ F c
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ ρ_sq := by
    calc ∑ n ∈ F, ‖c n‖ ^ 2
        = ∑ n ∈ F, ((htWeight3D ξ s θ σ L τ n)⁻¹) ^ 2 *
            ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ => by
            have hne := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
            field_simp [hne]
      _ ≤ ∑ n ∈ F, (2 * L / (Real.pi * β)) * ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have h1 := inv_htWeight3D_le ξ hs hL θ hσ hτ n
          calc ((htWeight3D ξ s θ σ L τ n)⁻¹) ^ 2
              ≤ (Real.sqrt (2 * L / (Real.pi * β))) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr (htWeight3D_pos ξ hs hL θ hσ hτ n).le) h1 2
            _ = 2 * L / (Real.pi * β) := Real.sq_sqrt (by positivity)
      _ = (2 * L / (Real.pi * β)) * ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ρ_sq := mul_le_mul_of_nonneg_left hc_w (by positivity)
  have hgrad_sum : ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2 ≤ G_sq := by
    calc ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2
        = ∑ n ∈ F, (‖tauFreqVec3D b L τ n‖ / htWeight3D ξ s θ σ L τ n) ^ 2 *
            ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ => by
            have hne := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
            field_simp [hne]
      _ ≤ ∑ n ∈ F, (32 * L * β / Real.pi) * ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have h1 := norm_tauFreq_div_htWeight3D_le ξ hs hL hs_xi hs_L θ hσ hτ n
          calc _ ≤ (Real.sqrt (32 * L * β / Real.pi)) ^ 2 :=
                pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (htWeight3D_pos ξ hs hL θ hσ hτ n).le)
                  h1 2
            _ = 32 * L * β / Real.pi := Real.sq_sqrt (by positivity)
      _ = (32 * L * β / Real.pi) * ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ G_sq := mul_le_mul_of_nonneg_left hc_w (by positivity)
  have hsq2 : ∀ a x : ℝ, (a + x) ^ 2 ≤ 2 * (a ^ 2 + x ^ 2) := fun a x => by
    nlinarith [sq_nonneg (a - x)]
  have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus_any b hL
      (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [Measure.real] using h1
  have hrem_L2 : ∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2 ≤ (2 * L) ^ 3 * ρ_sq :=
    (integral_norm_sq_tauFinRem3D_box_le b hL τ F c).trans
      (mul_le_mul_of_nonneg_left hc_sum (by positivity))
  have hdrem_L2 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2 ≤
      (2 * L) ^ 3 * G_sq :=
    (integral_norm_sq_dirDeriv_tauFinRem3D_box_le b hL τ F c).trans
      (mul_le_mul_of_nonneg_left hgrad_sum (by positivity))
  have hexp_sq : ∀ x ∈ boxSetND b3 L,
      ‖cgoPlaneWaveND ζ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) := fun x hx => by
    have h1 := norm_cgoPlaneWaveND_rotCgoVec3D_le ξ hs hL θ hσ hx
    calc ‖cgoPlaneWaveND ζ x‖ ^ 2
        ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hv_L2 : ∫ x in boxSetND b3 L, ‖v x‖ ^ 2 ≤
      2 * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (1 + ρ_sq) := by
    have hpt : ∀ x ∈ boxSetND b3 L,
        ‖v x‖ ^ 2 ≤ 2 * Real.exp (Real.sqrt 3 * L * β) * (1 + ‖ψ x‖ ^ 2) := fun x hx => by
      dsimp only [v, tauFinWave3D]
      rw [norm_mul, mul_pow]
      have h1ψ : ‖1 + ψ x‖ ^ 2 ≤ 2 * (1 + ‖ψ x‖ ^ 2) := by
        have h1 := norm_add_le (1 : ℂ) (ψ x); rw [norm_one] at h1
        simpa [one_pow] using (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hsq2 1 _)
      calc _ ≤ Real.exp (Real.sqrt 3 * L * β) * (2 * (1 + ‖ψ x‖ ^ 2)) :=
            mul_le_mul (hexp_sq x hx) h1ψ (sq_nonneg _) (Real.exp_nonneg _)
        _ = _ := by ring
    have hi1 : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L continuous_const
    have hi2 : IntegrableOn (fun x : R3 => ‖ψ x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        ((contDiff_tauFinRem3D b L τ F c).continuous.norm.pow 2)
    have hi_v : IntegrableOn (fun x : R3 => ‖v x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        ((contDiff_tauFinWave3D ξ s θ σ L τ F c).continuous.norm.pow 2)
    have hi12 : IntegrableOn (fun x : R3 => 2 * Real.exp (Real.sqrt 3 * L * β) * (1 + ‖ψ x‖ ^ 2))
        (boxSetND b3 L) volume := (hi1.add hi2).const_mul _
    calc ∫ x in boxSetND b3 L, ‖v x‖ ^ 2
        ≤ ∫ x in boxSetND b3 L, 2 * Real.exp (Real.sqrt 3 * L * β) * (1 + ‖ψ x‖ ^ 2) :=
          setIntegral_mono_on hi_v hi12 (measurableSet_boxSetND b3 L) hpt
      _ = 2 * Real.exp (Real.sqrt 3 * L * β) *
            ((∫ _x in boxSetND b3 L, (1 : ℝ)) + ∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ 2 * Real.exp (Real.sqrt 3 * L * β) * ((2 * L) ^ 3 + (2 * L) ^ 3 * ρ_sq) :=
          mul_le_mul_of_nonneg_left (add_le_add hvol hrem_L2) (by positivity)
      _ = _ := by ring
  have hdv_L2 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
      2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq) * Real.exp (Real.sqrt 3 * L * β) := by
    have hrot : ∀ x : R3, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 =
        ∑ j : Fin 3, ‖dirDeriv b j v x‖ ^ 2 := fun x =>
      sum_sq_norm_clm_orthonormal b3 b (fderiv ℝ v x)
    have hpt : ∀ x ∈ boxSetND b3 L,
        ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2 ≤
          2 * Real.exp (Real.sqrt 3 * L * β) *
            (12 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) :=
        fun x hx => by
      rw [hrot x]
      have hterm : ∀ j : Fin 3,
          ‖dirDeriv b j v x‖ ^ 2 ≤
            2 * Real.exp (Real.sqrt 3 * L * β) *
              (4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ‖dirDeriv b j ψ x‖ ^ 2) := fun j => by
        have hdvj : dirDeriv b j v x =
            cgoPlaneWaveND ζ x *
              (Complex.I * evalRND ζ (b j) * (1 + ψ x) + dirDeriv b j ψ x) := by
          change dirDeriv b j (fun z => cgoPlaneWaveND ζ z * (1 + ψ z)) x = _
          rw [dirDeriv_mul b j ((contDiff_cgoPlaneWaveND ζ).differentiable (by norm_num) x)
            ((contDiff_const.add (contDiff_tauFinRem3D b L τ F c)).differentiable (by simp) x),
            dirDeriv_cgoPlaneWaveND b j ζ x,
            dirDeriv_add b j (differentiableAt_const (1 : ℂ))
              ((contDiff_tauFinRem3D b L τ F c).differentiable (by simp) x),
            show dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 by
              unfold dirDeriv; rw [fderiv_const_apply]; rfl,
            zero_add]
          ring
        rw [hdvj, norm_mul, mul_pow]
        have hz_bd : ‖Complex.I * evalRND ζ (b j)‖ ^ 2 ≤ 2 * β ^ 2 := by
          rw [norm_mul, Complex.norm_I, one_mul]
          have h1 := norm_evalRND_rotCgoVec3D_le ξ hs θ hσ (b j) (b.orthonormal.1 j)
          calc ‖evalRND ζ (b j)‖ ^ 2
              ≤ (Real.sqrt 2 * β) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = 2 * β ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        have h1ψ : ‖1 + ψ x‖ ^ 2 ≤ 2 * (1 + ‖ψ x‖ ^ 2) := by
          have h1 := norm_add_le (1 : ℂ) (ψ x); rw [norm_one] at h1
          simpa [one_pow] using (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hsq2 1 _)
        have hsum_sq : ‖Complex.I * evalRND ζ (b j) * (1 + ψ x) + dirDeriv b j ψ x‖ ^ 2 ≤
            2 * (4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ‖dirDeriv b j ψ x‖ ^ 2) := by
          have htri := norm_add_le (Complex.I * evalRND ζ (b j) * (1 + ψ x)) (dirDeriv b j ψ x)
          have h2 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq2 _ _)
          have hm : ‖Complex.I * evalRND ζ (b j) * (1 + ψ x)‖ ^ 2 ≤
              4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) := by
            rw [norm_mul, mul_pow]
            calc ‖Complex.I * evalRND ζ (b j)‖ ^ 2 * ‖1 + ψ x‖ ^ 2
                ≤ (2 * β ^ 2) * (2 * (1 + ‖ψ x‖ ^ 2)) :=
                  mul_le_mul hz_bd h1ψ (sq_nonneg _) (by positivity)
              _ = 4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) := by ring
          linarith
        calc ‖cgoPlaneWaveND ζ x‖ ^ 2 *
              ‖Complex.I * evalRND ζ (b j) * (1 + ψ x) + dirDeriv b j ψ x‖ ^ 2
            ≤ Real.exp (Real.sqrt 3 * L * β) *
                (2 * (4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ‖dirDeriv b j ψ x‖ ^ 2)) :=
              mul_le_mul (hexp_sq x hx) hsum_sq (sq_nonneg _) (Real.exp_nonneg _)
          _ = _ := by ring
      calc ∑ j : Fin 3, ‖dirDeriv b j v x‖ ^ 2
          ≤ ∑ j : Fin 3, 2 * Real.exp (Real.sqrt 3 * L * β) *
              (4 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ‖dirDeriv b j ψ x‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = 2 * Real.exp (Real.sqrt 3 * L * β) *
              (12 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul]; ring
    have hi_lhs : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
        (((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
          (((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num)).continuous_fderiv
            one_ne_zero)).norm).pow 2)
    have hi_one : IntegrableOn (fun _ : R3 => (1 : ℝ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L continuous_const
    have hi_psi : IntegrableOn (fun x => ‖ψ x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        ((contDiff_tauFinRem3D b L τ F c).continuous.norm.pow 2)
    have hi_dpsi : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        (continuous_finsetSum Finset.univ fun j _ =>
          (((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            (((contDiff_tauFinRem3D b L τ F c).of_le (by simp)).continuous_fderiv
              one_ne_zero)).norm).pow 2)
    have hi_12 : IntegrableOn (fun x => 12 * β ^ 2 * (1 + ‖ψ x‖ ^ 2))
        (boxSetND b3 L) volume := (hi_one.add hi_psi).const_mul (12 * β ^ 2)
    have hi_rhs : IntegrableOn (fun x => 2 * Real.exp (Real.sqrt 3 * L * β) *
        (12 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2))
        (boxSetND b3 L) volume :=
      (hi_12.add hi_dpsi).const_mul _
    calc ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2
        ≤ ∫ x in boxSetND b3 L, 2 * Real.exp (Real.sqrt 3 * L * β) *
            (12 * β ^ 2 * (1 + ‖ψ x‖ ^ 2) + ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) :=
          setIntegral_mono_on hi_lhs hi_rhs (measurableSet_boxSetND b3 L) hpt
      _ = 2 * Real.exp (Real.sqrt 3 * L * β) *
            (12 * β ^ 2 * ((∫ _x in boxSetND b3 L, (1 : ℝ)) + ∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2) +
              ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b j ψ x‖ ^ 2) := by
          rw [integral_const_mul, integral_add hi_12 hi_dpsi,
            integral_const_mul, integral_add hi_one hi_psi]
      _ ≤ 2 * Real.exp (Real.sqrt 3 * L * β) *
            (12 * β ^ 2 * ((2 * L) ^ 3 + (2 * L) ^ 3 * ρ_sq) + (2 * L) ^ 3 * G_sq) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hdrem_L2) (by positivity)
          exact mul_le_mul_of_nonneg_left (add_le_add hvol hrem_L2) (by positivity)
      _ = _ := by ring
  have hgrad_eq : h1GradNormSqC L (embH1C L hL u hu) =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 := by
    have hur : ContDiff ℝ 1 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hu
    have hui : ContDiff ℝ 1 (fun x => (u x).im) := Complex.imCLM.contDiff.comp hu
    have hb3_eq : ∀ j : Fin 3, b3 j = EuclideanSpace.single j (1 : ℝ) := fun j => by
      ext k; simp [b3, EuclideanSpace.basisFun_apply]
    have hre_d : ∀ j x, gradVec (fun z => (u z).re) x j = (dirDeriv b3 j u x).re := fun j x => by
      unfold gradVec dirDeriv
      have h := Complex.reCLM.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
      change (fderiv ℝ (Complex.reCLM ∘ u) x) (EuclideanSpace.single j 1) = _
      rw [h.fderiv, ← hb3_eq j]; rfl
    have him_d : ∀ j x, gradVec (fun z => (u z).im) x j = (dirDeriv b3 j u x).im := fun j x => by
      unfold gradVec dirDeriv
      have h := Complex.imCLM.hasFDerivAt.comp x (hu.differentiable one_ne_zero x).hasFDerivAt
      change (fderiv ℝ (Complex.imCLM ∘ u) x) (EuclideanSpace.single j 1) = _
      rw [h.fderiv, ← hb3_eq j]; rfl
    change h1GradNormSq L (embH1 L hL (fun x => (u x).re) hur) +
        h1GradNormSq L (embH1 L hL (fun x => (u x).im) hui) = _
    have hi_gr : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (u z).re) x j) ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
        (continuous_gradVec_coord_h1 hur j).pow 2)
    have hi_gi : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (u z).im) x j) ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
        (continuous_gradVec_coord_h1 hui j).pow 2)
    rw [h1GradNormSq_embH1, h1GradNormSq_embH1, ← integral_add hi_gr hi_gi]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hre_d j x, him_d j x, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hgrad_eq]
  have hdu_pt : ∀ x ∈ boxSetND b3 L,
      ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2 ≤
        (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := fun x hx => by
    have hterm : ∀ j : Fin 3,
        ‖dirDeriv b3 j u x‖ ^ 2 ≤
          (2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 + (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 :=
        fun j => by
      have hdu := dirDeriv_mul b3 j
        ((contDiff_inv_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x)
        (((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num)).differentiable
          one_ne_zero x)
      have hd_sinv := dirDeriv_inv_realCondSqrt_C1 b3 j hγ hγ_pos x
      have hsinv_sq : ‖(realCondSqrt γ x)⁻¹‖ ^ 2 ≤ c_min⁻¹ := by
        rw [norm_inv, inv_pow]
        have hs2 : c_min ≤ ‖realCondSqrt γ x‖ ^ 2 := by
          unfold realCondSqrt
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hγ_pos x).le]
          exact (hbnd x).1
        exact inv_anti₀ hc_min hs2
      have hds_sq : ‖dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x‖ ^ 2 ≤
          M₁ ^ 2 / (4 * c_min ^ 3) := by
        rw [hd_sinv, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : (fderiv ℝ γ x (b3 j) / (2 * γ x)) ^ 2 ≤ M₁ ^ 2 / (4 * c_min ^ 2) := by
          rw [div_pow, mul_pow]
          have hnum : (fderiv ℝ γ x (b3 j)) ^ 2 ≤ M₁ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ_grad x hx j) 2
          have hden : 4 * c_min ^ 2 ≤ 2 ^ 2 * (γ x) ^ 2 := by
            have := pow_le_pow_left₀ hc_min.le (hbnd x).1 2; linarith
          exact div_le_div₀ (by positivity) hnum (by positivity) hden
        calc _ ≤ (M₁ ^ 2 / (4 * c_min ^ 2)) * c_min⁻¹ :=
              mul_le_mul h1 hsinv_sq (sq_nonneg _) (by positivity)
          _ = M₁ ^ 2 / (4 * c_min ^ 3) := by field_simp [hc_min.ne']
      have htri : ‖dirDeriv b3 j u x‖ ≤
          ‖dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x‖ * ‖v x‖ +
            ‖(realCondSqrt γ x)⁻¹‖ * ‖dirDeriv b3 j v x‖ := by
        dsimp only [u]; rw [hdu]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
      have h2 := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (hsq2 _ _)
      rw [mul_pow, mul_pow] at h2
      have ha : ‖dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x‖ ^ 2 * ‖v x‖ ^ 2 ≤
          (M₁ ^ 2 / (4 * c_min ^ 3)) * ‖v x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hds_sq (sq_nonneg _)
      have hb : ‖(realCondSqrt γ x)⁻¹‖ ^ 2 * ‖dirDeriv b3 j v x‖ ^ 2 ≤
          c_min⁻¹ * ‖dirDeriv b3 j v x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsinv_sq (sq_nonneg _)
      have hring1 : 2 * ((M₁ ^ 2 / (4 * c_min ^ 3)) * ‖v x‖ ^ 2 +
          c_min⁻¹ * ‖dirDeriv b3 j v x‖ ^ 2) =
          (2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 + (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := by
        field_simp [hc_min.ne']; ring
      linarith
    calc ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2
        ≤ ∑ j : Fin 3, ((2 / c_min) * ‖dirDeriv b3 j v x‖ ^ 2 +
            (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
            (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
  have hi_du : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
        (hu.continuous_fderiv one_ne_zero)).norm).pow 2)
  have hi_dv : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
      (((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
        (((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num)).continuous_fderiv
          one_ne_zero)).norm).pow 2)
  have hi_v : IntegrableOn (fun x => ‖v x‖ ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L
      ((contDiff_tauFinWave3D ξ s θ σ L τ F c).continuous.norm.pow 2)
  have hi_rhs : IntegrableOn (fun x => (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
      (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2) (boxSetND b3 L) volume :=
    (hi_dv.const_mul _).add (hi_v.const_mul _)
  calc ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j u x‖ ^ 2
      ≤ ∫ x in boxSetND b3 L, ((2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖v x‖ ^ 2) :=
        setIntegral_mono_on hi_du hi_rhs (measurableSet_boxSetND b3 L) hdu_pt
    _ = (2 / c_min) * (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j v x‖ ^ 2) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (∫ x in boxSetND b3 L, ‖v x‖ ^ 2) := by
        rw [integral_add (hi_dv.const_mul _) (hi_v.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (2 / c_min) * (2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq) *
            Real.exp (Real.sqrt 3 * L * β)) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) *
            (2 * Real.exp (Real.sqrt 3 * L * β) * (2 * L) ^ 3 * (1 + ρ_sq)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdv_L2 (by positivity))
          (mul_le_mul_of_nonneg_left hv_L2 (by positivity))
    _ = _ := by ring

/-- Quadratic upper bound `ω_n² = ‖λ_{n,τ}‖ ≤ 25 β² + 2 ‖κ_{n,τ}‖²`. -/
theorem htWeight3D_sq_le (ξ : R3) {s L : ℝ} (hs : 0 < s) (hs_xi : ‖ξ‖ ≤ s) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    (htWeight3D ξ s θ σ L τ n) ^ 2 ≤
      25 * (cgoBetaND ξ s) ^ 2 + 2 * ‖tauFreqVec3D (rotFrame3D ξ θ) L τ n‖ ^ 2 := by
  set b := rotFrame3D ξ θ
  set k := tauFreqVec3D b L τ n
  set β := cgoBetaND ξ s
  have hβ_ge : s ≤ β := cgoBetaND_ge_self ξ hs.le
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hσ_abs : |σ| = 1 := by
    have h : |σ| ^ 2 = 1 ^ 2 := by rw [sq_abs, hσ, one_pow]
    nlinarith [abs_nonneg σ]
  unfold htWeight3D
  rw [Real.sq_sqrt (norm_nonneg _)]
  have htri : ‖htEig3D ξ s θ σ L τ n‖ ≤
      |(htEig3D ξ s θ σ L τ n).re| + |(htEig3D ξ s θ σ L τ n).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre : (htEig3D ξ s θ σ L τ n).re = ‖k‖ ^ 2 - ⟪ξ, k⟫ + 2 * σ * s * ⟪b 1, k⟫ := by
    unfold htEig3D htSymbol3D
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, b, k]
  have him : (htEig3D ξ s θ σ L τ n).im = 2 * σ * β * ⟪b 2, k⟫ := by
    unfold htEig3D htSymbol3D
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_re, one_mul, zero_add, b, k, β]
  have hξk : |⟪ξ, k⟫| ≤ β * ‖k‖ :=
    (abs_real_inner_le_norm ξ k).trans
      (mul_le_mul_of_nonneg_right (hs_xi.trans hβ_ge) (norm_nonneg k))
  have hb1 : |⟪b 1, k⟫| ≤ ‖k‖ := by
    calc _ ≤ ‖b 1‖ * ‖k‖ := abs_real_inner_le_norm _ _
      _ = ‖k‖ := by rw [b.orthonormal.1 1, one_mul]
  have hb2 : |⟪b 2, k⟫| ≤ ‖k‖ := by
    calc _ ≤ ‖b 2‖ * ‖k‖ := abs_real_inner_le_norm _ _
      _ = ‖k‖ := by rw [b.orthonormal.1 2, one_mul]
  have hre_bd : |(htEig3D ξ s θ σ L τ n).re| ≤ ‖k‖ ^ 2 + 3 * β * ‖k‖ := by
    rw [hre]
    have h1 : |‖k‖ ^ 2 - ⟪ξ, k⟫ + 2 * σ * s * ⟪b 1, k⟫| ≤
        |‖k‖ ^ 2| + |⟪ξ, k⟫| + |2 * σ * s * ⟪b 1, k⟫| := by
      have ha := abs_add_le (‖k‖ ^ 2 - ⟪ξ, k⟫) (2 * σ * s * ⟪b 1, k⟫)
      have hb := abs_sub (‖k‖ ^ 2) ⟪ξ, k⟫
      linarith
    have h2 : |2 * σ * s * ⟪b 1, k⟫| ≤ 2 * β * ‖k‖ := by
      simp only [abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs, abs_of_pos hs, mul_one]
      exact mul_le_mul (by linarith) hb1 (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (sq_nonneg ‖k‖)] at h1
    linarith
  have him_bd : |(htEig3D ξ s θ σ L τ n).im| ≤ 2 * β * ‖k‖ := by
    rw [him]
    simp only [abs_mul, (by norm_num : |(2 : ℝ)| = 2), hσ_abs, abs_of_pos hβ, mul_one]
    exact mul_le_mul_of_nonneg_left hb2 (by positivity)
  nlinarith [sq_nonneg (5 * β - ‖k‖)]

/-- **Bourgain-Weighted Test-Function Element `Φ_ω ∈ l2Zd 3`:**
for any `C²` boundary-vanishing test function `e`, `φ = conj(e^{i ζ·x} √γ e)` embeds into
`l2Zd 3` with weight `ω_n = htWeight3D n` and norm bounded by `C_Φ * ‖embH1 e‖` (`C_Φ` independent
of `e`, `F`, `θ`, `τ`). -/
private lemma ht_test_weighted_exists_3D (ξ : R3) {L s c_min C_max M₁ : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hc_min : 0 < c_min) (hC_max : 0 < C_max) (_hM₁ : 0 ≤ M₁) (hs_xi : ‖ξ‖ ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hγ_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁) :
    ∃ C_Φ : ℝ, 0 ≤ C_Φ ∧
      ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
        let b := rotFrame3D ξ θ
        let ζ := rotCgoVec3D ξ s θ σ
        let hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
        let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
        have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
          ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
            (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
            (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
        let Φ_Lp : L2TorusND 3 := (memLp_torus_indicator_tau b hL τ hφ.continuous).toLp _
        ∃ Φ_ω : l2Zd 3,
          (∀ n : Fin 3 → ℤ, Φ_ω n = (htWeight3D ξ s θ σ L τ n : ℂ) *
            (UnitAddTorus.mFourierBasis (d := Fin 3)).repr Φ_Lp n) ∧
          ‖Φ_ω‖ ≤ C_Φ * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
  set b := rotFrame3D ξ θ
  set ζ := rotCgoVec3D ξ s θ σ
  set β := cgoBetaND ξ s
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  let K_sq : ℝ := ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
    (25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min) + C_max))
  refine ⟨Real.sqrt K_sq, Real.sqrt_nonneg _, fun e he hbe => ?_⟩
  intro b' ζ' hγ_pos' φ hφ Φ_Lp
  have hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [φ, hp], by simp [φ, hn]⟩
  have hdφ_c : ∀ j : Fin 3, Continuous (dirDeriv b j φ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let Φ_j : Fin 3 → L2TorusND 3 := fun j =>
    (memLp_torus_indicator_tau b hL τ (hdφ_c j)).toLp _
  let B := UnitAddTorus.mFourierBasis (d := Fin 3)
  have hrepr_j : ∀ (j : Fin 3) (n : Fin 3 → ℤ),
      B.repr (Φ_j j) n = (Complex.I * (tauFreq3D L τ n j : ℂ)) * B.repr Φ_Lp n := fun j n =>
    repr_torus_indicator_tau_dirDeriv_eq b hL τ hφ hφ_bdry j n
  have hterm_sq : ∀ n : Fin 3 → ℤ,
      ‖(htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n‖ ^ 2 ≤
        25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 + 2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 := fun n => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hw := htWeight3D_sq_le ξ (L := L) hs hs_xi θ hσ τ n
    have hsum_j : ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 =
        ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 := by
      have h1 : ∀ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 =
          (tauFreq3D L τ n j) ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 := fun j => by
        rw [hrepr_j j n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, mul_pow, sq_abs]
      simp_rw [h1, ← Finset.sum_mul, norm_sq_tauFreqVec3D]
    rw [hsum_j]
    calc (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2
        ≤ (25 * β ^ 2 + 2 * ‖tauFreqVec3D b L τ n‖ ^ 2) * ‖B.repr Φ_Lp n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = _ := by ring
  have hs_0 : Summable fun n : Fin 3 → ℤ => ‖B.repr Φ_Lp n‖ ^ 2 := by
    simpa using (B.repr Φ_Lp).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs_j : ∀ j : Fin 3, Summable fun n : Fin 3 → ℤ => ‖B.repr (Φ_j j) n‖ ^ 2 := fun j => by
    simpa using (B.repr (Φ_j j)).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
  have hs_rhs : Summable fun n : Fin 3 → ℤ =>
      25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 + 2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2 :=
    (hs_0.mul_left _).add ((summable_sum fun j _ => hs_j j).mul_left 2)
  have hs_w : Summable fun n : Fin 3 → ℤ => ‖(htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hterm_sq hs_rhs
  have hmem : Memℓp (fun n : Fin 3 → ℤ => (htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simpa using hs_w
  let Φ_ω : l2Zd 3 := ⟨fun n => (htWeight3D ξ s θ σ L τ n : ℂ) * B.repr Φ_Lp n, hmem⟩
  refine ⟨Φ_ω, fun _ => rfl, ?_⟩
  have hnorm_ω_sq : ‖Φ_ω‖ ^ 2 ≤
      25 * β ^ 2 * ‖Φ_Lp‖ ^ 2 + 2 * ∑ j : Fin 3, ‖Φ_j j‖ ^ 2 := by
    have hsq_ω : ‖Φ_ω‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖Φ_ω n‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) Φ_ω
      simpa using h
    have hsq_0 : ‖Φ_Lp‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖B.repr Φ_Lp n‖ ^ 2 := by
      rw [← B.repr.norm_map Φ_Lp]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr Φ_Lp)
      simpa using h
    have hsq_j : ∀ j : Fin 3, ‖Φ_j j‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖B.repr (Φ_j j) n‖ ^ 2 := fun j => by
      rw [← B.repr.norm_map (Φ_j j)]
      have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (B.repr (Φ_j j))
      simpa using h
    rw [hsq_ω, hsq_0]
    simp_rw [hsq_j]
    calc ∑' n : Fin 3 → ℤ, ‖Φ_ω n‖ ^ 2
        ≤ ∑' n : Fin 3 → ℤ, (25 * β ^ 2 * ‖B.repr Φ_Lp n‖ ^ 2 +
            2 * ∑ j : Fin 3, ‖B.repr (Φ_j j) n‖ ^ 2) :=
          hs_w.tsum_le_tsum hterm_sq hs_rhs
      _ = 25 * β ^ 2 * (∑' n, ‖B.repr Φ_Lp n‖ ^ 2) +
            2 * ∑ j : Fin 3, (∑' n, ‖B.repr (Φ_j j) n‖ ^ 2) := by
          rw [Summable.tsum_add (hs_0.mul_left _) ((summable_sum fun j _ => hs_j j).mul_left 2),
            tsum_mul_left, tsum_mul_left, Summable.tsum_finsetSum fun j _ => hs_j j]
  have hnorm_ind_sq : ∀ {f : R3 → ℂ} (hf : Continuous f),
      ‖(memLp_torus_indicator_tau b hL τ hf).toLp _‖ ^ 2 =
        ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b3 L, ‖f x‖ ^ 2 := fun {f} hf => by
    have h1 := inner_l2Torus_tau_box_indicator_both b hL τ hf hf
    have hlhs : inner ℂ ((memLp_torus_indicator_tau b hL τ hf).toLp _)
        ((memLp_torus_indicator_tau b hL τ hf).toLp _) =
        ((‖(memLp_torus_indicator_tau b hL τ hf).toLp _‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
    have hrhs : ∫ x in boxSetND b3 L, conj (f x) * f x =
        ((∫ x in boxSetND b3 L, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
      have hif : IntegrableOn (fun x : R3 => ‖f x‖ ^ 2) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_real_of_continuous b3 L (hf.norm.pow 2)
      have hcomm := (Complex.ofRealCLM.integral_comp_comm hif).symm
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [hcomm]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [Complex.conj_mul', Complex.ofReal_pow]
    rw [hlhs, hrhs, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h1
    exact Complex.ofReal_injective h1
  have hexp_sq : ∀ x ∈ boxSetND b3 L,
      ‖cgoPlaneWaveND ζ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) := fun x hx => by
    have h1 := norm_cgoPlaneWaveND_rotCgoVec3D_le ξ hs hL θ hσ hx
    calc ‖cgoPlaneWaveND ζ x‖ ^ 2
        ≤ (Real.exp ((Real.sqrt 3 / 2) * L * β)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = Real.exp (Real.sqrt 3 * L * β) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hφ_L2 : ‖Φ_Lp‖ ^ 2 ≤
      ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) * C_max *
        h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) := by
    rw [hnorm_ind_sq hφ.continuous, h1ValNormSq_embH1]
    have hpt : ∀ x ∈ boxSetND b3 L,
        ‖φ x‖ ^ 2 ≤ Real.exp (Real.sqrt 3 * L * β) * C_max * (e x) ^ 2 := fun x hx => by
      dsimp only [φ]
      rw [RCLike.norm_conj, norm_mul, norm_mul, mul_pow, mul_pow]
      have hs_sq : ‖realCondSqrt γ x‖ ^ 2 ≤ C_max := by
        unfold realCondSqrt
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.sq_sqrt (hγ_pos x).le]
        exact (hbnd x).2
      have he_sq : ‖(e x : ℂ)‖ ^ 2 = (e x) ^ 2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [he_sq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hexp_sq x hx) hs_sq (sq_nonneg _) (Real.exp_nonneg _)) (sq_nonneg _)
    have hmono := setIntegral_mono_on
      (integrableOn_boxSetND_real_of_continuous b3 L (hφ.continuous.norm.pow 2))
      ((integrableOn_boxSetND_real_of_continuous b3 L (he.continuous.pow 2)).const_mul _)
      (measurableSet_boxSetND b3 L) hpt
    rw [integral_const_mul] at hmono
    calc _ ≤ ((2 * L) ^ 3)⁻¹ * (Real.exp (Real.sqrt 3 * L * β) * C_max *
            ∫ x in boxSetND b3 L, (e x) ^ 2) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  have hdφ_L2 : ∑ j : Fin 3, ‖Φ_j j‖ ^ 2 ≤
      ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
        (3 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min)) *
            h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
          3 * C_max * h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num)))) := by
    have hsum_eq : ∑ j : Fin 3, ‖Φ_j j‖ ^ 2 =
        ((2 * L) ^ 3)⁻¹ * ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2 := by
      have hi_j : ∀ j : Fin 3, IntegrableOn (fun x => ‖dirDeriv b j φ x‖ ^ 2)
          (boxSetND b3 L) volume := fun j =>
        integrableOn_boxSetND_real_of_continuous b3 L ((hdφ_c j).norm.pow 2)
      rw [Finset.sum_congr rfl fun j _ => hnorm_ind_sq (hdφ_c j), ← Finset.mul_sum,
        ← integral_finsetSum Finset.univ (fun j _ => hi_j j)]
      congr 1
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ =>
        sum_sq_norm_clm_orthonormal b b3 (fderiv ℝ φ x)
    rw [hsum_eq, h1ValNormSq_embH1, h1GradNormSq_embH1]
    have hsq3 : ∀ a₁ a₂ a₃ : ℝ, (a₁ + a₂ + a₃) ^ 2 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) :=
      fun a₁ a₂ a₃ => by
        nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₃), sq_nonneg (a₃ - a₁)]
    have hb3_eq : ∀ j : Fin 3, b3 j = EuclideanSpace.single j (1 : ℝ) := fun j => by
      ext k; simp [b3, EuclideanSpace.basisFun_apply]
    have hpt : ∀ x ∈ boxSetND b3 L,
        ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2 ≤
          Real.exp (Real.sqrt 3 * L * β) *
            (3 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min)) * (e x) ^ 2 +
              3 * C_max * ∑ j : Fin 3, (gradVec e x j) ^ 2) := fun x hx => by
      have hterm : ∀ j : Fin 3,
          ‖dirDeriv b3 j φ x‖ ^ 2 ≤
            Real.exp (Real.sqrt 3 * L * β) *
              (3 * (2 * β ^ 2 * C_max + M₁ ^ 2 / (4 * c_min)) * (e x) ^ 2 +
                3 * C_max * (gradVec e x j) ^ 2) := fun j => by
        let Q : R3 → ℂ := fun z => cgoPlaneWaveND ζ z * realCondSqrt γ z * (e z : ℂ)
        have hQ_c1 : ContDiff ℝ 1 Q :=
          (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
            (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
            (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num)))
        have hdj_conj : dirDeriv b3 j φ x = conj (dirDeriv b3 j Q x) :=
          dirDeriv_conj_eq b3 j hQ_c1 x
        rw [hdj_conj, RCLike.norm_conj]
        have hdQ : dirDeriv b3 j Q x =
            cgoPlaneWaveND ζ x *
              (Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
                ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ) +
                realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)) := by
          have heC : DifferentiableAt ℝ (fun z => (e z : ℂ)) x :=
            (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))).differentiable
              one_ne_zero x
          dsimp only [Q]
          rw [dirDeriv_mul b3 j
            ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
              (contDiff_realCondSqrt_C1 hγ hγ_pos)).differentiable one_ne_zero x) heC,
            dirDeriv_mul b3 j
              (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).differentiable one_ne_zero x)
              ((contDiff_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x),
            dirDeriv_cgoPlaneWaveND b3 j ζ x,
            dirDeriv_realCondSqrt_C1 b3 j hγ hγ_pos x,
            dirDeriv_ofReal b3 j (he.of_le (by norm_num))]
          ring
        rw [hdQ, norm_mul, mul_pow]
        have hs_sq : ‖realCondSqrt γ x‖ ^ 2 = γ x := by
          unfold realCondSqrt
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hγ_pos x).le]
        have htri : ‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
              ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ) +
              realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2 ≤
            3 * (2 * β ^ 2 * C_max + M₁ ^ 2 / (4 * c_min)) * (e x) ^ 2 +
              3 * C_max * (gradVec e x j) ^ 2 := by
          have ht1 := norm_add_le
            (Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
              ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ))
            (realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ))
          have ht2 := norm_add_le
            (Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ))
            (((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ))
          have ht3 : ‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ) +
              ((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ) +
              realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2 ≤
            3 * (‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ)‖ ^ 2 +
              ‖((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) * realCondSqrt γ x * (e x : ℂ)‖ ^ 2 +
              ‖realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2).trans (hsq3 _ _ _)
          have hA : ‖Complex.I * evalRND ζ (b3 j) * realCondSqrt γ x * (e x : ℂ)‖ ^ 2 ≤
              2 * β ^ 2 * C_max * (e x) ^ 2 := by
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Real.norm_eq_abs, mul_pow, mul_pow, hs_sq, sq_abs]
            have hz := norm_evalRND_rotCgoVec3D_le ξ hs θ hσ (b3 j) (b3.orthonormal.1 j)
            have hz2 : ‖evalRND ζ (b3 j)‖ ^ 2 ≤ 2 * β ^ 2 := by
              calc _ ≤ (Real.sqrt 2 * β) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz 2
                _ = 2 * β ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hz2 (hbnd x).2 (hγ_pos x).le (by positivity)) (sq_nonneg _)
          have hB : ‖((fderiv ℝ γ x (b3 j) / (2 * γ x) : ℝ) : ℂ) *
                realCondSqrt γ x * (e x : ℂ)‖ ^ 2 ≤
              (M₁ ^ 2 / (4 * c_min)) * (e x) ^ 2 := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
              Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hs_sq]
            have h1 : (fderiv ℝ γ x (b3 j) / (2 * γ x)) ^ 2 * γ x =
                (fderiv ℝ γ x (b3 j)) ^ 2 / (4 * γ x) := by
              field_simp [(hγ_pos x).ne']; ring
            rw [h1]
            have h2 : (fderiv ℝ γ x (b3 j)) ^ 2 / (4 * γ x) ≤ M₁ ^ 2 / (4 * c_min) := by
              refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith [(hbnd x).1])
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hγ_grad x hx j) 2
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
          have hC : ‖realCondSqrt γ x * (fderiv ℝ e x (b3 j) : ℂ)‖ ^ 2 ≤
              C_max * (gradVec e x j) ^ 2 := by
            rw [norm_mul, mul_pow, hs_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            unfold gradVec; rw [← hb3_eq j]
            exact mul_le_mul_of_nonneg_right (hbnd x).2 (sq_nonneg _)
          linarith
        exact mul_le_mul (hexp_sq x hx) htri (sq_nonneg _) (Real.exp_nonneg _)
      calc ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2
          ≤ ∑ j : Fin 3, Real.exp (Real.sqrt 3 * L * β) *
              (3 * (2 * β ^ 2 * C_max + M₁ ^ 2 / (4 * c_min)) * (e x) ^ 2 +
                3 * C_max * (gradVec e x j) ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = _ := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; ring
    have hi_lhs : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j φ x‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
        (((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
          (hφ.continuous_fderiv one_ne_zero)).norm).pow 2)
    have hi_e : IntegrableOn (fun x => (e x) ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (he.continuous.pow 2)
    have hi_ge : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec e x j) ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum Finset.univ fun j _ =>
        (continuous_gradVec_coord_h1 (he.of_le (by norm_num)) j).pow 2)
    let c_e : ℝ := 3 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min))
    have hi_em : IntegrableOn (fun x => c_e * (e x) ^ 2) (boxSetND b3 L) volume :=
      hi_e.const_mul c_e
    have hi_gem : IntegrableOn (fun x => 3 * C_max * ∑ j : Fin 3, (gradVec e x j) ^ 2)
        (boxSetND b3 L) volume := hi_ge.const_mul (3 * C_max)
    have hi_rhs : IntegrableOn (fun x => Real.exp (Real.sqrt 3 * L * β) *
        (c_e * (e x) ^ 2 + 3 * C_max * ∑ j : Fin 3, (gradVec e x j) ^ 2))
        (boxSetND b3 L) volume := (hi_em.add hi_gem).const_mul _
    have hmono := setIntegral_mono_on hi_lhs hi_rhs (measurableSet_boxSetND b3 L) hpt
    rw [integral_const_mul, integral_add hi_em hi_gem,
      integral_const_mul, integral_const_mul] at hmono
    calc _ ≤ ((2 * L) ^ 3)⁻¹ * (Real.exp (Real.sqrt 3 * L * β) *
            (3 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min)) *
                (∫ x in boxSetND b3 L, (e x) ^ 2) +
              3 * C_max * ∫ x in boxSetND b3 L, ∑ j : Fin 3, (gradVec e x j) ^ 2)) :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = _ := by ring
  have hcomb : ‖Φ_ω‖ ^ 2 ≤ K_sq * ‖embH1 L hL e (he.of_le (by norm_num))‖ ^ 2 := by
    rw [h1_norm_sq_eq]
    have h1 := hnorm_ω_sq
    have hv_nn : 0 ≤ h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) := sq_nonneg _
    have hg_nn : 0 ≤ h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num))) := sq_nonneg _
    have hfac : 0 ≤ ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) := by positivity
    have hA_le : 25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min)) ≤
        25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min) + C_max) := by
      linarith
    have hB_le : 6 * C_max ≤
        25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min) + C_max) := by
      have : 0 ≤ 25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min)) := by
        positivity
      linarith
    calc ‖Φ_ω‖ ^ 2
        ≤ 25 * β ^ 2 * (((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) * C_max *
              h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num)))) +
          2 * (((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
            (3 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min)) *
                h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
              3 * C_max * h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num))))) := by
          linarith [mul_le_mul_of_nonneg_left hφ_L2 (by positivity : 0 ≤ 25 * β ^ 2),
            mul_le_mul_of_nonneg_left hdφ_L2 (by norm_num : (0 : ℝ) ≤ 2)]
      _ = ((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β) *
            ((25 * β ^ 2 * C_max + 6 * (6 * β ^ 2 * C_max + 3 * M₁ ^ 2 / (4 * c_min))) *
                h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
              (6 * C_max) * h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num)))) := by ring
      _ ≤ K_sq * (h1ValNormSq L (embH1 L hL e (he.of_le (by norm_num))) +
            h1GradNormSq L (embH1 L hL e (he.of_le (by norm_num)))) := by
          dsimp only [K_sq]
          rw [mul_assoc (((2 * L) ^ 3)⁻¹ * Real.exp (Real.sqrt 3 * L * β))]
          refine mul_le_mul_of_nonneg_left ?_ hfac
          conv_rhs => rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right hA_le hv_nn)
            (mul_le_mul_of_nonneg_right hB_le hg_nn)
  have hrt := Real.sqrt_le_sqrt hcomb
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity : 0 ≤ K_sq),
    Real.sqrt_sq (norm_nonneg _)] at hrt

/-- **Zero-Mollification Exact `C¹` Weak Pairing Split on `boxSetND b3 L`:**
splits `a = a_r + d` (`a_r = mollify3D r a` smooth `C²`, `d = a - a_r` rough `C⁰` small),
integrates ONLY the `ψ` principal part and the smooth part `a_r` by parts (ZERO second
derivatives on `γ`!), leaving the exact `X_{ζ,τ}^{1/2}`-bounded rough perturbation in `d`. -/
private lemma ht_c1_weak_pairing_box_split_3D (ξ : R3) {L s r : ℝ} (hL : 0 < L) (_hr : 0 < r)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) (τ : Fin 3 → ℝ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x)
    (ha_r_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (mollify3D r (b3GradLog γ k)))
    (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) :
    let b := rotFrame3D ξ θ
    let ζ := rotCgoVec3D ξ s θ σ
    let ψ := tauFinRem3D b L τ F c
    let v := tauFinWave3D ξ s θ σ L τ F c
    let u := fun x => (realCondSqrt γ x)⁻¹ * v x
    let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
    let a_r : Fin 3 → R3 → ℝ := fun k => mollify3D r (b3GradLog γ k)
    let d_k : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ k x - a_r k x
    let d_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * d_k k x
    let q_sm : R3 → ℝ := fun x =>
      (∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k)) + ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
    ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
      (∫ x in boxSetND b3 L, conj (φ x) *
          ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x) +
      (∫ x in boxSetND b3 L, conj (φ x) * ((q_sm x : ℂ) * (1 + ψ x))) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((d_b j x : ℂ) * (1 + ψ x))) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (φ x) * ((d_b j x : ℂ) * dirDeriv b j ψ x)) := by
  intro b ζ ψ v u φ a_r d_k d_b q_sm
  let Q : R3 → ℂ := fun x => cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ)
  have hQ_eq : ∀ x, conj (φ x) = Q x := fun x => by simp [φ, Q]
  have hQ_c1 : ContDiff ℝ 1 Q :=
    (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
      (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num)))
  have hφ_c1 : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp hQ_c1
  have hu_c1 : ContDiff ℝ 1 u :=
    (contDiff_inv_realCondSqrt_C1 hγ hγ_pos).mul
      ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))
  have hψ_c2 : ContDiff ℝ 2 ψ := (contDiff_tauFinRem3D b L τ F c).of_le (by simp)
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_c2.of_le (by norm_num)
  have hQ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      Q (boxPoint b3 k (L / 2) y) = 0 ∧ Q (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [Q, hp], by simp [Q, hn]⟩
  let z_j : Fin 3 → ℂ := fun j => Complex.I * evalRND ζ (b j)
  have hz_sum_sq : ∑ j : Fin 3, (z_j j) ^ 2 = 0 := by
    have ⟨he0, he1, he2⟩ := evalRND_rotCgoVec3D_frame ξ s θ σ
    rw [Fin.sum_univ_three]
    dsimp only [z_j]
    rw [he0, he1, he2]
    have hβ2 : (cgoBetaND ξ s) ^ 2 = s ^ 2 + ‖ξ‖ ^ 2 / 4 := by
      unfold cgoBetaND; exact Real.sq_sqrt (by positivity)
    have hβ2C : ((cgoBetaND ξ s : ℂ)) ^ 2 = (s : ℂ) ^ 2 + (‖ξ‖ : ℂ) ^ 2 / 4 := by
      exact_mod_cast hβ2
    have hσC : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
      calc (Complex.I : ℂ) ^ 4 = ((Complex.I : ℂ) ^ 2) ^ 2 := by ring
        _ = 1 := by rw [hI2]; norm_num
    push_cast
    linear_combination ((‖ξ‖ : ℂ) ^ 2 / 4 + (σ : ℂ) ^ 2 * (s : ℂ) ^ 2) * hI2 +
      ((σ : ℂ) ^ 2 * ((cgoBetaND ξ s : ℂ)) ^ 2) * hI4 + (σ : ℂ) ^ 2 * hβ2C +
      ((‖ξ‖ : ℂ) ^ 2 / 4) * hσC
  let a_b : Fin 3 → R3 → ℝ := fun j x => fderiv ℝ γ x (b j) / (2 * γ x)
  let ar_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * a_r k x
  have ha_split : ∀ (j : Fin 3) (x : R3), a_b j x = ar_b j x + d_b j x := fun j x => by
    have hexp : b j = ∑ k : Fin 3, ⟪b3 k, b j⟫ • b3 k := by
      have h := (b3.sum_repr' (b j)).symm
      simpa [b3.repr_apply_apply] using h
    have hab_eq : a_b j x = ∑ k : Fin 3, ⟪b3 k, b j⟫ * b3GradLog γ k x := by
      dsimp only [a_b, b3GradLog]
      conv_lhs => rw [hexp]
      rw [map_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]; ring
    rw [hab_eq]
    dsimp only [ar_b, d_b, d_k]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have ha_sq_eq : ∀ x : R3, ∑ j : Fin 3, (a_b j x) ^ 2 = ∑ k : Fin 3, (b3GradLog γ k x) ^ 2 :=
    fun x => by
      let T : R3 →L[ℝ] ℂ :=
        ((2 * γ x)⁻¹ : ℂ) • (Complex.ofRealCLM.comp (fderiv ℝ γ x))
      have hT := sum_clm_mul_orthonormal b b3 T T
      have hl : ∑ j : Fin 3, T (b j) * T (b j) = ((∑ j : Fin 3, (a_b j x) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [T, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          smul_eq_mul, a_b]
        push_cast; ring
      have hr : ∑ k : Fin 3, T (b3 k) * T (b3 k) =
          ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [T, smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          smul_eq_mul, b3GradLog]
        push_cast; ring
      rw [hl, hr] at hT
      exact Complex.ofReal_injective hT
  have hdiv_ar : ∀ x : R3, ∑ j : Fin 3, fderiv ℝ (ar_b j) x (b j) =
      ∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) := fun x => by
    have hfd_ar : ∀ j : Fin 3, fderiv ℝ (ar_b j) x (b j) =
        ∑ k : Fin 3, ⟪b3 k, b j⟫ * fderiv ℝ (a_r k) x (b j) := fun j => by
      have hsum : ar_b j = ∑ k : Fin 3, fun z => ⟪b3 k, b j⟫ * a_r k z := by
        funext z; simp [ar_b]
      have h1 : HasFDerivAt (ar_b j)
          (∑ k : Fin 3, ⟪b3 k, b j⟫ • fderiv ℝ (a_r k) x) x := by
        rw [hsum]
        exact HasFDerivAt.sum fun k _ =>
          (((ha_r_c2 k).differentiable (by norm_num) x).hasFDerivAt).const_mul _
      rw [h1.fderiv, sum_apply]
      refine Finset.sum_congr rfl fun k _ => by simp
    simp_rw [hfd_ar]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hexp : b3 k = ∑ j : Fin 3, ⟪b3 k, b j⟫ • b j := by
      have h := (b.sum_repr' (b3 k)).symm
      simpa [b.repr_apply_apply, real_inner_comm] using h
    conv_rhs => rw [hexp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  -- Pointwise algebraic identity for γ * ∑_j ∂_{b3 j} u * ∂_{b3 j} e
  have hpt_alg : ∀ x : R3,
      (γ x : ℂ) * ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
        (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
            z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
        (∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x)) +
        ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * (1 + ψ x) * Q x -
        (∑ j : Fin 3, (d_b j x : ℂ) * (1 + ψ x) * dirDeriv b j Q x) -
        (∑ j : Fin 3, (d_b j x : ℂ) * dirDeriv b j ψ x * Q x) := fun x => by
    have hrot : ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
        ∑ j : Fin 3, dirDeriv b j u x * (fderiv ℝ e x (b j) : ℂ) :=
      sum_clm_mul_orthonormal b3 b (fderiv ℝ u x)
        (Complex.ofRealCLM.comp (fderiv ℝ e x))
    rw [hrot, Finset.mul_sum]
    have hterm : ∀ j : Fin 3,
        (γ x : ℂ) * (dirDeriv b j u x * (fderiv ℝ e x (b j) : ℂ)) =
          (dirDeriv b j ψ x * dirDeriv b j Q x +
            z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x) -
          (z_j j) ^ 2 * (1 + ψ x) * Q x -
          (ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x +
          ((a_b j x) ^ 2 : ℝ) * (1 + ψ x) * Q x -
          (d_b j x : ℂ) * (1 + ψ x) * dirDeriv b j Q x -
          (d_b j x : ℂ) * dirDeriv b j ψ x * Q x := fun j => by
      have hdu : dirDeriv b j u x =
          (realCondSqrt γ x)⁻¹ * cgoPlaneWaveND ζ x *
            (dirDeriv b j ψ x + (z_j j - (a_b j x : ℂ)) * (1 + ψ x)) := by
        dsimp only [u, v, tauFinWave3D]
        have hdv : dirDeriv b j (fun z => cgoPlaneWaveND ζ z * (1 + ψ z)) x =
            cgoPlaneWaveND ζ x * (z_j j * (1 + ψ x) + dirDeriv b j ψ x) := by
          rw [dirDeriv_mul b j ((contDiff_cgoPlaneWaveND ζ).differentiable (by norm_num) x)
            ((contDiff_const.add hψ_c1).differentiable one_ne_zero x),
            dirDeriv_cgoPlaneWaveND b j ζ x,
            dirDeriv_add b j (differentiableAt_const (1 : ℂ))
              (hψ_c1.differentiable one_ne_zero x),
            show dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 by
              unfold dirDeriv; rw [fderiv_const_apply]; rfl,
            zero_add]
          dsimp only [z_j]; ring
        rw [dirDeriv_mul b j
          ((contDiff_inv_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x)
          ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul (contDiff_const.add hψ_c1)
            ).differentiable one_ne_zero x),
          dirDeriv_inv_realCondSqrt_C1 b j hγ hγ_pos x, hdv]
        dsimp only [a_b]; ring
      have hdQ : dirDeriv b j Q x =
          cgoPlaneWaveND ζ x * realCondSqrt γ x * (fderiv ℝ e x (b j) : ℂ) +
            (z_j j + (a_b j x : ℂ)) * Q x := by
        have heC : DifferentiableAt ℝ (fun z => (e z : ℂ)) x :=
          (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))).differentiable one_ne_zero x
        dsimp only [Q]
        rw [dirDeriv_mul b j
          ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
            (contDiff_realCondSqrt_C1 hγ hγ_pos)).differentiable one_ne_zero x) heC,
          dirDeriv_mul b j
            (((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).differentiable one_ne_zero x)
            ((contDiff_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x),
          dirDeriv_cgoPlaneWaveND b j ζ x,
          dirDeriv_realCondSqrt_C1 b j hγ hγ_pos x,
          dirDeriv_ofReal b j (he.of_le (by norm_num))]
        dsimp only [z_j, a_b]; ring
      have hdYQ : dirDeriv b j (fun z => (1 + ψ z) * Q z) x =
          dirDeriv b j ψ x * Q x + (1 + ψ x) * dirDeriv b j Q x := by
        rw [dirDeriv_mul b j ((contDiff_const.add hψ_c1).differentiable one_ne_zero x)
          (hQ_c1.differentiable one_ne_zero x),
          dirDeriv_add b j (differentiableAt_const (1 : ℂ))
            (hψ_c1.differentiable one_ne_zero x),
          show dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 by
            unfold dirDeriv; rw [fderiv_const_apply]; rfl,
          zero_add]
      have hsq : (γ x : ℂ) * (realCondSqrt γ x)⁻¹ = realCondSqrt γ x := by
        have hs2 : realCondSqrt γ x * realCondSqrt γ x = (γ x : ℂ) := by
          unfold realCondSqrt
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hγ_pos x).le]
        have hne := realCondSqrt_ne_zero hγ_pos x
        rw [← hs2, mul_assoc, mul_inv_cancel₀ hne, mul_one]
      have ha_c : (a_b j x : ℂ) = (ar_b j x : ℂ) + (d_b j x : ℂ) := by
        exact_mod_cast ha_split j x
      have hfac : (γ x : ℂ) * (dirDeriv b j u x * (fderiv ℝ e x (b j) : ℂ)) =
          (dirDeriv b j ψ x + (z_j j - (a_b j x : ℂ)) * (1 + ψ x)) *
            (cgoPlaneWaveND ζ x * realCondSqrt γ x * (fderiv ℝ e x (b j) : ℂ)) := by
        rw [hdu]
        calc _ = ((γ x : ℂ) * (realCondSqrt γ x)⁻¹) * cgoPlaneWaveND ζ x *
              (dirDeriv b j ψ x + (z_j j - (a_b j x : ℂ)) * (1 + ψ x)) *
              (fderiv ℝ e x (b j) : ℂ) := by ring
          _ = _ := by rw [hsq]; ring
      have he_sub : cgoPlaneWaveND ζ x * realCondSqrt γ x * (fderiv ℝ e x (b j) : ℂ) =
          dirDeriv b j Q x - (z_j j + (a_b j x : ℂ)) * Q x := by
        linear_combination -hdQ
      rw [hfac, he_sub, hdYQ, Complex.ofReal_pow, ha_c]
      ring
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hz0 : ∑ j : Fin 3, (z_j j) ^ 2 * (1 + ψ x) * Q x = 0 := by
      have h1 : ∑ j : Fin 3, (z_j j) ^ 2 * (1 + ψ x) * Q x =
          (∑ j : Fin 3, (z_j j) ^ 2) * ((1 + ψ x) * Q x) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, hz_sum_sq, zero_mul]
    have ha2 : ∑ j : Fin 3, ((a_b j x) ^ 2 : ℝ) * (1 + ψ x) * Q x =
        ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * (1 + ψ x) * Q x := by
      have h1 : ∑ j : Fin 3, ((a_b j x) ^ 2 : ℝ) * (1 + ψ x) * Q x =
          ((∑ j : Fin 3, (a_b j x) ^ 2 : ℝ) : ℂ) * ((1 + ψ x) * Q x) := by
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [h1, ha_sq_eq x]; ring
    rw [hz0, ha2]
    have hneg : ∑ j : Fin 3, -(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x =
        -∑ j : Fin 3, (ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hneg]; ring
  -- Integrate the principal part by parts
  have hprinc_ibp :
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
          z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x) =
        ∫ x in boxSetND b3 L, Q x *
          ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x := by
    have hdψ_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (dirDeriv b j ψ) := fun j =>
      ((ContinuousLinearMap.apply ℝ ℂ (b j)).contDiff.comp
        ((contDiff_succ_iff_fderiv (n := 1)).mp hψ_c2).2.2)
    have hdQ_c : ∀ j : Fin 3, Continuous (dirDeriv b j Q) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hQ_c1.continuous_fderiv one_ne_zero)
    have hterm_ibp : ∀ j : Fin 3,
        ∫ x in boxSetND b3 L, (dirDeriv b j ψ x * dirDeriv b j Q x +
            z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x) =
          ∫ x in boxSetND b3 L, Q x *
            (-dirDeriv b j (dirDeriv b j ψ) x - 2 * z_j j * dirDeriv b j ψ x) := fun j => by
      have hi1 : IntegrableOn (fun x => dirDeriv b j ψ x * dirDeriv b j Q x) (boxSetND b3 L)
          volume :=
        integrableOn_boxSetND_of_continuous b3 L ((hdψ_c1 j).continuous.mul (hdQ_c j))
      have hi2 : IntegrableOn (fun x => z_j j * (1 + ψ x) * dirDeriv b j Q x) (boxSetND b3 L)
          volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((continuous_const.mul (continuous_const.add hψ_c1.continuous)).mul (hdQ_c j))
      have hi12 : IntegrableOn (fun x => dirDeriv b j ψ x * dirDeriv b j Q x +
          z_j j * (1 + ψ x) * dirDeriv b j Q x) (boxSetND b3 L) volume := hi1.add hi2
      have hi3 : IntegrableOn (fun x => z_j j * dirDeriv b j ψ x * Q x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((continuous_const.mul (hdψ_c1 j).continuous).mul hQ_c1.continuous)
      rw [integral_sub hi12 hi3, integral_add hi1 hi2]
      have hibp1 : ∫ x in boxSetND b3 L, dirDeriv b j ψ x * dirDeriv b j Q x =
          -∫ x in boxSetND b3 L, dirDeriv b j (dirDeriv b j ψ) x * Q x :=
        box_ibp_C1_vec_3D hL (b j) (hdψ_c1 j) hQ_c1 hQ_bdry
      have hibp2 : ∫ x in boxSetND b3 L, z_j j * (1 + ψ x) * dirDeriv b j Q x =
          -∫ x in boxSetND b3 L, z_j j * dirDeriv b j ψ x * Q x := by
        have h := box_ibp_C1_vec_3D hL (b j) (u := fun z => z_j j * (1 + ψ z))
          (contDiff_const.mul (contDiff_const.add hψ_c1)) hQ_c1 hQ_bdry
        refine h.trans ?_
        congr 1
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        have hd : fderiv ℝ (fun z => z_j j * (1 + ψ z)) x (b j) = z_j j * dirDeriv b j ψ x := by
          have h1 := dirDeriv_const_mul b j (z_j j)
            (((contDiff_const (c := (1 : ℂ))).add hψ_c1).differentiable one_ne_zero x)
          have h2 := dirDeriv_add b j (differentiableAt_const (1 : ℂ))
            (hψ_c1.differentiable one_ne_zero x)
          have h3 : dirDeriv b j (fun _ : R3 => (1 : ℂ)) x = 0 := by
            unfold dirDeriv; rw [fderiv_const_apply]; rfl
          unfold dirDeriv at h1 h2 h3 ⊢
          rw [h1, h2, h3, zero_add]
        rw [hd]
      rw [hibp1, hibp2]
      have hid2 : IntegrableOn (fun x => dirDeriv b j (dirDeriv b j ψ) x * Q x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          (((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            ((hdψ_c1 j).continuous_fderiv one_ne_zero)).mul hQ_c1.continuous)
      have hid2n : IntegrableOn (fun x => -(dirDeriv b j (dirDeriv b j ψ) x * Q x))
          (boxSetND b3 L) volume := hid2.neg
      have hi3n : IntegrableOn (fun x => -(z_j j * dirDeriv b j ψ x * Q x))
          (boxSetND b3 L) volume := hi3.neg
      have hcomb : IntegrableOn (fun x => -(dirDeriv b j (dirDeriv b j ψ) x * Q x) +
          -(z_j j * dirDeriv b j ψ x * Q x)) (boxSetND b3 L) volume := hid2n.add hi3n
      rw [← integral_neg, ← integral_neg, ← integral_add hid2n hi3n, ← integral_sub hcomb hi3]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
    have hi_sum : ∀ j : Fin 3, IntegrableOn (fun x => dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L
        ((((hdψ_c1 j).continuous.mul (hdQ_c j)).add
          ((continuous_const.mul (continuous_const.add hψ_c1.continuous)).mul (hdQ_c j))).sub
          ((continuous_const.mul (hdψ_c1 j).continuous).mul hQ_c1.continuous))
    have hi_rhs : ∀ j : Fin 3, IntegrableOn (fun x => Q x *
        (-dirDeriv b j (dirDeriv b j ψ) x - 2 * z_j j * dirDeriv b j ψ x))
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L
        (hQ_c1.continuous.mul
          ((((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
            ((hdψ_c1 j).continuous_fderiv one_ne_zero)).neg).sub
            (continuous_const.mul (hdψ_c1 j).continuous)))
    rw [integral_finsetSum _ (fun j _ => hi_sum j), Finset.sum_congr rfl (fun j _ => hterm_ibp j),
      ← integral_finsetSum _ (fun j _ => hi_rhs j)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hdd : ∀ j : Fin 3, dirDeriv b j (dirDeriv b j ψ) x =
        ∑ n ∈ F, -((tauFreq3D L τ n j : ℂ)) ^ 2 * c n * tauMode3D b L τ n x := fun j => by
      have heq : dirDeriv b j ψ =
          tauFinRem3D b L τ F (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) * c n) :=
        funext fun z => dirDeriv_tauFinRem3D b L τ F c j z
      rw [heq, dirDeriv_tauFinRem3D]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination ((tauFreq3D L τ n j : ℂ) ^ 2 * c n * tauMode3D b L τ n x) * hI2
    have hsym_pt : ∀ j : Fin 3,
        -dirDeriv b j (dirDeriv b j ψ) x - 2 * z_j j * dirDeriv b j ψ x =
          ∑ n ∈ F, (((tauFreq3D L τ n j : ℂ)) ^ 2 +
            2 * evalRND ζ (b j) * (tauFreq3D L τ n j : ℂ)) * c n * tauMode3D b L τ n x :=
        fun j => by
      rw [hdd j, dirDeriv_tauFinRem3D, ← Finset.sum_neg_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp only [z_j]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination -2 * (evalRND ζ (b j) * (tauFreq3D L τ n j : ℂ) * c n *
        tauMode3D b L τ n x) * hI2
    simp_rw [hsym_pt]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [htEig3D_eq_sum, Finset.sum_mul, Finset.sum_mul]
  -- Integrate the smooth ar_b term by parts
  have har_b_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (ar_b j) := fun j =>
    ContDiff.sum (s := Finset.univ) fun k _ =>
      contDiff_const.mul ((ha_r_c2 k).of_le (by norm_num))
  have har_ibp :
      ∫ x in boxSetND b3 L, ∑ j : Fin 3,
          (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x) =
        ∫ x in boxSetND b3 L,
          ((∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) : ℝ) : ℂ) * (1 + ψ x) * Q x := by
    have har_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z => (ar_b j z : ℂ)) := fun j =>
      Complex.ofRealCLM.contDiff.comp (har_b_c1 j)
    have hYQ_c1 : ContDiff ℝ 1 (fun z => (1 + ψ z) * Q z) := (contDiff_const.add hψ_c1).mul hQ_c1
    have hYQ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        (1 + ψ (boxPoint b3 k (L / 2) y)) * Q (boxPoint b3 k (L / 2) y) = 0 ∧
        (1 + ψ (boxPoint b3 k (-L / 2) y)) * Q (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
      obtain ⟨hp, hn⟩ := hQ_bdry k y hy
      exact ⟨by rw [hp, mul_zero], by rw [hn, mul_zero]⟩
    have hdYQ_c : ∀ j : Fin 3, Continuous (dirDeriv b j (fun z => (1 + ψ z) * Q z)) := fun j =>
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hYQ_c1.continuous_fderiv one_ne_zero)
    have hterm_ar : ∀ j : Fin 3,
        ∫ x in boxSetND b3 L, (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x) =
          ∫ x in boxSetND b3 L, (fderiv ℝ (ar_b j) x (b j) : ℂ) * ((1 + ψ x) * Q x) := fun j => by
      have h1 := box_ibp_C1_vec_3D hL (b j) (har_c1 j) hYQ_c1 hYQ_bdry
      have hneg : ∫ x in boxSetND b3 L,
            (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x) =
          -∫ x in boxSetND b3 L, (ar_b j x : ℂ) * fderiv ℝ (fun z => (1 + ψ z) * Q z) x (b j) := by
        rw [← integral_neg]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          unfold dirDeriv; ring
      rw [hneg, h1, neg_neg]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      have hd : fderiv ℝ (fun z => (ar_b j z : ℂ)) x (b j) = (fderiv ℝ (ar_b j) x (b j) : ℂ) :=
        dirDeriv_ofReal b j (har_b_c1 j) x
      rw [hd]
    have hi_ar1 : ∀ j : Fin 3, IntegrableOn
        (fun x => -(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x)
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L ((har_c1 j).continuous.neg.mul (hdYQ_c j))
    have hi_ar2 : ∀ j : Fin 3, IntegrableOn
        (fun x => (fderiv ℝ (ar_b j) x (b j) : ℂ) * ((1 + ψ x) * Q x))
        (boxSetND b3 L) volume := fun j =>
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_ofReal.comp ((ContinuousLinearMap.apply ℝ ℝ (b j)).continuous.comp
          ((har_b_c1 j).continuous_fderiv one_ne_zero))).mul hYQ_c1.continuous)
    rw [integral_finsetSum _ (fun j _ => hi_ar1 j), Finset.sum_congr rfl (fun j _ => hterm_ar j),
      ← integral_finsetSum _ (fun j _ => hi_ar2 j)]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hdiv_ar x]; ring
  -- Combine all 5 pieces
  have hd_b_c : ∀ j : Fin 3, Continuous (d_b j) := fun j =>
    continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous)
  have hdQ_c : ∀ j : Fin 3, Continuous (dirDeriv b j Q) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hQ_c1.continuous_fderiv one_ne_zero)
  have hdψ_c : ∀ j : Fin 3, Continuous (dirDeriv b j ψ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hψ_c1.continuous_fderiv one_ne_zero)
  have hi_1 : IntegrableOn (fun x => ∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
      z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x))
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun j _ =>
      (((hdψ_c j).mul (hdQ_c j)).add
        ((continuous_const.mul (continuous_const.add hψ_c1.continuous)).mul (hdQ_c j))).sub
        ((continuous_const.mul (hdψ_c j)).mul hQ_c1.continuous))
  have hi_2 : IntegrableOn (fun x => ∑ j : Fin 3,
      (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun j _ => by
      have hYQ_c1 : ContDiff ℝ 1 (fun z => (1 + ψ z) * Q z) := (contDiff_const.add hψ_c1).mul hQ_c1
      exact (Complex.continuous_ofReal.comp (har_b_c1 j).continuous).neg.mul
        ((ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
          (hYQ_c1.continuous_fderiv one_ne_zero)))
  have hi_3 : IntegrableOn (fun x => ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) *
      (1 + ψ x) * Q x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
        (continuous_b3GradLog hγ hγ_pos k).pow 2)).mul
        (continuous_const.add hψ_c1.continuous)).mul hQ_c1.continuous)
  have hi_4j : ∀ j : Fin 3, IntegrableOn (fun x => (d_b j x : ℂ) * (1 + ψ x) * dirDeriv b j Q x)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (hd_b_c j)).mul
        (continuous_const.add hψ_c1.continuous)).mul (hdQ_c j))
  have hi_5j : ∀ j : Fin 3, IntegrableOn (fun x => (d_b j x : ℂ) * dirDeriv b j ψ x * Q x)
      (boxSetND b3 L) volume := fun j =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (hd_b_c j)).mul (hdψ_c j)).mul hQ_c1.continuous)
  have hi_4 : IntegrableOn (fun x => ∑ j : Fin 3, (d_b j x : ℂ) * (1 + ψ x) * dirDeriv b j Q x)
      (boxSetND b3 L) volume :=
    integrable_finsetSum _ (fun j _ => hi_4j j)
  have hi_5 : IntegrableOn (fun x => ∑ j : Fin 3, (d_b j x : ℂ) * dirDeriv b j ψ x * Q x)
      (boxSetND b3 L) volume :=
    integrable_finsetSum _ (fun j _ => hi_5j j)
  have hi_12 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x)))
      (boxSetND b3 L) volume := hi_1.add hi_2
  have hi_123 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x)) +
      ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * (1 + ψ x) * Q x)
      (boxSetND b3 L) volume := hi_12.add hi_3
  have hi_1234 : IntegrableOn (fun x =>
      (∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
        z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (∑ j : Fin 3, (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x)) +
      ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * (1 + ψ x) * Q x -
      ∑ j : Fin 3, (d_b j x : ℂ) * (1 + ψ x) * dirDeriv b j Q x)
      (boxSetND b3 L) volume := hi_123.sub hi_4
  have hrw : ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, (dirDeriv b j ψ x * dirDeriv b j Q x +
          z_j j * (1 + ψ x) * dirDeriv b j Q x - z_j j * dirDeriv b j ψ x * Q x)) +
      (∫ x in boxSetND b3 L, ∑ j : Fin 3,
          (-(ar_b j x : ℂ) * dirDeriv b j (fun z => (1 + ψ z) * Q z) x)) +
      (∫ x in boxSetND b3 L, ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) *
          (1 + ψ x) * Q x) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, (d_b j x : ℂ) * (1 + ψ x) * dirDeriv b j Q x) -
      (∑ j : Fin 3, ∫ x in boxSetND b3 L, (d_b j x : ℂ) * dirDeriv b j ψ x * Q x) := by
    rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) (fun x _ => hpt_alg x),
      integral_sub hi_1234 hi_5, integral_sub hi_123 hi_4, integral_add hi_12 hi_3,
      integral_add hi_1 hi_2,
      integral_finsetSum _ (fun j _ => hi_4j j), integral_finsetSum _ (fun j _ => hi_5j j)]
  rw [hrw, hprinc_ibp, har_ibp]
  have hdiv_int : IntegrableOn (fun x =>
      ((∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) : ℝ) : ℂ) * (1 + ψ x) * Q x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
        (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
          (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero))).mul
        (continuous_const.add hψ_c1.continuous)).mul hQ_c1.continuous)
  have h1 : ∫ x in boxSetND b3 L, Q x *
        ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x =
      ∫ x in boxSetND b3 L, conj (φ x) *
        ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x :=
    setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hQ_eq x]
  have h2 : (∫ x in boxSetND b3 L,
          ((∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k) : ℝ) : ℂ) * (1 + ψ x) * Q x) +
        (∫ x in boxSetND b3 L,
          ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * (1 + ψ x) * Q x) =
      ∫ x in boxSetND b3 L, conj (φ x) * ((q_sm x : ℂ) * (1 + ψ x)) := by
    rw [← integral_add hdiv_int hi_3]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [hQ_eq x]; dsimp only [q_sm]; push_cast; ring
  have h3 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, (d_b j x : ℂ) * (1 + ψ x) * dirDeriv b j Q x) =
      ∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((d_b j x : ℂ) * (1 + ψ x)) :=
    Finset.sum_congr rfl fun j _ =>
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
        have hdj : conj (dirDeriv b j φ x) = dirDeriv b j Q x := by
          rw [← dirDeriv_conj_eq b j hφ_c1 x]
          have heq : (fun z => conj (φ z)) = Q := funext hQ_eq
          rw [heq]
        rw [hdj]; ring
  have h4 : (∑ j : Fin 3, ∫ x in boxSetND b3 L, (d_b j x : ℂ) * dirDeriv b j ψ x * Q x) =
      ∑ j : Fin 3, ∫ x in boxSetND b3 L, conj (φ x) * ((d_b j x : ℂ) * dirDeriv b j ψ x) :=
    Finset.sum_congr rfl fun j _ =>
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hQ_eq x]; ring
  rw [h1, add_assoc, h2, h3, h4]

/-- **Exact `l2Zd 3` Weak-Pairing Identity for the Haberman–Tataru `X_{ζ,τ}^{1/2}` Operator:**
links `∫_{Q_L} γ ∇u_F · ∇e` identically to `(2 L)³ * ⟨Φ_ω, P_phase ((w_F - T w_F) - b_src)⟩`. -/
private lemma ht_c1_weak_pairing_l2_identity_3D (ξ : R3) {L s r : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hr : 0 < r) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x)
    (ha_r_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (mollify3D r (b3GradLog γ k)))
    (D_inv_ω : l2Zd 3 →L[ℂ] l2Zd 3)
    (hDinv : ∀ w n, D_inv_ω w n = ((htWeight3D ξ s θ σ L τ n : ℝ) : ℂ)⁻¹ * w n)
    (D_deriv : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3))
    (hDderiv : ∀ j w n, D_deriv j w n =
      (Complex.I * (tauFreq3D L τ n j : ℂ) / (htWeight3D ξ s θ σ L τ n : ℂ)) * w n)
    (P_phase : l2Zd 3 →L[ℂ] l2Zd 3)
    (hPphase : ∀ w n, P_phase w n = htPhase3D ξ s θ σ L τ n * w n)
    (P_inv : l2Zd 3 →L[ℂ] l2Zd 3)
    (hPinv : ∀ w n, P_inv w n = (htPhase3D ξ s θ σ L τ n)⁻¹ * w n)
    (M_db : Fin 3 → (L2TorusND 3 →L[ℂ] L2TorusND 3))
    (hMdb : ∀ j f, (M_db j f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => ((∑ k : Fin 3, ⟪b3 k, rotFrame3D ξ θ j⟫ *
        (b3GradLog γ k (torusToBoxND (rotFrame3D ξ θ) (2 * L) t) -
          mollify3D r (b3GradLog γ k) (torusToBoxND (rotFrame3D ξ θ) (2 * L) t)) : ℝ) : ℂ) *
        (f : UnitAddTorus (Fin 3) → ℂ) t)
    (M_qsm : L2TorusND 3 →L[ℂ] L2TorusND 3)
    (hMqsm : ∀ f, (M_qsm f : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => (((∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k))
            (torusToBoxND (rotFrame3D ξ θ) (2 * L) t) (b3 k)) +
          ∑ k : Fin 3, (b3GradLog γ k (torusToBoxND (rotFrame3D ξ θ) (2 * L) t)) ^ 2 : ℝ) : ℂ) *
        (f : UnitAddTorus (Fin 3) → ℂ) t)
    (ind_db : Fin 3 → L2TorusND 3)
    (hind_db : ∀ j, ind_db j = (memLp_torus_indicator_tau (rotFrame3D ξ θ) hL τ
      (show Continuous (fun x : R3 =>
          ((∑ k : Fin 3, ⟪b3 k, rotFrame3D ξ θ j⟫ *
            (b3GradLog γ k x - mollify3D r (b3GradLog γ k) x) : ℝ) : ℂ)) from
        Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun k _ =>
          continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub
            (ha_r_c2 k).continuous)))).toLp _)
    (ind_qsm : L2TorusND 3)
    (hind_qsm : ind_qsm = (memLp_torus_indicator_tau (rotFrame3D ξ θ) hL τ
      (show Continuous (fun x : R3 =>
          (((∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k)) +
            ∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ)) from
        Complex.continuous_ofReal.comp ((continuous_finsetSum Finset.univ fun k _ =>
          (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
            (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero)).add
          (continuous_finsetSum Finset.univ fun k _ =>
            (continuous_b3GradLog hγ hγ_pos k).pow 2)))).toLp _)
    (F : Finset (Fin 3 → ℤ)) (w_star w_F : l2Zd 3)
    (hwF_apply : ∀ n : Fin 3 → ℤ, w_F n = if n ∈ F then w_star n else 0)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hbe : VanishesBoxBdryR L e) (Φ_ω : l2Zd 3)
    (hΦω_eq : ∀ n : Fin 3 → ℤ,
      let b := rotFrame3D ξ θ
      let ζ := rotCgoVec3D ξ s θ σ
      let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
      have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
        ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
          (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
          (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
      Φ_ω n = (htWeight3D ξ s θ σ L τ n : ℂ) *
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr
          ((memLp_torus_indicator_tau b hL τ hφ.continuous).toLp _) n) :
    let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
    let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
      ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv :
        l2Zd 3 ≃L[ℂ] L2TorusND 3).toContinuousLinearMap
    let K₁ : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3) := fun j =>
      (D_deriv j).comp (B_repr.comp ((M_db j).comp (B_symm.comp D_inv_ω)))
    let K₂ : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3) := fun j =>
      -(D_inv_ω.comp (B_repr.comp ((M_db j).comp (B_symm.comp (D_deriv j)))))
    let K₀ : l2Zd 3 →L[ℂ] l2Zd 3 :=
      D_inv_ω.comp (B_repr.comp (M_qsm.comp (B_symm.comp D_inv_ω)))
    let T : l2Zd 3 →L[ℂ] l2Zd 3 :=
      -P_inv.comp ((∑ j : Fin 3, K₁ j) + (∑ j : Fin 3, K₂ j) + K₀)
    let b_src : l2Zd 3 :=
      -P_inv ((∑ j : Fin 3, D_deriv j (B_repr (ind_db j))) + D_inv_ω (B_repr ind_qsm))
    let c : (Fin 3 → ℤ) → ℂ := fun n => ((htWeight3D ξ s θ σ L τ n : ℝ) : ℂ)⁻¹ * w_star n
    let u := fun x => (realCondSqrt γ x)⁻¹ * tauFinWave3D ξ s θ σ L τ F c x
    ∫ x in boxSetND b3 L, (γ x : ℂ) *
        ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ) =
      (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (P_phase ((w_F - T w_F) - b_src)) := by
  intro B_repr B_symm K₁ K₂ K₀ T b_src c u
  set b := rotFrame3D ξ θ
  set ζ := rotCgoVec3D ξ s θ σ
  set ω := htWeight3D ξ s θ σ L τ
  set ψ := tauFinRem3D b L τ F c
  let a_r : Fin 3 → R3 → ℝ := fun k => mollify3D r (b3GradLog γ k)
  let d_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * (b3GradLog γ k x - a_r k x)
  let q_sm : R3 → ℝ := fun x =>
    (∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k)) + ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
  have hd_b_c : ∀ j : Fin 3, Continuous (fun x => (d_b j x : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous))
  have hq_sm_c : Continuous (fun x => (q_sm x : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_finsetSum _ fun k _ =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
        (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero)).add
      (continuous_finsetSum _ fun k _ => (continuous_b3GradLog hγ hγ_pos k).pow 2))
  let φ : R3 → ℂ := fun x => conj (cgoPlaneWaveND ζ x * realCondSqrt γ x * (e x : ℂ))
  have hφ : ContDiff ℝ 1 φ := Complex.conjCLE.contDiff.comp
    ((((contDiff_cgoPlaneWaveND ζ).of_le (by norm_num)).mul
      (contDiff_realCondSqrt_C1 hγ hγ_pos)).mul
      (Complex.ofRealCLM.contDiff.comp (he.of_le (by norm_num))))
  have hφ_bdry : ∀ (k : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      φ (boxPoint b3 k (L / 2) y) = 0 ∧ φ (boxPoint b3 k (-L / 2) y) = 0 := fun k y hy => by
    obtain ⟨hp, hn⟩ := hbe k y hy
    exact ⟨by simp [φ, hp], by simp [φ, hn]⟩
  let Φ_Lp : L2TorusND 3 := (memLp_torus_indicator_tau b hL τ hφ.continuous).toLp _
  have hdφ_c : ∀ j : Fin 3, Continuous (dirDeriv b j φ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp (hφ.continuous_fderiv one_ne_zero)
  let Φ_j : Fin 3 → L2TorusND 3 := fun j => (memLp_torus_indicator_tau b hL τ (hdφ_c j)).toLp _
  have hω_ne : ∀ n : Fin 3 → ℤ, (ω n : ℂ) ≠ 0 := fun n =>
    Complex.ofReal_ne_zero.mpr (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
  have hP_cancel : ∀ z : l2Zd 3, P_phase (P_inv z) = z := fun z => by
    ext n
    rw [hPphase, hPinv, ← mul_assoc, mul_inv_cancel₀, one_mul]
    have h1 := norm_htPhase3D ξ hs hL θ hσ hτ n
    intro h0; rw [h0, norm_zero] at h1; norm_num at h1
  have hcancel2L : (((2 * L) ^ 3 : ℝ) : ℂ) * (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity : (2 * L) ^ 3 ≠ 0), Complex.ofReal_one]
  -- Simplify P_phase ((w_F - T w_F) - b_src)
  have hrhs_op : P_phase ((w_F - T w_F) - b_src) =
      P_phase w_F +
        (K₀ w_F + D_inv_ω (B_repr ind_qsm)) +
        (∑ j : Fin 3, (K₁ j w_F + D_deriv j (B_repr (ind_db j)))) +
        (∑ j : Fin 3, K₂ j w_F) := by
    have h1 : P_phase (T w_F) = -(((∑ j : Fin 3, K₁ j) + (∑ j : Fin 3, K₂ j) + K₀) w_F) := by
      dsimp only [T]
      simp only [neg_apply, ContinuousLinearMap.comp_apply, map_neg, hP_cancel]
    have h2 : P_phase b_src =
        -((∑ j : Fin 3, D_deriv j (B_repr (ind_db j))) + D_inv_ω (B_repr ind_qsm)) := by
      dsimp only [b_src]; rw [map_neg, hP_cancel]
    rw [map_sub, map_sub, h1, h2]
    simp only [sub_neg_eq_add, add_apply, sum_apply, Finset.sum_add_distrib]
    abel
  -- Helper adjoint identities: ⟨Φ_ω, D_inv_ω (B_repr g)⟩ = ⟨Φ_Lp, g⟩ and
  -- ⟨Φ_ω, D_deriv j (B_repr g)⟩ = -⟨Φ_j j, g⟩
  have hadj_inv : ∀ g : L2TorusND 3,
      inner ℂ Φ_ω (D_inv_ω (B_repr g)) = inner ℂ Φ_Lp g := fun g => by
    rw [lp.inner_eq_tsum, ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map Φ_Lp g,
      lp.inner_eq_tsum]
    refine tsum_congr fun n => ?_
    rw [RCLike.inner_apply', RCLike.inner_apply', hΦω_eq n, map_mul, Complex.conj_ofReal, hDinv]
    change ((ω n : ℂ) * conj (B_repr Φ_Lp n)) * (((ω n : ℂ))⁻¹ * B_repr g n) =
      conj (B_repr Φ_Lp n) * B_repr g n
    have hne := hω_ne n
    field_simp [hne]
  have hadj_deriv : ∀ (j : Fin 3) (g : L2TorusND 3),
      inner ℂ Φ_ω (D_deriv j (B_repr g)) = -inner ℂ (Φ_j j) g := fun j g => by
    rw [lp.inner_eq_tsum, ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map (Φ_j j) g,
      lp.inner_eq_tsum, ← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [RCLike.inner_apply', RCLike.inner_apply', hΦω_eq n, map_mul, Complex.conj_ofReal, hDderiv]
    have hdj : B_repr (Φ_j j) n = (Complex.I * (tauFreq3D L τ n j : ℂ)) * B_repr Φ_Lp n :=
      repr_torus_indicator_tau_dirDeriv_eq b hL τ hφ hφ_bdry j n
    change ((ω n : ℂ) * conj (B_repr Φ_Lp n)) *
        ((Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ)) * B_repr g n) =
      -(conj (B_repr (Φ_j j) n) * B_repr g n)
    rw [hdj, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have hne := hω_ne n
    field_simp [hne]
  -- Identify B_symm (D_inv_ω w_F) and B_symm (D_deriv j w_F)
  have hψ_Lp_eq : B_symm (D_inv_ω w_F) =
      ∑ n ∈ F, c n • UnitAddTorus.mFourierLp (d := Fin 3) 2 n := by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    change (B_repr (B_symm (D_inv_ω w_F))) n = _
    have hcan : B_repr (B_symm (D_inv_ω w_F)) = D_inv_ω w_F :=
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply _
    rw [hcan, hDinv, hwF_apply, repr_finset_sum_mFourierLp_ht]
    by_cases hn : n ∈ F <;> simp [hn, c, ω]
  have hψ_ae : (B_symm (D_inv_ω w_F) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        ψ (torusToBoxND b (2 * L) t) := by
    rw [hψ_Lp_eq]; exact ae_finset_sum_mFourier_tauMode b hL τ F c
  have hdψ_Lp_eq : ∀ j : Fin 3, B_symm (D_deriv j w_F) =
      ∑ n ∈ F, (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) •
        UnitAddTorus.mFourierLp (d := Fin 3) 2 n := fun j => by
    apply (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.injective
    ext n
    change (B_repr (B_symm (D_deriv j w_F))) n = _
    have hcan : B_repr (B_symm (D_deriv j w_F)) = D_deriv j w_F :=
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply _
    rw [hcan, hDderiv, hwF_apply, repr_finset_sum_mFourierLp_ht]
    by_cases hn : n ∈ F
    · simp only [hn, ↓reduceIte, c, ω]; ring
    · simp [hn]
  have hdψ_ae : ∀ j : Fin 3, (B_symm (D_deriv j w_F) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
      torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        dirDeriv b j ψ (torusToBoxND b (2 * L) t) := fun j => by
    rw [hdψ_Lp_eq j]
    filter_upwards [ae_finset_sum_mFourier_tauMode b hL τ F
      (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) * c n)] with t ht
    rw [ht, dirDeriv_tauFinRem3D]
  -- Evaluate the 4 inner-product blocks
  have hterm1 : (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (P_phase w_F) =
      ∫ x in boxSetND b3 L, conj (φ x) *
        ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x := by
    let lam_Lp : L2TorusND 3 :=
      ∑ n ∈ F, (htEig3D ξ s θ σ L τ n * c n) • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
    have h1 : inner ℂ Φ_ω (P_phase w_F) = inner ℂ Φ_Lp lam_Lp := by
      rw [lp.inner_eq_tsum, ← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map
        Φ_Lp lam_Lp, lp.inner_eq_tsum]
      refine tsum_congr fun n => ?_
      rw [RCLike.inner_apply', RCLike.inner_apply', hΦω_eq n, map_mul, Complex.conj_ofReal,
        hPphase, hwF_apply]
      dsimp only [lam_Lp]
      rw [repr_finset_sum_mFourierLp_ht]
      by_cases hn : n ∈ F
      · simp only [hn, ↓reduceIte, c]
        rw [htEig3D_eq_phase_mul_weight_sq ξ hs hL θ hσ hτ n]
        have hne := hω_ne n
        change ((ω n : ℂ) * conj (B_repr Φ_Lp n)) * (htPhase3D ξ s θ σ L τ n * w_star n) =
          conj (B_repr Φ_Lp n) *
            ((htPhase3D ξ s θ σ L τ n * (ω n : ℂ) ^ 2) * (((ω n : ℂ))⁻¹ * w_star n))
        field_simp [hne]
      · simp [hn]
    have hcont : Continuous (fun x => ∑ n ∈ F,
        htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x) :=
      continuous_finsetSum F fun n _ => continuous_const.mul (contDiff_tauMode3D b L τ n).continuous
    rw [h1, inner_l2Torus_tau_box_indicator b hL τ hφ.continuous hcont lam_Lp
      (ae_finset_sum_mFourier_tauMode b hL τ F (fun n => htEig3D ξ s θ σ L τ n * c n))]
    linear_combination (∫ x in boxSetND b3 L, conj (φ x) *
      ∑ n ∈ F, htEig3D ξ s θ σ L τ n * c n * tauMode3D b L τ n x) * hcancel2L
  have hterm2 : (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (K₀ w_F + D_inv_ω (B_repr ind_qsm)) =
      ∫ x in boxSetND b3 L, conj (φ x) * ((q_sm x : ℂ) * (1 + ψ x)) := by
    rw [inner_add_right]
    dsimp only [K₀]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hadj_inv, hadj_inv]
    have hm_ae : (M_qsm (B_symm (D_inv_ω w_F)) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          ((q_sm (torusToBoxND b (2 * L) t) : ℂ) * ψ (torusToBoxND b (2 * L) t)) := by
      filter_upwards [hMqsm (B_symm (D_inv_ω w_F)), hψ_ae] with t h1 h2
      rw [h1, h2]; ring
    have hiA := inner_l2Torus_tau_box_indicator b hL τ hφ.continuous
      (hq_sm_c.mul (contDiff_tauFinRem3D b L τ F c).continuous) _ hm_ae
    simp only [Pi.mul_apply] at hiA
    have hiB : inner ℂ Φ_Lp ind_qsm =
        (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * ∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ) := by
      rw [hind_qsm]
      exact inner_l2Torus_tau_box_indicator_both b hL τ hφ.continuous hq_sm_c
    rw [hiA, hiB]
    have hmul : (((2 * L) ^ 3 : ℝ) : ℂ) *
        ((((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            (∫ x in boxSetND b3 L, conj (φ x) * ((q_sm x : ℂ) * ψ x)) +
          (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            (∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ))) =
        (∫ x in boxSetND b3 L, conj (φ x) * ((q_sm x : ℂ) * ψ x)) +
          ∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ) := by
      linear_combination (∫ x in boxSetND b3 L, conj (φ x) * ((q_sm x : ℂ) * ψ x)) * hcancel2L +
        (∫ x in boxSetND b3 L, conj (φ x) * (q_sm x : ℂ)) * hcancel2L
    have hi2a : IntegrableOn (fun x => conj (φ x) * ((q_sm x : ℂ) * ψ x))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_conj.comp hφ.continuous).mul
        (hq_sm_c.mul (contDiff_tauFinRem3D b L τ F c).continuous))
    have hi2b : IntegrableOn (fun x => conj (φ x) * (q_sm x : ℂ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_conj.comp hφ.continuous).mul hq_sm_c)
    rw [hmul, ← integral_add hi2a hi2b]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
  have hterm3 : ∀ j : Fin 3,
      (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (K₁ j w_F + D_deriv j (B_repr (ind_db j))) =
        -∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((d_b j x : ℂ) * (1 + ψ x)) := fun j => by
    rw [inner_add_right]
    dsimp only [K₁]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hadj_deriv j, hadj_deriv j]
    have hm_ae : (M_db j (B_symm (D_inv_ω w_F)) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          ((d_b j (torusToBoxND b (2 * L) t) : ℂ) * ψ (torusToBoxND b (2 * L) t)) := by
      filter_upwards [hMdb j (B_symm (D_inv_ω w_F)), hψ_ae] with t h1 h2
      rw [h1, h2]; ring
    have hiA := inner_l2Torus_tau_box_indicator b hL τ (hdφ_c j)
      ((hd_b_c j).mul (contDiff_tauFinRem3D b L τ F c).continuous) _ hm_ae
    simp only [Pi.mul_apply] at hiA
    have hiB : inner ℂ (Φ_j j) (ind_db j) =
        (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
          ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ) := by
      rw [hind_db j]
      exact inner_l2Torus_tau_box_indicator_both b hL τ (hdφ_c j) (hd_b_c j)
    rw [hiA, hiB]
    have hmul : (((2 * L) ^ 3 : ℝ) : ℂ) *
        (-((((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((d_b j x : ℂ) * ψ x)) +
          -((((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
            ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ))) =
        -((∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((d_b j x : ℂ) * ψ x)) +
          ∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ)) := by
      linear_combination
        -(∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * ((d_b j x : ℂ) * ψ x)) * hcancel2L -
        (∫ x in boxSetND b3 L, conj (dirDeriv b j φ x) * (d_b j x : ℂ)) * hcancel2L
    have hi3a : IntegrableOn (fun x => conj (dirDeriv b j φ x) * ((d_b j x : ℂ) * ψ x))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L ((Complex.continuous_conj.comp (hdφ_c j)).mul
        ((hd_b_c j).mul (contDiff_tauFinRem3D b L τ F c).continuous))
    have hi3b : IntegrableOn (fun x => conj (dirDeriv b j φ x) * (d_b j x : ℂ))
        (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        ((Complex.continuous_conj.comp (hdφ_c j)).mul (hd_b_c j))
    rw [hmul, ← integral_add hi3a hi3b]
    congr 1
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
  have hterm4 : ∀ j : Fin 3,
      (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ Φ_ω (K₂ j w_F) =
        -∫ x in boxSetND b3 L, conj (φ x) * ((d_b j x : ℂ) * dirDeriv b j ψ x) := fun j => by
    dsimp only [K₂]
    rw [neg_apply, inner_neg_right, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hadj_inv]
    have hm_ae : (M_db j (B_symm (D_deriv j w_F)) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
        fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
          ((d_b j (torusToBoxND b (2 * L) t) : ℂ) * dirDeriv b j ψ (torusToBoxND b (2 * L) t)) := by
      filter_upwards [hMdb j (B_symm (D_deriv j w_F)), hdψ_ae j] with t h1 h2
      rw [h1, h2]; ring
    have hdψ_c : Continuous (dirDeriv b j ψ) :=
      (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
        (((contDiff_tauFinRem3D b L τ F c).of_le (by simp)).continuous_fderiv one_ne_zero)
    have hiA := inner_l2Torus_tau_box_indicator b hL τ hφ.continuous ((hd_b_c j).mul hdψ_c) _ hm_ae
    simp only [Pi.mul_apply] at hiA
    rw [hiA]
    linear_combination
      -(∫ x in boxSetND b3 L, conj (φ x) * ((d_b j x : ℂ) * dirDeriv b j ψ x)) * hcancel2L
  rw [ht_c1_weak_pairing_box_split_3D ξ hL hr θ hσ τ hγ hγ_pos ha_r_c2 F c he hbe,
    hrhs_op, inner_add_right, inner_add_right, inner_add_right, inner_sum, inner_sum,
    mul_add, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, hterm1, hterm2]
  simp_rw [hterm3, hterm4, Finset.sum_neg_distrib]
  ring

/-- **Existence of Exact Zero-Mollification `C¹` Haberman–Tataru CGO Quasimodes (3D):**
for ANY `ContDiff ℝ 1` conductivity `γ` (ZERO second derivatives, ZERO Hölder modulus, ZERO
smallness restriction), given a splitting scale `r > 0` (`a_r = mollify3D r a`, `d = a - a_r`
with `|d_k| ≤ δ₀`, `|q_sm| ≤ M_q`, `htEnergy3D ... (d_k) ≤ E_d`) satisfying the contraction
thresholds `(144 L / π) δ₀ ≤ 1 / 4` and `(2 L / (π β)) M_q ≤ 1 / 4`, and ANY `ε > 0`, there
exist finite Fourier modes `(F, c)` such that `u_F = (√γ)⁻¹ * tauFinWave3D ξ s θ σ L τ F c`
(`ContDiff ℝ 1 u_F`, NO mollification of `γ`!) satisfies:
1. Weak `H¹` Dirichlet-lift gradient error `h1GradNormSqC L (U_F - Ulift) ≤ ε²`, AND
2. `F`-independent Bourgain `X_{ζ,τ}^{1/2}` bound
   `∑_{n ∈ F} ω_n² ‖c n‖² ≤ (18 √E_d + 2 √(2 L / (π β)) M_q)²`. -/
theorem ht_c1_cgo_quasimode_exists_3D (ξ : R3) {R L s r c_min C_max δ₀ M_q E_d ε : ℝ}
    (hL : 0 < L) (_hR : 0 ≤ R) (_hRL : 2 * R < L) (hr : 0 < r)
    (hRr : R + Real.sqrt 3 * r < L / 2)
    (hc_min : 0 < c_min) (hs : 0 < s) (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hδ₀_nn : 0 ≤ δ₀) (hMq_nn : 0 ≤ M_q) (hEd_nn : 0 ≤ E_d) (hε : 0 < ε)
    (hd_unif : ∀ (k : Fin 3) (x : R3), |b3GradLog γ k x - mollify3D r (b3GradLog γ k) x| ≤ δ₀)
    (hq_bd : ∀ x : R3, |∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k) +
        ∑ k : Fin 3, (b3GradLog γ k x) ^ 2| ≤ M_q)
    (hEd : ∀ k : Fin 3,
      htEnergy3D ξ s θ σ L τ
        (fun x => ((b3GradLog γ k x - mollify3D r (b3GradLog γ k) x : ℝ) : ℂ)) ≤
        ENNReal.ofReal E_d)
    (hcontr_d : (144 * L / Real.pi) * δ₀ ≤ 1 / 4)
    (hcontr_q : (2 * L / (Real.pi * cgoBetaND ξ s)) * M_q ≤ 1 / 4) :
    ∃ (F : Finset (Fin 3 → ℤ)) (c : (Fin 3 → ℤ) → ℂ),
      let v := tauFinWave3D ξ s θ σ L τ F c
      let u := fun x => (realCondSqrt γ x)⁻¹ * v x
      have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
      have hu : ContDiff ℝ 1 u :=
        (contDiff_inv_realCondSqrt_C1 hγ hγ_pos).mul
          ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))
      let U := embH1C L hL u hu
      let Ulift := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ.continuous)
        (isAnisoElliptic_isoMat3 hbnd) U
      h1GradNormSqC L (U.1 - Ulift.1, U.2 - Ulift.2) ≤ ε ^ 2 ∧
      ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤
        (18 * Real.sqrt E_d + 2 * Real.sqrt (2 * L / (Real.pi * cgoBetaND ξ s)) * M_q) ^ 2 := by
  set b := rotFrame3D ξ θ
  set β := cgoBetaND ξ s
  set ω := htWeight3D ξ s θ σ L τ
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hC_max : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  -- Uniform gradient bound M₁ on boxSetND b3 L for test-function weight lemma
  obtain ⟨M₁_raw, hM₁_raw⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hγ.continuous_fderiv one_ne_zero).continuousOn
  let M₁ : ℝ := max M₁_raw 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hγ_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁ := fun x _ j => by
    rcases le_or_gt ‖x‖ R with hx | hx
    · have hm : x ∈ Metric.closedBall (0 : R3) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      calc |fderiv ℝ γ x (b3 j)| = ‖fderiv ℝ γ x (b3 j)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ x‖ * ‖b3 j‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ γ x‖ := by rw [b3.orthonormal.1 j, mul_one]
        _ ≤ M₁ := (hM₁_raw x hm).trans (le_max_left _ _)
    · rw [fderiv_eq_zero_of_notMem_closedBall_sub_one hsupp hx]; simp [hM₁_nn]
  -- Smoothness of a_r k = mollify3D r (b3GradLog γ k)
  let a_r : Fin 3 → R3 → ℝ := fun k => mollify3D r (b3GradLog γ k)
  have ha_bd : ∀ k : Fin 3, ∀ z : R3, |b3GradLog γ k z| ≤ M₁ / (2 * c_min) := fun k z => by
    unfold b3GradLog
    rcases le_or_gt ‖z‖ R with hz | hz
    · have hm : z ∈ Metric.closedBall (0 : R3) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      have hnum : |fderiv ℝ γ z (b3 k)| ≤ M₁ := by
        calc |fderiv ℝ γ z (b3 k)| = ‖fderiv ℝ γ z (b3 k)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖fderiv ℝ γ z‖ * ‖b3 k‖ := ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ γ z‖ := by rw [b3.orthonormal.1 k, mul_one]
          _ ≤ M₁ := (hM₁_raw z hm).trans (le_max_left _ _)
      rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos z))]
      exact div_le_div₀ hM₁_nn hnum (by positivity) (by linarith [(hbnd z).1])
    · rw [fderiv_eq_zero_of_notMem_closedBall_sub_one hsupp hz]
      simp only [EuclideanSpace.basisFun_apply, zero_apply, zero_div, abs_zero]
      exact div_nonneg hM₁_nn (by positivity)
  have ha_r_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (a_r k) := fun k =>
    (contDiff_mollify3D_two hr (div_nonneg hM₁_nn (by positivity))
      (continuous_b3GradLog hγ hγ_pos k).aestronglyMeasurable (ha_bd k)).1
  -- Build operators on l2Zd 3 and L2TorusND 3
  let B_repr : L2TorusND 3 →L[ℂ] l2Zd 3 :=
    (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap
  let B_symm : l2Zd 3 →L[ℂ] L2TorusND 3 :=
    ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.toContinuousLinearEquiv :
      l2Zd 3 ≃L[ℂ] L2TorusND 3).toContinuousLinearMap
  have hBrepr_op : ‖B_repr‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [one_mul]; exact ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map f).le
  have hBsymm_op : ‖B_symm‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by
    rw [one_mul]; exact ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.symm.norm_map w).le
  let c_inv : ℝ := Real.sqrt (2 * L / (Real.pi * β))
  let c_drv : ℝ := Real.sqrt (32 * L * β / Real.pi)
  let D_inv_ω : l2Zd 3 →L[ℂ] l2Zd 3 :=
    l2ZdDiagCLM (fun n => ((ω n : ℝ) : ℂ)⁻¹) (C := c_inv) (Real.sqrt_nonneg _) fun n => by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (htWeight3D_pos ξ hs hL θ hσ hτ n)]
      exact inv_htWeight3D_le ξ hs hL θ hσ hτ n
  let D_deriv : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3) := fun j =>
    l2ZdDiagCLM (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ))
      (C := c_drv) (Real.sqrt_nonneg _) fun n => by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (htWeight3D_pos ξ hs hL θ hσ hτ n)]
        have hk_le : |tauFreq3D L τ n j| ≤ ‖tauFreqVec3D b L τ n‖ := by
          rw [← inner_tauFreqVec3D b L τ n j]
          calc _ ≤ ‖b j‖ * ‖tauFreqVec3D b L τ n‖ := abs_real_inner_le_norm _ _
            _ = ‖tauFreqVec3D b L τ n‖ := by rw [b.orthonormal.1 j, one_mul]
        exact (div_le_div_of_nonneg_right hk_le (htWeight3D_pos ξ hs hL θ hσ hτ n).le).trans
          (norm_tauFreq_div_htWeight3D_le ξ hs hL hs_xi hs_L θ hσ hτ n)
  let P_phase : l2Zd 3 →L[ℂ] l2Zd 3 :=
    l2ZdDiagCLM (htPhase3D ξ s θ σ L τ) (C := 1) zero_le_one fun n =>
      (norm_htPhase3D ξ hs hL θ hσ hτ n).le
  let P_inv : l2Zd 3 →L[ℂ] l2Zd 3 :=
    l2ZdDiagCLM (fun n => (htPhase3D ξ s θ σ L τ n)⁻¹) (C := 1) zero_le_one fun n => by
      rw [norm_inv, norm_htPhase3D ξ hs hL θ hσ hτ n, inv_one]
  let d_k : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ k x - a_r k x
  let d_b : Fin 3 → R3 → ℝ := fun j x => ∑ k : Fin 3, ⟪b3 k, b j⟫ * d_k k x
  let q_sm : R3 → ℝ := fun x =>
    (∑ k : Fin 3, fderiv ℝ (a_r k) x (b3 k)) + ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
  have hd_b_c : ∀ j : Fin 3, Continuous (fun x => (d_b j x : ℂ)) := fun j =>
    Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
      continuous_const.mul ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous))
  have hq_sm_c : Continuous (fun x => (q_sm x : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_finsetSum _ fun k _ =>
      (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
        (((ha_r_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero)).add
      (continuous_finsetSum _ fun k _ => (continuous_b3GradLog hγ hγ_pos k).pow 2))
  have hdb_bd : ∀ (j : Fin 3) (x : R3), ‖(d_b j x : ℂ)‖ ≤ 3 * δ₀ := fun j x => by
    rw [Complex.norm_real, Real.norm_eq_abs]
    dsimp only [d_b]
    calc |∑ k : Fin 3, ⟪b3 k, b j⟫ * d_k k x|
        ≤ ∑ k : Fin 3, |⟪b3 k, b j⟫ * d_k k x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, δ₀ := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |⟪b3 k, b j⟫| ≤ 1 := by
            calc |⟪b3 k, b j⟫| ≤ ‖b3 k‖ * ‖b j‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [b3.orthonormal.1 k, b.orthonormal.1 j, mul_one]
          calc |⟪b3 k, b j⟫| * |d_k k x| ≤ 1 * δ₀ :=
                mul_le_mul h1 (hd_unif k x) (abs_nonneg _) zero_le_one
            _ = δ₀ := one_mul _
      _ = 3 * δ₀ := by simp
  let M_db : Fin 3 → (L2TorusND 3 →L[ℂ] L2TorusND 3) := fun j =>
    torusMulBoundedCLM (fun t => (d_b j (torusToBoxND b (2 * L) t) : ℂ))
      (((hd_b_c j).measurable.comp (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable)
      (by positivity : 0 ≤ 3 * δ₀) (fun t => hdb_bd j _)
  let M_qsm : L2TorusND 3 →L[ℂ] L2TorusND 3 :=
    torusMulBoundedCLM (fun t => (q_sm (torusToBoxND b (2 * L) t) : ℂ))
      ((hq_sm_c.measurable.comp (measurable_torusToBoxND b (2 * L))).aestronglyMeasurable)
      hMq_nn (fun t => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hq_bd _)
  let ind_db : Fin 3 → L2TorusND 3 := fun j =>
    (memLp_torus_indicator_tau b hL τ (hd_b_c j)).toLp _
  let ind_qsm : L2TorusND 3 := (memLp_torus_indicator_tau b hL τ hq_sm_c).toLp _
  let K₁ : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3) := fun j =>
    (D_deriv j).comp (B_repr.comp ((M_db j).comp (B_symm.comp D_inv_ω)))
  let K₂ : Fin 3 → (l2Zd 3 →L[ℂ] l2Zd 3) := fun j =>
    -(D_inv_ω.comp (B_repr.comp ((M_db j).comp (B_symm.comp (D_deriv j)))))
  let K₀ : l2Zd 3 →L[ℂ] l2Zd 3 :=
    D_inv_ω.comp (B_repr.comp (M_qsm.comp (B_symm.comp D_inv_ω)))
  let T : l2Zd 3 →L[ℂ] l2Zd 3 :=
    -P_inv.comp ((∑ j : Fin 3, K₁ j) + (∑ j : Fin 3, K₂ j) + K₀)
  let b_src : l2Zd 3 :=
    -P_inv ((∑ j : Fin 3, D_deriv j (B_repr (ind_db j))) + D_inv_ω (B_repr ind_qsm))
  -- Exact β-canceling operator norm bound ‖T‖ ≤ 1/2
  have hc_prod : c_drv * c_inv = 8 * L / Real.pi := by
    dsimp only [c_drv, c_inv]
    rw [← Real.sqrt_mul (by positivity)]
    have heq : (32 * L * β / Real.pi) * (2 * L / (Real.pi * β)) = (8 * L / Real.pi) ^ 2 := by
      field_simp [Real.pi_pos.ne', hβ.ne']; ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hK₁_norm : ∀ j : Fin 3, ‖K₁ j‖ ≤ (24 * L / Real.pi) * δ₀ := fun j => by
    dsimp only [K₁]
    have h1 := ContinuousLinearMap.opNorm_comp_le (D_deriv j)
      (B_repr.comp ((M_db j).comp (B_symm.comp D_inv_ω)))
    have h2 := ContinuousLinearMap.opNorm_comp_le B_repr ((M_db j).comp (B_symm.comp D_inv_ω))
    have h3 := ContinuousLinearMap.opNorm_comp_le (M_db j) (B_symm.comp D_inv_ω)
    have h4 := ContinuousLinearMap.opNorm_comp_le B_symm D_inv_ω
    have hd1 : ‖D_deriv j‖ ≤ c_drv := norm_l2ZdDiagCLM_le _ _ _
    have hm1 : ‖M_db j‖ ≤ 3 * δ₀ := norm_torusMulBoundedCLM_le _ _ _ _
    have hi1 : ‖D_inv_ω‖ ≤ c_inv := norm_l2ZdDiagCLM_le _ _ _
    have hchain : ‖(D_deriv j).comp (B_repr.comp ((M_db j).comp (B_symm.comp D_inv_ω)))‖ ≤
        c_drv * (1 * ((3 * δ₀) * (1 * c_inv))) := by
      have s4 : ‖B_symm.comp D_inv_ω‖ ≤ 1 * c_inv :=
        h4.trans (mul_le_mul hBsymm_op hi1 (norm_nonneg _) zero_le_one)
      have s3 : ‖(M_db j).comp (B_symm.comp D_inv_ω)‖ ≤ (3 * δ₀) * (1 * c_inv) :=
        h3.trans (mul_le_mul hm1 s4 (norm_nonneg _) (by positivity))
      have s2 : ‖B_repr.comp ((M_db j).comp (B_symm.comp D_inv_ω))‖ ≤
          1 * ((3 * δ₀) * (1 * c_inv)) :=
        h2.trans (mul_le_mul hBrepr_op s3 (norm_nonneg _) zero_le_one)
      exact h1.trans (mul_le_mul hd1 s2 (norm_nonneg _) (Real.sqrt_nonneg _))
    calc ‖K₁ j‖ ≤ c_drv * (1 * ((3 * δ₀) * (1 * c_inv))) := hchain
      _ = (c_drv * c_inv) * (3 * δ₀) := by ring
      _ = (24 * L / Real.pi) * δ₀ := by rw [hc_prod]; ring
  have hK₂_norm : ∀ j : Fin 3, ‖K₂ j‖ ≤ (24 * L / Real.pi) * δ₀ := fun j => by
    dsimp only [K₂]
    rw [norm_neg]
    have h1 := ContinuousLinearMap.opNorm_comp_le D_inv_ω
      (B_repr.comp ((M_db j).comp (B_symm.comp (D_deriv j))))
    have h2 := ContinuousLinearMap.opNorm_comp_le B_repr ((M_db j).comp (B_symm.comp (D_deriv j)))
    have h3 := ContinuousLinearMap.opNorm_comp_le (M_db j) (B_symm.comp (D_deriv j))
    have h4 := ContinuousLinearMap.opNorm_comp_le B_symm (D_deriv j)
    have hd1 : ‖D_deriv j‖ ≤ c_drv := norm_l2ZdDiagCLM_le _ _ _
    have hm1 : ‖M_db j‖ ≤ 3 * δ₀ := norm_torusMulBoundedCLM_le _ _ _ _
    have hi1 : ‖D_inv_ω‖ ≤ c_inv := norm_l2ZdDiagCLM_le _ _ _
    have s4 : ‖B_symm.comp (D_deriv j)‖ ≤ 1 * c_drv :=
      h4.trans (mul_le_mul hBsymm_op hd1 (norm_nonneg _) zero_le_one)
    have s3 : ‖(M_db j).comp (B_symm.comp (D_deriv j))‖ ≤ (3 * δ₀) * (1 * c_drv) :=
      h3.trans (mul_le_mul hm1 s4 (norm_nonneg _) (by positivity))
    have s2 : ‖B_repr.comp ((M_db j).comp (B_symm.comp (D_deriv j)))‖ ≤
        1 * ((3 * δ₀) * (1 * c_drv)) :=
      h2.trans (mul_le_mul hBrepr_op s3 (norm_nonneg _) zero_le_one)
    have s1 : ‖D_inv_ω.comp (B_repr.comp ((M_db j).comp (B_symm.comp (D_deriv j))))‖ ≤
        c_inv * (1 * ((3 * δ₀) * (1 * c_drv))) :=
      h1.trans (mul_le_mul hi1 s2 (norm_nonneg _) (Real.sqrt_nonneg _))
    calc _ ≤ c_inv * (1 * ((3 * δ₀) * (1 * c_drv))) := s1
      _ = (c_drv * c_inv) * (3 * δ₀) := by ring
      _ = (24 * L / Real.pi) * δ₀ := by rw [hc_prod]; ring
  have hK₀_norm : ‖K₀‖ ≤ (2 * L / (Real.pi * β)) * M_q := by
    dsimp only [K₀]
    have h1 := ContinuousLinearMap.opNorm_comp_le D_inv_ω
      (B_repr.comp (M_qsm.comp (B_symm.comp D_inv_ω)))
    have h2 := ContinuousLinearMap.opNorm_comp_le B_repr (M_qsm.comp (B_symm.comp D_inv_ω))
    have h3 := ContinuousLinearMap.opNorm_comp_le M_qsm (B_symm.comp D_inv_ω)
    have h4 := ContinuousLinearMap.opNorm_comp_le B_symm D_inv_ω
    have hi1 : ‖D_inv_ω‖ ≤ c_inv := norm_l2ZdDiagCLM_le _ _ _
    have hm1 : ‖M_qsm‖ ≤ M_q := norm_torusMulBoundedCLM_le _ _ _ _
    have s4 : ‖B_symm.comp D_inv_ω‖ ≤ 1 * c_inv :=
      h4.trans (mul_le_mul hBsymm_op hi1 (norm_nonneg _) zero_le_one)
    have s3 : ‖M_qsm.comp (B_symm.comp D_inv_ω)‖ ≤ M_q * (1 * c_inv) :=
      h3.trans (mul_le_mul hm1 s4 (norm_nonneg _) hMq_nn)
    have s2 : ‖B_repr.comp (M_qsm.comp (B_symm.comp D_inv_ω))‖ ≤ 1 * (M_q * (1 * c_inv)) :=
      h2.trans (mul_le_mul hBrepr_op s3 (norm_nonneg _) zero_le_one)
    have s1 : ‖K₀‖ ≤ c_inv * (1 * (M_q * (1 * c_inv))) :=
      h1.trans (mul_le_mul hi1 s2 (norm_nonneg _) (Real.sqrt_nonneg _))
    calc ‖K₀‖ ≤ c_inv * (1 * (M_q * (1 * c_inv))) := s1
      _ = c_inv ^ 2 * M_q := by ring
      _ = (2 * L / (Real.pi * β)) * M_q := by
          dsimp only [c_inv]; rw [Real.sq_sqrt (by positivity)]
  have hT_le : ‖T‖ ≤ 1 / 2 := by
    dsimp only [T]
    rw [norm_neg]
    have hP : ‖P_inv‖ ≤ 1 := norm_l2ZdDiagCLM_le _ _ _
    have hsum1 : ‖∑ j : Fin 3, K₁ j‖ ≤ 3 * ((24 * L / Real.pi) * δ₀) := by
      calc ‖∑ j : Fin 3, K₁ j‖ ≤ ∑ j : Fin 3, ‖K₁ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, (24 * L / Real.pi) * δ₀ := Finset.sum_le_sum fun j _ => hK₁_norm j
        _ = 3 * ((24 * L / Real.pi) * δ₀) := by simp
    have hsum2 : ‖∑ j : Fin 3, K₂ j‖ ≤ 3 * ((24 * L / Real.pi) * δ₀) := by
      calc ‖∑ j : Fin 3, K₂ j‖ ≤ ∑ j : Fin 3, ‖K₂ j‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, (24 * L / Real.pi) * δ₀ := Finset.sum_le_sum fun j _ => hK₂_norm j
        _ = 3 * ((24 * L / Real.pi) * δ₀) := by simp
    have hsum_all : ‖(∑ j : Fin 3, K₁ j) + (∑ j : Fin 3, K₂ j) + K₀‖ ≤ 1 / 2 := by
      have ha := norm_add_le ((∑ j : Fin 3, K₁ j) + (∑ j : Fin 3, K₂ j)) K₀
      have hb := norm_add_le (∑ j : Fin 3, K₁ j) (∑ j : Fin 3, K₂ j)
      have h144 : 3 * ((24 * L / Real.pi) * δ₀) + 3 * ((24 * L / Real.pi) * δ₀) =
          (144 * L / Real.pi) * δ₀ := by ring
      linarith [hsum1, hsum2, hK₀_norm, hcontr_d, hcontr_q]
    calc ‖P_inv.comp ((∑ j : Fin 3, K₁ j) + (∑ j : Fin 3, K₂ j) + K₀)‖
        ≤ ‖P_inv‖ * ‖(∑ j : Fin 3, K₁ j) + (∑ j : Fin 3, K₂ j) + K₀‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (1 / 2) := mul_le_mul hP hsum_all (norm_nonneg _) zero_le_one
      _ = 1 / 2 := one_mul _
  -- Source norm bound ‖b_src‖ ≤ 9 √E_d + √(2 L / (π β)) M_q
  have hb_src_le : ‖b_src‖ ≤ 9 * Real.sqrt E_d + c_inv * M_q := by
    have hs0 : ‖D_inv_ω (B_repr ind_qsm)‖ ≤ c_inv * M_q := by
      have hind_le : ‖ind_qsm‖ ≤ M_q := by
        rw [Lp.norm_def]
        have he : eLpNorm ind_qsm 2 (torusMeasureND 3) ≤ ENNReal.ofReal M_q := by
          calc eLpNorm ind_qsm 2 (torusMeasureND 3)
              ≤ (torusMeasureND 3 Set.univ) ^ ((2 : ℝ≥0∞).toReal)⁻¹ * ENNReal.ofReal M_q := by
                refine eLpNorm_le_of_ae_bound (Lp.aestronglyMeasurable ind_qsm) ?_
                filter_upwards [(memLp_torus_indicator_tau b hL τ hq_sm_c).coeFn_toLp] with t ht
                change ‖((memLp_torus_indicator_tau b hL τ hq_sm_c).toLp _) t‖ ≤ M_q
                rw [ht]
                by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
                · rw [Set.indicator_of_mem hm, norm_mul, RCLike.norm_conj, norm_tauPhase3D,
                    one_mul, Complex.norm_real, Real.norm_eq_abs]
                  exact hq_bd _
                · rw [Set.indicator_of_notMem hm, norm_zero]; exact hMq_nn
            _ = ENNReal.ofReal M_q := by rw [measure_univ, ENNReal.one_rpow, one_mul]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hMq_nn)
      calc ‖D_inv_ω (B_repr ind_qsm)‖
          ≤ ‖D_inv_ω‖ * ‖B_repr ind_qsm‖ := D_inv_ω.le_opNorm _
        _ = ‖D_inv_ω‖ * ‖ind_qsm‖ := by
            rw [show ‖B_repr ind_qsm‖ = ‖ind_qsm‖ from
              (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map ind_qsm]
        _ ≤ c_inv * M_q := mul_le_mul (norm_l2ZdDiagCLM_le _ _ _) hind_le (norm_nonneg _)
            (Real.sqrt_nonneg _)
    have hs1 : ∀ j : Fin 3, ‖D_deriv j (B_repr (ind_db j))‖ ≤ 3 * Real.sqrt E_d := fun j => by
      have hd_k_c : ∀ k : Fin 3, Continuous (fun x => (d_k k x : ℂ)) := fun k =>
        Complex.continuous_ofReal.comp
          ((continuous_b3GradLog hγ hγ_pos k).sub (ha_r_c2 k).continuous)
      let ind_dk : Fin 3 → L2TorusND 3 := fun k =>
        (memLp_torus_indicator_tau b hL τ (hd_k_c k)).toLp _
      have hind_lin : ind_db j = ∑ k : Fin 3, ((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k := by
        apply Lp.ext
        have hsum_ae : ∀ (S : Finset (Fin 3)) (g : Fin 3 → L2TorusND 3),
            ((∑ k ∈ S, g k : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
              fun t => ∑ k ∈ S, (g k : UnitAddTorus (Fin 3) → ℂ) t := fun S g => by
          classical
          induction S using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasureND 3)] with t ht; exact ht
          | @insert m s hm ih =>
            rw [Finset.sum_insert hm]
            filter_upwards [Lp.coeFn_add (g m) (∑ k ∈ s, g k), ih] with t hadd hih
            rw [hadd, Pi.add_apply, hih, Finset.sum_insert hm]
        have hsmul_ae : ∀ k : Fin 3,
            ((((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k : L2TorusND 3) : UnitAddTorus (Fin 3) → ℂ) =ᵐ[
              torusMeasureND 3] fun t => ((⟪b3 k, b j⟫ : ℝ) : ℂ) *
                (boxSetND b3 L).indicator (fun z => conj (tauPhase3D b τ z) * (d_k k z : ℂ))
                  (torusToBoxND b (2 * L) t) := fun k => by
          filter_upwards [Lp.coeFn_smul ((⟪b3 k, b j⟫ : ℝ) : ℂ) (ind_dk k),
            (memLp_torus_indicator_tau b hL τ (hd_k_c k)).coeFn_toLp] with t h1 h2
          rw [h1, Pi.smul_apply, smul_eq_mul, h2]
        filter_upwards [(memLp_torus_indicator_tau b hL τ (hd_b_c j)).coeFn_toLp,
          hsum_ae Finset.univ (fun k => ((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k),
          hsmul_ae 0, hsmul_ae 1, hsmul_ae 2] with t ht hsum h0 h1 h2
        change ((memLp_torus_indicator_tau b hL τ (hd_b_c j)).toLp _) t = _
        rw [ht, hsum, Fin.sum_univ_three, h0, h1, h2]
        by_cases hm : torusToBoxND b (2 * L) t ∈ boxSetND b3 L
        · simp only [Set.indicator_of_mem hm, d_b, Fin.sum_univ_three]
          push_cast; ring
        · simp [hm]
      have hterm_k : ∀ k : Fin 3, ‖D_deriv j (B_repr (ind_dk k))‖ ≤ Real.sqrt E_d := fun k => by
        let w : l2Zd 3 := D_deriv j (B_repr (ind_dk k))
        have hsq : ‖w‖ ^ 2 = ∑' n : Fin 3 → ℤ, ‖w n‖ ^ 2 := by
          have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) w
          simpa using h
        have hs_w : Summable fun n : Fin 3 → ℤ => ‖w n‖ ^ 2 := by
          simpa using w.2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        have hdk_z : ∀ x, x ∉ boxSetND b3 L → (d_k k x : ℂ) = 0 := fun x hx => by
          have hgt : R + Real.sqrt 3 * r < ‖x‖ := by
            by_contra hle; push Not at hle
            have hlt : ‖x‖ < L / 2 := lt_of_le_of_lt hle hRr
            exact hx fun i => by
              have hcs : |⟪b3 i, x⟫| ≤ ‖x‖ := by
                calc |⟪b3 i, x⟫| ≤ ‖b3 i‖ * ‖x‖ := abs_real_inner_le_norm _ _
                  _ = ‖x‖ := by rw [b3.orthonormal.1 i, one_mul]
              have habs := abs_lt.mp (hcs.trans_lt hlt)
              exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
          have ha0 : b3GradLog γ k x = 0 :=
            b3GradLog_eq_zero_of_notMem_closedBall hsupp k (by nlinarith [Real.sqrt_nonneg 3])
          have har0 : a_r k x = 0 :=
            mollify3D_eq_zero_outside hr
              (fun z hz => b3GradLog_eq_zero_of_notMem_closedBall hsupp k hz) hgt
          simp [d_k, ha0, har0]
        have hpt_le : ∀ n : Fin 3 → ℤ,
            ENNReal.ofReal (‖w n‖ ^ 2) ≤ ENNReal.ofReal
              ((‖tauFreqVec3D b L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
                ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
                  𝓕 (fun x => (d_k k x : ℂ)) ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖ ^ 2) :=
          fun n => by
            refine ENNReal.ofReal_le_ofReal ?_
            have hw_n : w n = (Complex.I * (tauFreq3D L τ n j : ℂ) / (ω n : ℂ)) *
                ((((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
                  𝓕 (fun x => (d_k k x : ℂ)) ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)) := by
              change D_deriv j (B_repr (ind_dk k)) n = _
              rw [l2ZdDiagCLM_apply]
              congr 1
              exact repr_torus_indicator_tau_eq_fourier b hL τ (hd_k_c k) hdk_z n
            rw [hw_n, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
              Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, div_pow, sq_abs,
              sq_abs]
            have hω2 : (ω n) ^ 2 = ‖htEig3D ξ s θ σ L τ n‖ := Real.sq_sqrt (norm_nonneg _)
            rw [hω2]
            refine mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (sq_nonneg _)
            rw [norm_sq_tauFreqVec3D]
            exact Finset.single_le_sum (f := fun i => (tauFreq3D L τ n i) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
        have hle_enn : ENNReal.ofReal (‖w‖ ^ 2) ≤ ENNReal.ofReal E_d := by
          rw [hsq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs_w]
          exact (tsum_le_tsum hpt_le).trans (hEd k)
        have hle_sq : ‖w‖ ^ 2 ≤ E_d := (ENNReal.ofReal_le_ofReal_iff hEd_nn).mp hle_enn
        have hrt := Real.sqrt_le_sqrt hle_sq
        rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
      rw [hind_lin, map_sum, map_sum]
      calc ‖∑ k : Fin 3, D_deriv j (B_repr (((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k))‖
          ≤ ∑ k : Fin 3, ‖D_deriv j (B_repr (((⟪b3 k, b j⟫ : ℝ) : ℂ) • ind_dk k))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k : Fin 3, Real.sqrt E_d := Finset.sum_le_sum fun k _ => by
            rw [map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
            have h1 : |⟪b3 k, b j⟫| ≤ 1 := by
              calc _ ≤ ‖b3 k‖ * ‖b j‖ := abs_real_inner_le_norm _ _
                _ = 1 := by rw [b3.orthonormal.1 k, b.orthonormal.1 j, mul_one]
            calc |⟪b3 k, b j⟫| * ‖D_deriv j (B_repr (ind_dk k))‖
                ≤ 1 * Real.sqrt E_d := mul_le_mul h1 (hterm_k k) (norm_nonneg _) zero_le_one
              _ = Real.sqrt E_d := one_mul _
        _ = 3 * Real.sqrt E_d := by simp
    dsimp only [b_src]
    rw [norm_neg]
    have hsum1 : ‖∑ j : Fin 3, D_deriv j (B_repr (ind_db j))‖ ≤ 9 * Real.sqrt E_d := by
      calc _ ≤ ∑ j : Fin 3, ‖D_deriv j (B_repr (ind_db j))‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin 3, 3 * Real.sqrt E_d := Finset.sum_le_sum fun j _ => hs1 j
        _ = 9 * Real.sqrt E_d := by simp; ring
    calc ‖P_inv ((∑ j : Fin 3, D_deriv j (B_repr (ind_db j))) + D_inv_ω (B_repr ind_qsm))‖
        ≤ ‖P_inv‖ * ‖(∑ j : Fin 3, D_deriv j (B_repr (ind_db j))) + D_inv_ω (B_repr ind_qsm)‖ :=
          P_inv.le_opNorm _
      _ ≤ 1 * (9 * Real.sqrt E_d + c_inv * M_q) :=
          mul_le_mul (norm_l2ZdDiagCLM_le _ _ _)
            ((norm_add_le _ _).trans (add_le_add hsum1 hs0)) (norm_nonneg _) zero_le_one
      _ = 9 * Real.sqrt E_d + c_inv * M_q := one_mul _
  -- Solve (I - T) w_star = b_src via Neumann series
  have hT_lt : ‖T‖ < 1 := hT_le.trans_lt (by norm_num)
  let w_star : l2Zd 3 := neumannInverse T b_src
  have hw_sol : w_star - T w_star = b_src := neumannInverse_solves hT_lt b_src
  have hw_star_norm : ‖w_star‖ ≤ 18 * Real.sqrt E_d + 2 * c_inv * M_q := by
    have hinv : ‖neumannInverse T‖ ≤ 2 := (norm_neumannInverse_le hT_lt).trans (by
      rw [inv_le_comm₀ (by linarith : 0 < 1 - ‖T‖) (by norm_num : (0 : ℝ) < 2)]
      linarith)
    calc ‖w_star‖ ≤ ‖neumannInverse T‖ * ‖b_src‖ := (neumannInverse T).le_opNorm b_src
      _ ≤ 2 * (9 * Real.sqrt E_d + c_inv * M_q) :=
          mul_le_mul hinv hb_src_le (norm_nonneg _) (by norm_num)
      _ = 18 * Real.sqrt E_d + 2 * c_inv * M_q := by ring
  -- Extract test-function constant C_Φ and choose finite truncation F
  obtain ⟨C_Φ, hCΦ_nn, hCΦ⟩ := ht_test_weighted_exists_3D ξ hL hs hc_min hC_max hM₁_nn hs_xi θ hσ
    τ hγ hbnd hγ_grad
  let R_res : ℝ := ε * c_min / Real.sqrt (2 * (1 + L ^ 2 / 12))
  have hR_res : 0 < R_res := by positivity
  let η : ℝ := R_res / ((2 * L) ^ 3 * (C_Φ + 1) * 2)
  have hη : 0 < η := by positivity
  have hhasSum := (UnitAddTorus.mFourierBasis (d := Fin 3)).hasSum_repr (B_symm w_star)
  have htend := Metric.tendsto_atTop.mp hhasSum η hη
  obtain ⟨F, hF_dist⟩ := htend
  have hF_close : ‖B_symm w_star -
      ∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n‖ < η := by
    have hrepr_eq : ∀ n : Fin 3 → ℤ,
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (B_symm w_star) n = w_star n := fun n => by
      have hcan : (UnitAddTorus.mFourierBasis (d := Fin 3)).repr (B_symm w_star) = w_star :=
        (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply w_star
      rw [hcan]
    have h1 := hF_dist F (Finset.Subset.refl F)
    rw [dist_comm, dist_eq_norm] at h1
    simpa only [hrepr_eq] using h1
  let w_F : l2Zd 3 := B_repr (∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n)
  have hwF_apply : ∀ n : Fin 3 → ℤ, w_F n = if n ∈ F then w_star n else 0 := fun n =>
    repr_finset_sum_mFourier_ht F w_star n
  have hw_diff : ‖w_star - w_F‖ < η := by
    have h1 : w_star - w_F =
        B_repr (B_symm w_star - ∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n) := by
      rw [map_sub]
      congr 1
      exact ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr.apply_symm_apply w_star).symm
    rw [h1, show ‖B_repr _‖ = ‖B_symm w_star -
      ∑ n ∈ F, w_star n • UnitAddTorus.mFourierBasis (d := Fin 3) n‖ from
      (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.norm_map _]
    exact hF_close
  let c : (Fin 3 → ℤ) → ℂ := fun n => ((ω n : ℝ) : ℂ)⁻¹ * w_star n
  refine ⟨F, c, ?_, ?_⟩
  · -- Part 1: Weak H¹ lift gradient error ≤ ε²
    let v := tauFinWave3D ξ s θ σ L τ F c
    let u := fun x => (realCondSqrt γ x)⁻¹ * v x
    have hu : ContDiff ℝ 1 u :=
      (contDiff_inv_realCondSqrt_C1 hγ hγ_pos).mul
        ((contDiff_tauFinWave3D ξ s θ σ L τ F c).of_le (by norm_num))
    have hres_all : ∀ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), VanishesBoxBdryR L e →
        ‖∫ x in boxSetND b3 L, (γ x : ℂ) *
            ∑ j : Fin 3, dirDeriv b3 j u x * (fderiv ℝ e x (b3 j) : ℂ)‖ ≤
          R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
      intro e he hbe
      obtain ⟨Φ_ω, hΦω_eq, hΦω_norm⟩ := hCΦ e he hbe
      have hpair := ht_c1_weak_pairing_l2_identity_3D ξ hL hs hr θ hσ hτ hγ hγ_pos ha_r_c2
        D_inv_ω (fun w n => l2ZdDiagCLM_apply _ _ _ w n)
        D_deriv (fun j w n => l2ZdDiagCLM_apply _ _ _ w n)
        P_phase (fun w n => l2ZdDiagCLM_apply _ _ _ w n)
        P_inv (fun w n => l2ZdDiagCLM_apply _ _ _ w n)
        M_db (fun j f => torusMulBoundedCLM_coeFn _ _ _ _ f)
        M_qsm (fun f => torusMulBoundedCLM_coeFn _ _ _ _ f)
        ind_db (fun _ => rfl) ind_qsm rfl F w_star w_F hwF_apply he hbe Φ_ω hΦω_eq
      rw [hpair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hres_diff : (w_F - T w_F) - b_src = -((w_star - w_F) - T (w_star - w_F)) := by
        rw [← hw_sol, map_sub]; abel
      have hres_norm : ‖P_phase ((w_F - T w_F) - b_src)‖ ≤ 2 * η := by
        rw [hres_diff, map_neg, norm_neg]
        have h1 : ‖(w_star - w_F) - T (w_star - w_F)‖ ≤ 2 * η := by
          have ha := norm_sub_le (w_star - w_F) (T (w_star - w_F))
          have hb : ‖T (w_star - w_F)‖ ≤ (1 / 2) * ‖w_star - w_F‖ :=
            (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT_le (norm_nonneg _))
          linarith [hw_diff]
        calc ‖P_phase ((w_star - w_F) - T (w_star - w_F))‖
            ≤ ‖P_phase‖ * ‖(w_star - w_F) - T (w_star - w_F)‖ := P_phase.le_opNorm _
          _ ≤ 1 * (2 * η) := mul_le_mul (norm_l2ZdDiagCLM_le _ _ _) h1 (norm_nonneg _) zero_le_one
          _ = 2 * η := one_mul _
      calc (2 * L) ^ 3 * ‖inner ℂ Φ_ω (P_phase ((w_F - T w_F) - b_src))‖
          ≤ (2 * L) ^ 3 * (‖Φ_ω‖ * ‖P_phase ((w_F - T w_F) - b_src)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (by positivity)
        _ ≤ (2 * L) ^ 3 * ((C_Φ * ‖embH1 L hL e (he.of_le (by norm_num))‖) * (2 * η)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hΦω_norm hres_norm (norm_nonneg _) (by positivity)) (by positivity)
        _ ≤ (2 * L) ^ 3 * (((C_Φ + 1) * ‖embH1 L hL e (he.of_le (by norm_num))‖) * (2 * η)) := by
            have h1 : C_Φ ≤ C_Φ + 1 := by linarith
            gcongr
        _ = R_res * ‖embH1 L hL e (he.of_le (by norm_num))‖ := by
            dsimp only [η]
            have hne1 : (2 * L) ^ 3 ≠ 0 := by positivity
            have hne2 : C_Φ + 1 ≠ 0 := by positivity
            field_simp [hne1, hne2]
    have hlift := weak_H1_lift_grad_err_of_residual_C1 hL hc_min hR_res.le hγ.continuous hbnd hu
      hres_all
    refine hlift.trans_eq ?_
    dsimp only [R_res]
    rw [div_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + L ^ 2 / 12))]
    have hne1 : c_min ≠ 0 := hc_min.ne'
    have hne2 : 2 * (1 + L ^ 2 / 12) ≠ 0 := by positivity
    field_simp [hne1, hne2]
  · -- Part 2: F-independent Bourgain X^{1/2} bound
    have hterm : ∀ n ∈ F, (ω n) ^ 2 * ‖c n‖ ^ 2 = ‖w_star n‖ ^ 2 := fun n _ => by
      dsimp only [c]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (htWeight3D_pos ξ hs hL θ hσ hτ n), mul_pow, inv_pow, ← mul_assoc,
        mul_inv_cancel₀ (pow_pos (htWeight3D_pos ξ hs hL θ hσ hτ n) 2).ne', one_mul]
    rw [Finset.sum_congr rfl hterm]
    exact (sum_sq_le_norm_sq_l2Zd_ht F w_star).trans
      (pow_le_pow_left₀ (norm_nonneg _) hw_star_norm 2)

end C1ExactQuasimode


/-! ## Section 4: Exact `C¹` Weak Alessandrini Identity, Global Uniqueness, & Strict Separation -/

section C1WeakAlessandriniAndUniqueness

/-- Elementary Cauchy–Schwarz inequality for continuous nonnegative functions on `boxSetND b3 L`. -/
private lemma setIntegral_mul_le_sqrt_mul_sqrt_box {L : ℝ} {f g : R3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (_hf0 : ∀ x, 0 ≤ f x) (_hg0 : ∀ x, 0 ≤ g x) :
    ∫ x in boxSetND b3 L, f x * g x ≤
      Real.sqrt (∫ x in boxSetND b3 L, (f x) ^ 2) *
        Real.sqrt (∫ x in boxSetND b3 L, (g x) ^ 2) := by
  set I_fg := ∫ x in boxSetND b3 L, f x * g x
  set I_f := ∫ x in boxSetND b3 L, (f x) ^ 2
  set I_g := ∫ x in boxSetND b3 L, (g x) ^ 2
  have hi_fg : IntegrableOn (fun x => f x * g x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hf.mul hg)
  have hi_f : IntegrableOn (fun x => (f x) ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hf.pow 2)
  have hi_g : IntegrableOn (fun x => (g x) ^ 2) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hg.pow 2)
  have hIf_nn : 0 ≤ I_f := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hIg_nn : 0 ≤ I_g := setIntegral_nonneg (measurableSet_boxSetND b3 L) fun _ _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 < t → 2 * t * I_fg ≤ t ^ 2 * I_f + I_g := fun t _ => by
    have hpt : ∀ x ∈ boxSetND b3 L, 2 * t * (f x * g x) ≤ t ^ 2 * (f x) ^ 2 + (g x) ^ 2 :=
      fun x _ => by nlinarith [sq_nonneg (t * f x - g x)]
    have hi_ft : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2) (boxSetND b3 L) volume :=
      hi_f.const_mul (t ^ 2)
    have hi_ftg : IntegrableOn (fun x => t ^ 2 * (f x) ^ 2 + (g x) ^ 2) (boxSetND b3 L) volume :=
      hi_ft.add hi_g
    have hmono := setIntegral_mono_on (hi_fg.const_mul (2 * t))
      hi_ftg (measurableSet_boxSetND b3 L) hpt
    rw [integral_const_mul, integral_add hi_ft hi_g, integral_const_mul] at hmono
    exact hmono
  rcases hIf_nn.eq_or_lt with hIf0 | hIf_pos
  · rw [← hIf0, Real.sqrt_zero, zero_mul]
    by_contra hlt; push Not at hlt
    have h1 := hquad ((I_g + 1) / (2 * I_fg)) (by positivity)
    rw [← hIf0, mul_zero, zero_add] at h1
    have h2 : 2 * ((I_g + 1) / (2 * I_fg)) * I_fg = I_g + 1 := by field_simp [hlt.ne']
    linarith
  · rcases hIg_nn.eq_or_lt with hIg0 | hIg_pos
    · rw [← hIg0, Real.sqrt_zero, mul_zero]
      by_contra hlt; push Not at hlt
      have ht_pos : 0 < I_fg / (I_f + 1) := by positivity
      have h1 := hquad (I_fg / (I_f + 1)) ht_pos
      rw [← hIg0, add_zero] at h1
      have h2 : 2 * I_fg ≤ (I_fg / (I_f + 1)) * I_f := by
        have hmul : (I_fg / (I_f + 1)) * (2 * I_fg) ≤
            (I_fg / (I_f + 1)) * ((I_fg / (I_f + 1)) * I_f) := by linarith
        exact le_of_mul_le_mul_left hmul ht_pos
      have h3 : (I_fg / (I_f + 1)) * I_f < I_fg := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < I_f + 1)]
        nlinarith
      linarith
    · have ht_pos : 0 < Real.sqrt I_g / Real.sqrt I_f :=
        div_pos (Real.sqrt_pos.mpr hIg_pos) (Real.sqrt_pos.mpr hIf_pos)
      have h1 := hquad (Real.sqrt I_g / Real.sqrt I_f) ht_pos
      have hsq : (Real.sqrt I_g / Real.sqrt I_f) ^ 2 * I_f = I_g := by
        rw [div_pow, Real.sq_sqrt hIg_nn, Real.sq_sqrt hIf_nn]
        field_simp [hIf_pos.ne']
      rw [hsq] at h1
      have h2 : (Real.sqrt I_g / Real.sqrt I_f) * I_fg ≤ I_g := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_pos.mpr hIf_pos).le
      have hl : Real.sqrt I_f * ((Real.sqrt I_g / Real.sqrt I_f) * I_fg) =
          Real.sqrt I_g * I_fg := by
        field_simp [(Real.sqrt_pos.mpr hIf_pos).ne']
      have hr : Real.sqrt I_f * I_g = Real.sqrt I_g * (Real.sqrt I_f * Real.sqrt I_g) := by
        calc Real.sqrt I_f * I_g = Real.sqrt I_f * (Real.sqrt I_g * Real.sqrt I_g) := by
              rw [Real.mul_self_sqrt hIg_nn]
          _ = Real.sqrt I_g * (Real.sqrt I_f * Real.sqrt I_g) := by ring
      rw [hl, hr] at h3
      exact le_of_mul_le_mul_left h3 (Real.sqrt_pos.mpr hIg_pos)

/-- **Haberman–Tataru `X_{ζ,τ}^{1/2}` Linear Gradient Pairing Bound:**
pairs a compactly supported continuous function `g` with `htEnergy3D ... g ≤ M_g²` against the
rotated directional derivative `∂_{b j} ψ_F` of a finite-Fourier CGO remainder, yielding the
`β`-independent bound `(2 L)³ * M_g * B_w`. -/
private lemma ht_linear_grad_pairing_bound_3D (ξ : R3) {L s M_g B_w : ℝ}
    (hL : 0 < L) (hs : 0 < s) (hMg : 0 ≤ M_g) (hBw : 0 ≤ B_w)
    (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {g : R3 → ℂ} (hg_c : Continuous g) (hg_z : ∀ x, x ∉ boxSetND b3 L → g x = 0)
    (hg_E : htEnergy3D ξ s θ σ L τ g ≤ ENNReal.ofReal (M_g ^ 2))
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hc_w : ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2)
    (j : Fin 3) :
    ‖∫ x in boxSetND b3 L, conj (g x) *
        dirDeriv (rotFrame3D ξ θ) j (tauFinRem3D (rotFrame3D ξ θ) L τ F c) x‖ ≤
      (2 * L) ^ 3 * M_g * B_w := by
  set b := rotFrame3D ξ θ
  set ω := htWeight3D ξ s θ σ L τ
  set ψ := tauFinRem3D b L τ F c
  let G_Lp : L2TorusND 3 := (memLp_torus_indicator_tau b hL τ hg_c).toLp _
  let D_Lp : L2TorusND 3 :=
    ∑ n ∈ F, (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) • UnitAddTorus.mFourierLp (d := Fin 3) 2 n
  have hdψ_c : Continuous (dirDeriv b j ψ) :=
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F c).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hD_ae : (D_Lp : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      fun t => conj (tauPhase3D b τ (torusToBoxND b (2 * L) t)) *
        dirDeriv b j ψ (torusToBoxND b (2 * L) t) := by
    filter_upwards [ae_finset_sum_mFourier_tauMode b hL τ F
      (fun n => Complex.I * (tauFreq3D L τ n j : ℂ) * c n)] with t ht
    rw [ht, dirDeriv_tauFinRem3D]
  have hpair := inner_l2Torus_tau_box_indicator b hL τ hg_c hdψ_c D_Lp hD_ae
  have hcancel2L : (((2 * L) ^ 3 : ℝ) : ℂ) * (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) = 1 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (by positivity : (2 * L) ^ 3 ≠ 0), Complex.ofReal_one]
  have hint_eq : ∫ x in boxSetND b3 L, conj (g x) * dirDeriv b j ψ x =
      (((2 * L) ^ 3 : ℝ) : ℂ) * inner ℂ G_Lp D_Lp := by
    rw [hpair]; linear_combination (∫ x in boxSetND b3 L, conj (g x) * dirDeriv b j ψ x) *
      hcancel2L.symm
  rw [hint_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hinner_eq : inner ℂ G_Lp D_Lp =
      ∑ n ∈ F, conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n) *
        (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) := by
    rw [← (UnitAddTorus.mFourierBasis (d := Fin 3)).repr.inner_map_map G_Lp D_Lp, lp.inner_eq_tsum]
    have hterm : ∀ n : Fin 3 → ℤ,
        inner ℂ ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n)
          ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr D_Lp n) =
        if n ∈ F then conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n) *
          (Complex.I * (tauFreq3D L τ n j : ℂ) * c n) else 0 := fun n => by
      rw [RCLike.inner_apply']
      dsimp only [D_Lp]
      rw [repr_finset_sum_mFourierLp_ht]
      by_cases hn : n ∈ F <;> simp [hn]
    simp_rw [hterm]
    rw [tsum_eq_sum (s := F) fun n hn => by simp [hn]]
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  have hinner_le : ‖inner ℂ G_Lp D_Lp‖ ≤ M_g * B_w := by
    rw [hinner_eq]
    have hsum_tri : ‖∑ n ∈ F, conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n) *
          (Complex.I * (tauFreq3D L τ n j : ℂ) * c n)‖ ≤
        ∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
            ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n‖) * (ω n * ‖c n‖) := by
      calc _ ≤ ∑ n ∈ F, ‖conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n) *
              (Complex.I * (tauFreq3D L τ n j : ℂ) * c n)‖ := norm_sum_le _ _
        _ = _ := Finset.sum_congr rfl fun n _ => by
            rw [norm_mul, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_I, one_mul,
              Complex.norm_real, Real.norm_eq_abs]
            have hω : ω n ≠ 0 := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
            field_simp [hω]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq F
      (fun n => (|tauFreq3D L τ n j| / ω n) *
        ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n‖)
      (fun n => ω n * ‖c n‖)
    have h1_le : ∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
          ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n‖) ^ 2 ≤ M_g ^ 2 := by
      have hterm_le : ∀ n : Fin 3 → ℤ,
          ENNReal.ofReal (((|tauFreq3D L τ n j| / ω n) *
              ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n‖) ^ 2) ≤
            ENNReal.ofReal ((‖tauFreqVec3D b L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
              ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
                𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖ ^ 2) := fun n => by
        refine ENNReal.ofReal_le_ofReal ?_
        have hrep : (UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n =
            (((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) * 𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n) :=
          repr_torus_indicator_tau_eq_fourier b hL τ hg_c hg_z n
        rw [hrep, mul_pow, div_pow, sq_abs]
        have hω2 : (ω n) ^ 2 = ‖htEig3D ξ s θ σ L τ n‖ := Real.sq_sqrt (norm_nonneg _)
        rw [hω2]
        refine mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right ?_ (norm_nonneg _)) (sq_nonneg _)
        rw [norm_sq_tauFreqVec3D]
        exact Finset.single_le_sum (f := fun i => (tauFreq3D L τ n i) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have henn : ENNReal.ofReal (∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
            ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n‖) ^ 2) ≤
          ENNReal.ofReal (M_g ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        calc ∑ n ∈ F, _ ≤ ∑ n ∈ F, ENNReal.ofReal
              ((‖tauFreqVec3D b L τ n‖ ^ 2 / ‖htEig3D ξ s θ σ L τ n‖) *
                ‖(((2 * L) ^ 3 : ℝ)⁻¹ : ℂ) *
                  𝓕 g ((2 * Real.pi)⁻¹ • tauFreqVec3D b L τ n)‖ ^ 2) :=
              Finset.sum_le_sum fun n _ => hterm_le n
          _ ≤ htEnergy3D ξ s θ σ L τ g := sum_le_tsum F
          _ ≤ ENNReal.ofReal (M_g ^ 2) := hg_E
      exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg M_g)).mp henn
    have h2_le : ∑ n ∈ F, (ω n * ‖c n‖) ^ 2 ≤ B_w ^ 2 := by
      simpa only [mul_pow] using hc_w
    have hsq_le : ‖∑ n ∈ F, conj ((UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n) *
          (Complex.I * (tauFreq3D L τ n j : ℂ) * c n)‖ ^ 2 ≤ (M_g * B_w) ^ 2 := by
      calc _ ≤ (∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
                ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n‖) * (ω n * ‖c n‖)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsum_tri 2
        _ ≤ (∑ n ∈ F, ((|tauFreq3D L τ n j| / ω n) *
                ‖(UnitAddTorus.mFourierBasis (d := Fin 3)).repr G_Lp n‖) ^ 2) *
              (∑ n ∈ F, (ω n * ‖c n‖) ^ 2) := hcs
        _ ≤ M_g ^ 2 * B_w ^ 2 := mul_le_mul h1_le h2_le
              (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (M_g * B_w) ^ 2 := by ring
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (mul_nonneg hMg hBw)] at hrt
  calc (2 * L) ^ 3 * ‖inner ℂ G_Lp D_Lp‖ ≤ (2 * L) ^ 3 * (M_g * B_w) :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
    _ = (2 * L) ^ 3 * M_g * B_w := by ring

/-- **Exact Zero-Mollification `C¹` Weak Alessandrini Identity from `HasEqualWeakH1AnisoDtN`:**
for ANY two `ContDiff ℝ 1` conductivities `γ₁, γ₂` with `tsupport (γ_k - 1) ⊆ closedBall 0 R`
(`2 R < L`) sharing equal weak `H¹(Q_L)` conormal DtN maps, and ANY `C²` complex waves `v₁, v₂`,
the quadratic principal gradient `∇v₁ · ∇v₂` cancels pointwise and yields the exact distributional
Liouville integral equals the difference of weak `H¹` lift errors — with ZERO second derivatives
on `γ₁, γ₂` and ZERO mollification! -/
theorem c1_exact_weak_alessandrini_3D {R L c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂))
    {v₁ v₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hv₂ : ContDiff ℝ 2 v₂) :
    have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
    have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
    let u₁ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
    let w₂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₂ x
    let w₁ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₁ x
    let u₂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₂ x
    have hu₁ : ContDiff ℝ 1 u₁ :=
      (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul (hv₁.of_le (by norm_num))
    have hw₂ : ContDiff ℝ 1 w₂ :=
      (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul (hv₂.of_le (by norm_num))
    have hw₁ : ContDiff ℝ 1 w₁ :=
      (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul (hv₁.of_le (by norm_num))
    have hu₂ : ContDiff ℝ 1 u₂ :=
      (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul (hv₂.of_le (by norm_num))
    let U₁ := embH1C L hL u₁ hu₁
    let W₂ := embH1C L hL w₂ hw₂
    let W₁ := embH1C L hL w₁ hw₁
    let U₂ := embH1C L hL u₂ hu₂
    let H₁ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) U₁
    let H₂ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) U₂
    ∫ x in boxSetND b3 L,
        (-(∑ k : Fin 3, ((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
            dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
          ((∑ k : Fin 3, ((b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2) : ℝ) : ℂ) *
            (v₁ x * v₂ x)) =
      h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂ -
        h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2) := by
  intro hγ₁_pos hγ₂_pos u₁ w₂ w₁ u₂ hu₁ hw₂ hw₁ hu₂ U₁ W₂ W₁ U₂ H₁ H₂
  let V₁ : H1Box3C L := embH1C L hL v₁ (hv₁.of_le (by norm_num))
  let V₂ : H1Box3C L := embH1C L hL v₂ (hv₂.of_le (by norm_num))
  -- Compact-support boundary-trace agreement: embH1C ((√γ)⁻¹ v) - embH1C v ∈ H10Box3C
  have htrace_diff : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x)
      (hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R)
      {v : R3 → ℂ} (hv : ContDiff ℝ 1 v)
      (hu : ContDiff ℝ 1 (fun x => (realCondSqrt γ x)⁻¹ * v x)),
      (embH1C L hL (fun x => (realCondSqrt γ x)⁻¹ * v x) hu).1 - (embH1C L hL v hv).1 ∈
        H10Box3 L hL ∧
      (embH1C L hL (fun x => (realCondSqrt γ x)⁻¹ * v x) hu).2 - (embH1C L hL v hv).2 ∈
        H10Box3 L hL := by
    intro γ hγ hγ_pos hsupp v hv hu
    have hzero : ∀ x : R3, R < ‖x‖ → (realCondSqrt γ x)⁻¹ * v x - v x = 0 := fun x hx => by
      have hnot : x ∉ tsupport (fun z => γ z - 1) := fun h => by
        have hm := hsupp h; rw [Metric.mem_closedBall, dist_zero_right] at hm; linarith
      have h1 : γ x = 1 := by
        have h0 : γ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ z - 1) hnot
        linarith
      simp [realCondSqrt, h1]
    have hre_c1 : ContDiff ℝ 1 (fun x => ((realCondSqrt γ x)⁻¹ * v x).re) :=
      Complex.reCLM.contDiff.comp hu
    have him_c1 : ContDiff ℝ 1 (fun x => ((realCondSqrt γ x)⁻¹ * v x).im) :=
      Complex.imCLM.contDiff.comp hu
    have hvr_c1 : ContDiff ℝ 1 (fun x => (v x).re) := Complex.reCLM.contDiff.comp hv
    have hvi_c1 : ContDiff ℝ 1 (fun x => (v x).im) := Complex.imCLM.contDiff.comp hv
    constructor
    · change embH1 L hL _ hre_c1 - embH1 L hL _ hvr_c1 ∈ H10Box3 L hL
      rw [← embH1_sub hL hre_c1 hvr_c1]
      exact embH1_mem_H10Box3_of_C1_compact_support hL hR hRL (hre_c1.sub hvr_c1) fun x hx => by
        have h := congrArg Complex.re (hzero x hx)
        simpa [Pi.sub_apply] using h
    · change embH1 L hL _ him_c1 - embH1 L hL _ hvi_c1 ∈ H10Box3 L hL
      rw [← embH1_sub hL him_c1 hvi_c1]
      exact embH1_mem_H10Box3_of_C1_compact_support hL hR hRL (him_c1.sub hvi_c1) fun x hx => by
        have h := congrArg Complex.im (hzero x hx)
        simpa [Pi.sub_apply] using h
  obtain ⟨hU1V1_r, hU1V1_i⟩ := htrace_diff hγ₁ hγ₁_pos hsupp₁ (hv₁.of_le (by norm_num)) hu₁
  obtain ⟨hW2V2_r, hW2V2_i⟩ := htrace_diff hγ₁ hγ₁_pos hsupp₁ (hv₂.of_le (by norm_num)) hw₂
  obtain ⟨hW1V1_r, hW1V1_i⟩ := htrace_diff hγ₂ hγ₂_pos hsupp₂ (hv₁.of_le (by norm_num)) hw₁
  obtain ⟨hU2V2_r, hU2V2_i⟩ := htrace_diff hγ₂ hγ₂_pos hsupp₂ (hv₂.of_le (by norm_num)) hu₂
  -- Lift equality H₁ = lift(γ₁, V₁) and H₂ = lift(γ₂, V₂)
  have hH1_eq : H₁ = weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) V₁ := by
    exact Prod.ext
      (weakAnisoDirichletLift_congr_trace hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) hU1V1_r)
      (weakAnisoDirichletLift_congr_trace hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) hU1V1_i)
  have hH2_eq : H₂ = weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) V₂ := by
    exact Prod.ext
      (weakAnisoDirichletLift_congr_trace hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) hU2V2_r)
      (weakAnisoDirichletLift_congr_trace hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) hU2V2_i)
  -- DtN equality gives B_{γ₁}(H₁, W₂) = B_{γ₂}(W₁, H₂)
  have hsub_zero_1 : ∀ (a : H1Box3 L),
      (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ₁) a φ = 0) →
      ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
        h1AnisoBilin L (isoMat3 γ₁) a b₁ = h1AnisoBilin L (isoMat3 γ₁) a b₂ := by
    intro a ha b₁ b₂ hbm
    have h0 := ha (b₁ - b₂) hbm
    rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁)] at h0
    linarith
  have hsub_zero_2 : ∀ (a : H1Box3 L),
      (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ₂) a φ = 0) →
      ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
        h1AnisoBilin L (isoMat3 γ₂) a b₁ = h1AnisoBilin L (isoMat3 γ₂) a b₂ := by
    intro a ha b₁ b₂ hbm
    have h0 := ha (b₁ - b₂) hbm
    rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂)] at h0
    linarith
  have hpair1 : weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ V₁ V₂ =
      h1AnisoBilinC L (isoMat3 γ₁) H₁ W₂ := by
    have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) U₁.1
    have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) U₁.2
    unfold weakIsoDtNPairingC
    rw [← hH1_eq]
    unfold h1AnisoBilinC
    rw [← hsub_zero_1 H₁.1 hhar1 W₂.1 V₂.1 hW2V2_r,
      ← hsub_zero_1 H₁.2 hhar2 W₂.2 V₂.2 hW2V2_i,
      ← hsub_zero_1 H₁.1 hhar1 W₂.2 V₂.2 hW2V2_i,
      ← hsub_zero_1 H₁.2 hhar2 W₂.1 V₂.1 hW2V2_r]
  have hpair2 : weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ V₁ V₂ =
      h1AnisoBilinC L (isoMat3 γ₂) W₁ H₂ := by
    rw [weakIsoDtNPairingC_symm hL hc_min hγ₂.continuous hbnd₂ V₁ V₂]
    have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) U₂.1
    have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) U₂.2
    have hsym := fun a b => h1AnisoBilin_symm (L := L) (A := isoMat3 γ₂)
      (fun x => (isAnisoElliptic_isoMat3 hbnd₂ x).1) a b
    unfold weakIsoDtNPairingC
    rw [← hH2_eq]
    unfold h1AnisoBilinC
    rw [← hsub_zero_2 H₂.1 hhar1 W₁.1 V₁.1 hW1V1_r,
      ← hsub_zero_2 H₂.2 hhar2 W₁.2 V₁.2 hW1V1_i,
      ← hsub_zero_2 H₂.1 hhar1 W₁.2 V₁.2 hW1V1_i,
      ← hsub_zero_2 H₂.2 hhar2 W₁.1 V₁.1 hW1V1_r,
      hsym H₂.1 W₁.1, hsym H₂.2 W₁.2, hsym H₂.1 W₁.2, hsym H₂.2 W₁.1]
    exact congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) rfl (add_comm _ _)
  have hdtn_eq := weakIsoDtNPairingC_eq_of_hasEqualWeakH1 hL hc_min hγ₁.continuous hγ₂.continuous
    hbnd₁ hbnd₂ hdtn hv₁ hv₂
  have hlift_eq : h1AnisoBilinC L (isoMat3 γ₁) H₁ W₂ = h1AnisoBilinC L (isoMat3 γ₂) W₁ H₂ := by
    rw [← hpair1, ← hpair2]; exact hdtn_eq
  have hbilin_diff : h1AnisoBilinC L (isoMat3 γ₁) U₁ W₂ - h1AnisoBilinC L (isoMat3 γ₂) W₁ U₂ =
      h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂ -
        h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2) := by
    have h1 : h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂ =
        h1AnisoBilinC L (isoMat3 γ₁) U₁ W₂ - h1AnisoBilinC L (isoMat3 γ₁) H₁ W₂ := by
      unfold h1AnisoBilinC
      simp only [h1AnisoBilin_sub_left hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁)]
      push_cast; ring
    have h2 : h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2) =
        h1AnisoBilinC L (isoMat3 γ₂) W₁ U₂ - h1AnisoBilinC L (isoMat3 γ₂) W₁ H₂ := by
      unfold h1AnisoBilinC
      simp only [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂)]
      push_cast; ring
    rw [h1, h2, hlift_eq]; ring
  -- Expand classical bilinear difference on U₁, W₂ and W₁, U₂: ∇v₁ · ∇v₂ cancels pointwise!
  rw [← hbilin_diff,
    h1AnisoBilinC_embH1C hL (continuous_isoMat3 hγ₁.continuous) hu₁ hw₂,
    h1AnisoBilinC_embH1C hL (continuous_isoMat3 hγ₂.continuous) hw₁ hu₂]
  have hsingle : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x) (x : R3),
      (∑ i : Fin 3, ∑ j : Fin 3,
          anisoRealToC (isoMat3 γ) x i j *
            dirDeriv b3 i (fun z => (realCondSqrt γ z)⁻¹ * v₁ z) x *
            dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹ * v₂ z) x) =
        (∑ k : Fin 3, dirDeriv b3 k v₁ x * dirDeriv b3 k v₂ x) -
          (∑ k : Fin 3, (b3GradLog γ k x : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
          ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * (v₁ x * v₂ x) := by
    intro γ hγ hγ_pos x
    have hdiag : (∑ i : Fin 3, ∑ j : Fin 3,
        anisoRealToC (isoMat3 γ) x i j *
          dirDeriv b3 i (fun z => (realCondSqrt γ z)⁻¹ * v₁ z) x *
          dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹ * v₂ z) x) =
        ∑ k : Fin 3, (γ x : ℂ) *
          dirDeriv b3 k (fun z => (realCondSqrt γ z)⁻¹ * v₁ z) x *
          dirDeriv b3 k (fun z => (realCondSqrt γ z)⁻¹ * v₂ z) x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [anisoRealToC, isoMat3]
      · intro j _ hji; simp [anisoRealToC, isoMat3, hji.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hdiag]
    have hterm : ∀ k : Fin 3,
        (γ x : ℂ) *
          dirDeriv b3 k (fun z => (realCondSqrt γ z)⁻¹ * v₁ z) x *
          dirDeriv b3 k (fun z => (realCondSqrt γ z)⁻¹ * v₂ z) x =
        dirDeriv b3 k v₁ x * dirDeriv b3 k v₂ x -
          (b3GradLog γ k x : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x +
          ((b3GradLog γ k x) ^ 2 : ℝ) * (v₁ x * v₂ x) := fun k => by
      have hd1 := dirDeriv_mul b3 k
        ((contDiff_inv_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x)
        ((hv₁.of_le (by norm_num)).differentiable one_ne_zero x)
      have hd2 := dirDeriv_mul b3 k
        ((contDiff_inv_realCondSqrt_C1 hγ hγ_pos).differentiable one_ne_zero x)
        ((hv₂.of_le (by norm_num)).differentiable one_ne_zero x)
      have hdv12 := dirDeriv_mul b3 k
        ((hv₁.of_le (by norm_num)).differentiable one_ne_zero x)
        ((hv₂.of_le (by norm_num)).differentiable one_ne_zero x)
      have hsinv := dirDeriv_inv_realCondSqrt_C1 b3 k hγ hγ_pos x
      have hsq : (γ x : ℂ) * ((realCondSqrt γ x)⁻¹ * (realCondSqrt γ x)⁻¹) = 1 := by
        have hs2 : realCondSqrt γ x * realCondSqrt γ x = (γ x : ℂ) := by
          unfold realCondSqrt
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hγ_pos x).le]
        have hne := realCondSqrt_ne_zero hγ_pos x
        rw [← hs2]; field_simp [hne]
      rw [hd1, hd2, hsinv, hdv12]
      dsimp only [b3GradLog]
      rw [Complex.ofReal_pow]
      linear_combination (dirDeriv b3 k v₁ x * dirDeriv b3 k v₂ x -
        ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) *
          (dirDeriv b3 k v₁ x * v₂ x + v₁ x * dirDeriv b3 k v₂ x) +
        ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) ^ 2 * (v₁ x * v₂ x)) * hsq
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Complex.ofReal_sum, Finset.sum_mul]
  have hi_1 : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      anisoRealToC (isoMat3 γ₁) x i j * dirDeriv b3 i u₁ x * dirDeriv b3 j w₂ x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        ((Complex.continuous_ofReal.comp (continuous_isoMat3 hγ₁.continuous i j)).mul
          ((ContinuousLinearMap.apply ℝ ℂ (b3 i)).continuous.comp
            (hu₁.continuous_fderiv one_ne_zero))).mul
          ((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
            (hw₂.continuous_fderiv one_ne_zero)))
  have hi_2 : IntegrableOn (fun x => ∑ i : Fin 3, ∑ j : Fin 3,
      anisoRealToC (isoMat3 γ₂) x i j * dirDeriv b3 i w₁ x * dirDeriv b3 j u₂ x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ =>
        ((Complex.continuous_ofReal.comp (continuous_isoMat3 hγ₂.continuous i j)).mul
          ((ContinuousLinearMap.apply ℝ ℂ (b3 i)).continuous.comp
            (hw₁.continuous_fderiv one_ne_zero))).mul
          ((ContinuousLinearMap.apply ℝ ℂ (b3 j)).continuous.comp
            (hu₂.continuous_fderiv one_ne_zero)))
  rw [← integral_sub hi_1 hi_2]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  rw [hsingle hγ₁ hγ₁_pos x, hsingle hγ₂ hγ₂_pos x]
  simp only [Complex.ofReal_sum, Complex.ofReal_sub, Finset.sum_sub_distrib]
  have hda : (∑ k : Fin 3, ((b3GradLog γ₁ k x : ℂ) - (b3GradLog γ₂ k x : ℂ)) *
        dirDeriv b3 k (fun z => v₁ z * v₂ z) x) =
      (∑ k : Fin 3, (b3GradLog γ₁ k x : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) -
        ∑ k : Fin 3, (b3GradLog γ₂ k x : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hda]; ring

/-- `L²` and `H¹`-seminorm bounds on a finite-Fourier `τ`-shifted CGO remainder `ψ_F` from its
Bourgain `X_{ζ,τ}^{1/2}` energy bound. -/
private lemma ht_rem_l2_and_grad_bounds_3D (ξ : R3) {L s B_w : ℝ} (hL : 0 < L) (hs : 0 < s)
    (hs_xi : ‖ξ‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s) (θ : ℝ) {σ : ℝ} (hσ : σ ^ 2 = 1)
    {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hcw : ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2) :
    let b := rotFrame3D ξ θ
    let β := cgoBetaND ξ s
    (∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F c x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2)) ∧
    (∫ x in boxSetND b3 L, ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F c) x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) := by
  intro b β
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hc_sum : ∑ n ∈ F, ‖c n‖ ^ 2 ≤ (2 * L / (Real.pi * β)) * B_w ^ 2 := by
    calc ∑ n ∈ F, ‖c n‖ ^ 2
        = ∑ n ∈ F, ((htWeight3D ξ s θ σ L τ n)⁻¹) ^ 2 *
            ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ => by
            have hne := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
            field_simp [hne]
      _ ≤ ∑ n ∈ F, (2 * L / (Real.pi * β)) * ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have h1 := inv_htWeight3D_le ξ hs hL θ hσ hτ n
          calc ((htWeight3D ξ s θ σ L τ n)⁻¹) ^ 2
              ≤ (Real.sqrt (2 * L / (Real.pi * β))) ^ 2 :=
                pow_le_pow_left₀ (inv_nonneg.mpr (htWeight3D_pos ξ hs hL θ hσ hτ n).le) h1 2
            _ = 2 * L / (Real.pi * β) := Real.sq_sqrt (by positivity)
      _ = (2 * L / (Real.pi * β)) * ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * L / (Real.pi * β)) * B_w ^ 2 := mul_le_mul_of_nonneg_left hcw (by positivity)
  have hgrad_sum : ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2 ≤
      (32 * L * β / Real.pi) * B_w ^ 2 := by
    calc ∑ n ∈ F, ‖tauFreqVec3D b L τ n‖ ^ 2 * ‖c n‖ ^ 2
        = ∑ n ∈ F, (‖tauFreqVec3D b L τ n‖ / htWeight3D ξ s θ σ L τ n) ^ 2 *
            ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ => by
            have hne := (htWeight3D_pos ξ hs hL θ hσ hτ n).ne'
            field_simp [hne]
      _ ≤ ∑ n ∈ F, (32 * L * β / Real.pi) * ((htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2) := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          have h1 := norm_tauFreq_div_htWeight3D_le ξ hs hL hs_xi hs_L θ hσ hτ n
          calc _ ≤ (Real.sqrt (32 * L * β / Real.pi)) ^ 2 :=
                pow_le_pow_left₀
                  (div_nonneg (norm_nonneg _) (htWeight3D_pos ξ hs hL θ hσ hτ n).le) h1 2
            _ = 32 * L * β / Real.pi := Real.sq_sqrt (by positivity)
      _ = (32 * L * β / Real.pi) * ∑ n ∈ F, (htWeight3D ξ s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ (32 * L * β / Real.pi) * B_w ^ 2 := mul_le_mul_of_nonneg_left hcw (by positivity)
  constructor
  · exact (integral_norm_sq_tauFinRem3D_box_le b hL τ F c).trans
      (mul_le_mul_of_nonneg_left hc_sum (by positivity))
  · have hrot : (fun x => ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F c) x‖ ^ 2) =
        fun x => ∑ j : Fin 3, ‖dirDeriv b j (tauFinRem3D b L τ F c) x‖ ^ 2 :=
      funext fun x => sum_sq_norm_clm_orthonormal b3 b (fderiv ℝ (tauFinRem3D b L τ F c) x)
    rw [hrot]
    exact (integral_norm_sq_dirDeriv_tauFinRem3D_box_le b hL τ F c).trans
      (mul_le_mul_of_nonneg_left hgrad_sum (by positivity))

/-- Exact algebraic decomposition of the `C¹` distributional Alessandrini integral on a pair of
`τ`-shifted CGO waves `(v₁, v₂)` into
`distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀`
plus the four Haberman–Tataru remainder terms `I_A, I_B1, I_B2, I_C`. -/
private lemma distLiouvilleFourier3D_sub_decomp_3D {L s : ℝ} (ζ₀ : R3) (θ : ℝ) (τ : Fin 3 → ℝ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_pos : ∀ x, 0 < γ₁ x) (hγ₂_pos : ∀ x, 0 < γ₂ x)
    (F₁ F₂ : Finset (Fin 3 → ℤ)) (c₁ c₂ : (Fin 3 → ℤ) → ℂ) :
    let ξ := (2 * Real.pi) • ζ₀
    let b := rotFrame3D ξ θ
    let ψ₁ := tauFinRem3D b L τ F₁ c₁
    let ψ₂ := tauFinRem3D b L τ F₂ c₂
    let v₁ := tauFinWave3D ξ s θ 1 L τ F₁ c₁
    let v₂ := tauFinWave3D ξ s θ (-1) L τ F₂ c₂
    let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
    let da : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ₁ k x - b3GradLog γ₂ k x
    let dq : R3 → ℝ := fun x => ∑ k : Fin 3, ((b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2)
    (∫ x in boxSetND b3 L,
        (-(∑ k : Fin 3, ((da k x : ℝ) : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
          (dq x : ℂ) * (v₁ x * v₂ x))) =
      (distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀) +
      (∫ x in boxSetND b3 L,
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
          E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)) -
      (∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) -
      (∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) -
      (∫ x in boxSetND b3 L,
        ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := by
  intro ξ b ψ₁ ψ₂ v₁ v₂ E da dq
  let M_E : R3 →L[ℝ] ℂ := (-2 * Real.pi * Complex.I) • (Complex.ofRealCLM.comp (innerSL ℝ ζ₀))
  have hE_M : E = fun x => Complex.exp (M_E x) := funext fun x => by
    dsimp only [E, M_E]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ₀ x]
  have hE_c1 : ContDiff ℝ 1 E := by rw [hE_M]; exact Complex.contDiff_exp.comp M_E.contDiff
  have hdE : ∀ (k : Fin 3) (x : R3),
      dirDeriv b3 k E x = (-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x := fun k x => by
    have hfd : HasFDerivAt (fun y => Complex.exp (M_E y)) (Complex.exp (M_E x) • M_E) x := by
      have h1 := (Complex.hasDerivAt_exp (M_E x)).hasFDerivAt.restrictScalars ℝ
      exact (h1.comp x M_E.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun v => by simp [mul_comm])
    unfold dirDeriv
    rw [hE_M, hfd.fderiv, smul_apply, smul_eq_mul]
    dsimp only [M_E]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      innerSL_apply_apply, smul_eq_mul, real_inner_comm ζ₀ (b3 k)]
    ring
  have hv12_eq : (fun x => v₁ x * v₂ x) =
      fun x => E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := funext fun x => by
    dsimp only [v₁, v₂, tauFinWave3D]
    have hph : cgoPlaneWaveND (rotCgoVec3D ξ s θ 1) x *
        cgoPlaneWaveND (rotCgoVec3D ξ s θ (-1)) x = E x := by
      rw [cgoPlaneWaveND_rotCgoVec3D_mul]
      dsimp only [E, ξ]; congr 1
      rw [real_inner_smul_left, real_inner_comm ζ₀ x]; push_cast; ring
    calc cgoPlaneWaveND (rotCgoVec3D ξ s θ 1) x * (1 + ψ₁ x) *
          (cgoPlaneWaveND (rotCgoVec3D ξ s θ (-1)) x * (1 + ψ₂ x))
        = (cgoPlaneWaveND (rotCgoVec3D ξ s θ 1) x *
            cgoPlaneWaveND (rotCgoVec3D ξ s θ (-1)) x) * ((1 + ψ₁ x) * (1 + ψ₂ x)) := by ring
      _ = E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := by rw [hph]; ring
  have hda_c : ∀ k, Continuous (da k) := fun k =>
    (continuous_b3GradLog hγ₁ hγ₁_pos k).sub (continuous_b3GradLog hγ₂ hγ₂_pos k)
  have hdq_c : Continuous dq := continuous_finsetSum _ fun k _ =>
    ((continuous_b3GradLog hγ₁ hγ₁_pos k).pow 2).sub ((continuous_b3GradLog hγ₂ hγ₂_pos k).pow 2)
  have hψ₁_c : Continuous ψ₁ := (contDiff_tauFinRem3D b L τ F₁ c₁).continuous
  have hψ₂_c : Continuous ψ₂ := (contDiff_tauFinRem3D b L τ F₂ c₂).continuous
  have hdψ₁_c : ∀ k, Continuous (dirDeriv b3 k ψ₁) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₁ c₁).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hdψ₂_c : ∀ k, Continuous (dirDeriv b3 k ψ₂) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₂ c₂).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hI_dist_eq : distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀ =
      ∫ x in boxSetND b3 L,
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
          E x := by
    have h1 : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 1 γ) (hγ_pos : ∀ x, 0 < γ x),
        distLiouvilleFourier3D L γ ζ₀ =
          ∫ x in boxSetND b3 L,
            ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
                (b3GradLog γ k x : ℂ)) +
              ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ)) * E x := fun {γ} hγ hγ_pos => by
      unfold distLiouvilleFourier3D
      have hterm : ∀ k : Fin 3,
          (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
            ∫ x in boxSetND b3 L, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) * E x =
          ∫ x in boxSetND b3 L,
            ((2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ k x : ℂ)) * E x :=
          fun k => by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
        unfold b3GradLog; ring
      have hi_k : ∀ k : Fin 3, IntegrableOn (fun x =>
          ((2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ k x : ℂ)) * E x)
          (boxSetND b3 L) volume := fun k =>
        integrableOn_boxSetND_of_continuous b3 L
          ((continuous_const.mul (Complex.continuous_ofReal.comp
            (continuous_b3GradLog hγ hγ_pos k))).mul hE_c1.continuous)
      have hi_q : IntegrableOn (fun x =>
          ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * E x) (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
            (continuous_b3GradLog hγ hγ_pos k).pow 2)).mul hE_c1.continuous)
      have hsum : (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) * E x) =
          ∫ x in boxSetND b3 L, ∑ k : Fin 3,
            ((2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ k x : ℂ)) * E x := by
        rw [Finset.sum_congr rfl fun k _ => hterm k, ← integral_finsetSum _ fun k _ => hi_k k]
      change (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
          ∫ x in boxSetND b3 L, ((fderiv ℝ γ x (b3 k) / (2 * γ x) : ℝ) : ℂ) * E x) +
          ∫ x in boxSetND b3 L, ((∑ k : Fin 3, (b3GradLog γ k x) ^ 2 : ℝ) : ℂ) * E x = _
      rw [hsum, ← integral_add (integrable_finsetSum _ fun k _ => hi_k k) hi_q]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      rw [← Finset.sum_mul, add_mul]
    have hi1 : IntegrableOn (fun x =>
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₁ k x : ℂ)) +
          ((∑ k : Fin 3, (b3GradLog γ₁ k x) ^ 2 : ℝ) : ℂ)) * E x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((continuous_finsetSum _ fun k _ => continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_b3GradLog hγ₁ hγ₁_pos k))).add
          (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
            (continuous_b3GradLog hγ₁ hγ₁_pos k).pow 2))).mul hE_c1.continuous)
    have hi2 : IntegrableOn (fun x =>
        ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₂ k x : ℂ)) +
          ((∑ k : Fin 3, (b3GradLog γ₂ k x) ^ 2 : ℝ) : ℂ)) * E x) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_of_continuous b3 L
        (((continuous_finsetSum _ fun k _ => continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_b3GradLog hγ₂ hγ₂_pos k))).add
          (Complex.continuous_ofReal.comp (continuous_finsetSum _ fun k _ =>
            (continuous_b3GradLog hγ₂ hγ₂_pos k).pow 2))).mul hE_c1.continuous)
    rw [h1 hγ₁ hγ₁_pos, h1 hγ₂ hγ₂_pos, ← integral_sub hi1 hi2]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    dsimp only [da, dq]
    simp only [Complex.ofReal_sum, Complex.ofReal_sub, Finset.sum_sub_distrib]
    have hs : (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) *
          ((b3GradLog γ₁ k x : ℂ) - (b3GradLog γ₂ k x : ℂ))) =
        (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₁ k x : ℂ)) -
        (∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (b3GradLog γ₂ k x : ℂ)) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]; ring
  have hpt : ∀ x : R3,
      (-(∑ k : Fin 3, ((da k x : ℝ) : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
        (dq x : ℂ) * (v₁ x * v₂ x)) =
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) -
      (∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) -
      (∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) -
      (∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := fun x => by
    have hdv : ∀ k : Fin 3, dirDeriv b3 k (fun z => v₁ z * v₂ z) x =
        (-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x *
          (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
        E x * (dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := fun k => by
      rw [hv12_eq]
      have h1 : DifferentiableAt ℝ E x := hE_c1.differentiable one_ne_zero x
      have h2 : DifferentiableAt ℝ ψ₁ x := (contDiff_tauFinRem3D b L τ F₁ c₁).differentiable
        (by simp) x
      have h3 : DifferentiableAt ℝ ψ₂ x := (contDiff_tauFinRem3D b L τ F₂ c₂).differentiable
        (by simp) x
      have hd1 : DifferentiableAt ℝ (fun z => 1 + ψ₁ z) x :=
        (differentiableAt_const (1 : ℂ)).add h2
      have hd2 : DifferentiableAt ℝ (fun z => 1 + ψ₁ z + ψ₂ z) x := hd1.add h3
      have hd3 : DifferentiableAt ℝ (fun z => ψ₁ z * ψ₂ z) x := h2.mul h3
      have hsum_d : DifferentiableAt ℝ (fun z => 1 + ψ₁ z + ψ₂ z + ψ₁ z * ψ₂ z) x := hd2.add hd3
      rw [dirDeriv_mul b3 k h1 hsum_d, hdE k x]
      have hd_inner : dirDeriv b3 k (fun z => 1 + ψ₁ z + ψ₂ z + ψ₁ z * ψ₂ z) x =
          dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x) := by
        rw [dirDeriv_add b3 k hd2 hd3, dirDeriv_add b3 k hd1 h3,
          dirDeriv_add b3 k (differentiableAt_const (1 : ℂ)) h2,
          show dirDeriv b3 k (fun _ : R3 => (1 : ℂ)) x = 0 by
            unfold dirDeriv; rw [fderiv_const_apply]; rfl,
          zero_add, dirDeriv_mul b3 k h2 h3]
      rw [hd_inner]
    have hvx : v₁ x * v₂ x = E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) := congrFun hv12_eq x
    rw [hvx]
    simp_rw [hdv]
    have hsplit : (∑ k : Fin 3, (da k x : ℂ) *
          ((-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x *
            (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
          E x * (dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)))) =
        -(∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) *
          E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
        (∑ k : Fin 3, (da k x : ℂ) * E x * dirDeriv b3 k ψ₁ x) +
        (∑ k : Fin 3, (da k x : ℂ) * E x * dirDeriv b3 k ψ₂ x) +
        (∑ k : Fin 3, (da k x : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) := by
      have ht : ∀ k : Fin 3, (da k x : ℂ) *
          ((-2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * E x *
            (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
          E x * (dirDeriv b3 k ψ₁ x + dirDeriv b3 k ψ₂ x +
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x))) =
        ((-(2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) *
          E x * (1 + ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) +
        (da k x : ℂ) * E x * dirDeriv b3 k ψ₁ x) +
        (da k x : ℂ) * E x * dirDeriv b3 k ψ₂ x +
        (da k x : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x) := fun k => by ring
      rw [Finset.sum_congr rfl fun k _ => ht k, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_add_distrib]
      congr 3
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
      congr 2; exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]; ring
  have hi_dist : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (((continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_ofReal.comp (hda_c k))).add
        (Complex.continuous_ofReal.comp hdq_c)).mul hE_c1.continuous)
  have hi_A : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      ((((continuous_finsetSum _ fun k _ => continuous_const.mul
        (Complex.continuous_ofReal.comp (hda_c k))).add
        (Complex.continuous_ofReal.comp hdq_c)).mul hE_c1.continuous).mul
        ((hψ₁_c.add hψ₂_c).add (hψ₁_c.mul hψ₂_c)))
  have hi_B1k : ∀ k : Fin 3, IntegrableOn (fun x =>
      ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) (boxSetND b3 L) volume := fun k =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c1.continuous).mul (hdψ₁_c k))
  have hi_B2k : ∀ k : Fin 3, IntegrableOn (fun x =>
      ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) (boxSetND b3 L) volume := fun k =>
    integrableOn_boxSetND_of_continuous b3 L
      (((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c1.continuous).mul (hdψ₂_c k))
  have hi_B1 : IntegrableOn (fun x =>
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ => hi_B1k k
  have hi_B2 : IntegrableOn (fun x =>
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ => hi_B2k k
  have hi_C : IntegrableOn (fun x =>
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L (continuous_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c1.continuous).mul
        (((hdψ₁_c k).mul hψ₂_c).add (hψ₁_c.mul (hdψ₂_c k))))
  have hi_dA : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)) (boxSetND b3 L) volume := hi_dist.add hi_A
  have hi_dAB1 : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) -
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x)
      (boxSetND b3 L) volume := hi_dA.sub hi_B1
  have hi_dAB12 : IntegrableOn (fun x =>
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x +
      ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
        E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x) -
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x -
      ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x)
      (boxSetND b3 L) volume := hi_dAB1.sub hi_B2
  rw [setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => hpt x,
    integral_sub hi_dAB12 hi_C, integral_sub hi_dAB1 hi_B2, integral_sub hi_dA hi_B1,
    integral_add hi_dist hi_A, ← hI_dist_eq,
    integral_finsetSum _ fun k _ => hi_B1k k, integral_finsetSum _ fun k _ => hi_B2k k]

/-- Linear gradient pairing bound for Term B (`‖∑_k ∫ da_k E ∂_k ψ‖ ≤ 9 (2 L)³ M_g B_w`). -/
private lemma distLiouvilleFourier3D_termB_bound_3D {R L s M_g B_w : ℝ} (hL : 0 < L)
    (hRL : 2 * R < L) (hs : 0 < s) (hMg : 0 ≤ M_g) (hBw : 0 ≤ B_w) (ζ₀ : R3) (θ : ℝ)
    {σ : ℝ} (hσ : σ ^ 2 = 1) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hγ₁_pos : ∀ x, 0 < γ₁ x) (hγ₂_pos : ∀ x, 0 < γ₂ x)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    {F : Finset (Fin 3 → ℤ)} {c : (Fin 3 → ℤ) → ℂ}
    (hcw : ∑ n ∈ F, (htWeight3D ((2 * Real.pi) • ζ₀) s θ σ L τ n) ^ 2 * ‖c n‖ ^ 2 ≤ B_w ^ 2)
    (hgE : ∀ k : Fin 3,
      htEnergy3D ((2 * Real.pi) • ζ₀) s θ σ L τ
        (fun x => conj (((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (M_g ^ 2)) :
    ‖∑ k : Fin 3, ∫ x in boxSetND b3 L,
        ((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)) *
          dirDeriv b3 k (tauFinRem3D (rotFrame3D ((2 * Real.pi) • ζ₀) θ) L τ F c) x‖ ≤
      9 * (2 * L) ^ 3 * M_g * B_w := by
  set ξ := (2 * Real.pi) • ζ₀
  set b := rotFrame3D ξ θ
  set ψ := tauFinRem3D b L τ F c
  let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
  let da : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ₁ k x - b3GradLog γ₂ k x
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hda_c : ∀ k, Continuous (da k) := fun k =>
    (continuous_b3GradLog hγ₁ hγ₁_pos k).sub (continuous_b3GradLog hγ₂ hγ₂_pos k)
  have hdψ_b : ∀ j, Continuous (dirDeriv b j ψ) := fun j =>
    (ContinuousLinearMap.apply ℝ ℂ (b j)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F c).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hda_z : ∀ k x, x ∉ boxSetND b3 L → conj (((da k x : ℝ) : ℂ) * E x) = 0 := fun k x hx => by
    have hnot : R < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND hRL b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    dsimp only [da]
    rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp₁ k hnot,
      b3GradLog_eq_zero_of_notMem_closedBall hsupp₂ k hnot]
    simp
  have hterm : ∀ k : Fin 3,
      ‖∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x‖ ≤
        3 * (2 * L) ^ 3 * M_g * B_w := fun k => by
    have hrot : ∀ x : R3, dirDeriv b3 k ψ x =
        ∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) * dirDeriv b j ψ x := fun x => by
      unfold dirDeriv
      have hvec : b3 k = ∑ j : Fin 3, ⟪b j, b3 k⟫ • b j := by
        have h1 := (b.sum_repr (b3 k)).symm
        exact h1.trans (Finset.sum_congr rfl fun j _ => by rw [b.repr_apply_apply])
      conv_lhs => rw [hvec]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Complex.real_smul]
    have hint_eq : ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x =
        ∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) *
          ∫ x in boxSetND b3 L, conj (conj (((da k x : ℝ) : ℂ) * E x)) *
            dirDeriv b j ψ x := by
      have hcongr : ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x =
          ∫ x in boxSetND b3 L, ∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) *
            (conj (conj (((da k x : ℝ) : ℂ) * E x)) * dirDeriv b j ψ x) :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by
          rw [hrot x, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [starRingEnd_self_apply]; ring
      rw [hcongr, integral_finsetSum]
      · exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
      · intro j _
        exact integrableOn_boxSetND_of_continuous b3 L
          (continuous_const.mul
            ((Complex.continuous_conj.comp (Complex.continuous_conj.comp
              ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c))).mul (hdψ_b j)))
    rw [hint_eq]
    calc ‖∑ j : Fin 3, (⟪b j, b3 k⟫ : ℂ) *
            ∫ x in boxSetND b3 L, conj (conj (((da k x : ℝ) : ℂ) * E x)) *
              dirDeriv b j ψ x‖
        ≤ ∑ j : Fin 3, ‖(⟪b j, b3 k⟫ : ℂ) *
            ∫ x in boxSetND b3 L, conj (conj (((da k x : ℝ) : ℂ) * E x)) *
              dirDeriv b j ψ x‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, (2 * L) ^ 3 * M_g * B_w := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hcs : |⟪b j, b3 k⟫| ≤ 1 := by
            calc |⟪b j, b3 k⟫| ≤ ‖b j‖ * ‖b3 k‖ := abs_real_inner_le_norm _ _
              _ = 1 := by rw [b.orthonormal.1 j, b3.orthonormal.1 k, mul_one]
          have hlin := ht_linear_grad_pairing_bound_3D ξ hL hs hMg hBw θ hσ hτ
            (Complex.continuous_conj.comp ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c))
            (hda_z k) (hgE k) hcw j
          calc |⟪b j, b3 k⟫| * _ ≤ 1 * ((2 * L) ^ 3 * M_g * B_w) :=
                mul_le_mul hcs hlin (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
      _ = 3 * (2 * L) ^ 3 * M_g * B_w := by simp; ring
  calc ‖∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x‖
      ≤ ∑ k : Fin 3, ‖∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k : Fin 3, 3 * (2 * L) ^ 3 * M_g * B_w := Finset.sum_le_sum fun k _ => hterm k
    _ = 9 * (2 * L) ^ 3 * M_g * B_w := by simp; ring

/-- Quadratic gradient×remainder bound for Term C (`β` cancels completely!). -/
private lemma distLiouvilleFourier3D_termC_bound_3D {L M_a β B_w : ℝ} (hL : 0 < L)
    (hMa : 0 ≤ M_a) (hβ : 0 < β) (_hBw : 0 ≤ B_w) (ζ₀ : R3) (b : OrthonormalBasis (Fin 3) ℝ R3)
    (τ : Fin 3 → ℝ) {da : Fin 3 → R3 → ℝ} (hda_c : ∀ k, Continuous (da k))
    (hda_bd : ∀ x ∈ boxSetND b3 L, ∀ k : Fin 3, |da k x| ≤ M_a)
    (F₁ F₂ : Finset (Fin 3 → ℤ)) (c₁ c₂ : (Fin 3 → ℤ) → ℂ)
    (hL2_ψ₁ : ∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F₁ c₁ x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2))
    (hL2_ψ₂ : ∫ x in boxSetND b3 L, ‖tauFinRem3D b L τ F₂ c₂ x‖ ^ 2 ≤
      (2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2))
    (hL2_dψ₁ : ∫ x in boxSetND b3 L,
      ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F₁ c₁) x‖ ^ 2 ≤
        (2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2))
    (hL2_dψ₂ : ∫ x in boxSetND b3 L,
      ∑ k : Fin 3, ‖dirDeriv b3 k (tauFinRem3D b L τ F₂ c₂) x‖ ^ 2 ≤
        (2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) :
    let ψ₁ := tauFinRem3D b L τ F₁ c₁
    let ψ₂ := tauFinRem3D b L τ F₂ c₂
    let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
    ‖∫ x in boxSetND b3 L, ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ ≤
      2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
  intro ψ₁ ψ₂ E
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hE_norm : ∀ x : R3, ‖E x‖ = 1 := fun x => by
    dsimp only [E]
    have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have hψ₁_c : Continuous ψ₁ := (contDiff_tauFinRem3D b L τ F₁ c₁).continuous
  have hψ₂_c : Continuous ψ₂ := (contDiff_tauFinRem3D b L τ F₂ c₂).continuous
  have hdψ₁_c : ∀ k, Continuous (dirDeriv b3 k ψ₁) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₁ c₁).of_le (by simp)).continuous_fderiv one_ne_zero)
  have hdψ₂_c : ∀ k, Continuous (dirDeriv b3 k ψ₂) := fun k =>
    (ContinuousLinearMap.apply ℝ ℂ (b3 k)).continuous.comp
      (((contDiff_tauFinRem3D b L τ F₂ c₂).of_le (by simp)).continuous_fderiv one_ne_zero)
  let g1 : R3 → ℝ := fun x => Real.sqrt (∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖ ^ 2)
  let g2 : R3 → ℝ := fun x => Real.sqrt (∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖ ^ 2)
  have hg1_c : Continuous g1 := (continuous_finsetSum _ fun k _ => (hdψ₁_c k).norm.pow 2).sqrt
  have hg2_c : Continuous g2 := (continuous_finsetSum _ fun k _ => (hdψ₂_c k).norm.pow 2).sqrt
  have hsum_le_sqrt3 : ∀ f : Fin 3 → ℝ, (∀ k, 0 ≤ f k) →
      ∑ k : Fin 3, f k ≤ Real.sqrt 3 * Real.sqrt (∑ k : Fin 3, (f k) ^ 2) := fun f hf => by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_ofNat] at hcs
    have hrt := Real.sqrt_le_sqrt hcs
    rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ => hf k),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)] at hrt
    simpa using hrt
  have hpt : ∀ x ∈ boxSetND b3 L,
      ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ ≤
        (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖) := fun x hx => by
    have h1 : ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ ≤
        M_a * ((∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖) * ‖ψ₂ x‖ +
          (∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖) * ‖ψ₁ x‖) := by
      calc _ ≤ ∑ k : Fin 3, ‖((da k x : ℝ) : ℂ) * E x *
            (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ := norm_sum_le _ _
        _ ≤ ∑ k : Fin 3, M_a * (‖dirDeriv b3 k ψ₁ x‖ * ‖ψ₂ x‖ +
            ‖dirDeriv b3 k ψ₂ x‖ * ‖ψ₁ x‖) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x, mul_one]
            refine mul_le_mul (hda_bd x hx k) ?_ (norm_nonneg _) hMa
            calc _ ≤ ‖dirDeriv b3 k ψ₁ x * ψ₂ x‖ + ‖ψ₁ x * dirDeriv b3 k ψ₂ x‖ := norm_add_le _ _
              _ = ‖dirDeriv b3 k ψ₁ x‖ * ‖ψ₂ x‖ + ‖dirDeriv b3 k ψ₂ x‖ * ‖ψ₁ x‖ := by
                  rw [norm_mul, norm_mul, mul_comm ‖ψ₁ x‖]
        _ = M_a * ((∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖) * ‖ψ₂ x‖ +
            (∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖) * ‖ψ₁ x‖) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
    have h2 := hsum_le_sqrt3 (fun k => ‖dirDeriv b3 k ψ₁ x‖) (fun _ => norm_nonneg _)
    have h3 := hsum_le_sqrt3 (fun k => ‖dirDeriv b3 k ψ₂ x‖) (fun _ => norm_nonneg _)
    calc _ ≤ M_a * ((Real.sqrt 3 * g1 x) * ‖ψ₂ x‖ + (Real.sqrt 3 * g2 x) * ‖ψ₁ x‖) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
            (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) hMa)
      _ = (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖) := by ring
  have hprod_eq : Real.sqrt ((2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) *
      Real.sqrt ((2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2)) =
      (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hsq : ((2 * L) ^ 3 * ((32 * L * β / Real.pi) * B_w ^ 2)) *
        ((2 * L) ^ 3 * ((2 * L / (Real.pi * β)) * B_w ^ 2)) =
        ((2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2) ^ 2 := by
      field_simp [Real.pi_ne_zero, hβ.ne']; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hcs_1 : ∫ x in boxSetND b3 L, g1 x * ‖ψ₂ x‖ ≤
      (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
    have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box (L := L)
      hg1_c hψ₂_c.norm (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
    have hg1_sq : (fun x => (g1 x) ^ 2) = fun x => ∑ k : Fin 3, ‖dirDeriv b3 k ψ₁ x‖ ^ 2 :=
      funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hg1_sq] at h1
    exact h1.trans ((mul_le_mul (Real.sqrt_le_sqrt hL2_dψ₁) (Real.sqrt_le_sqrt hL2_ψ₂)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hprod_eq)
  have hcs_2 : ∫ x in boxSetND b3 L, g2 x * ‖ψ₁ x‖ ≤
      (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
    have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box (L := L)
      hg2_c hψ₁_c.norm (fun _ => Real.sqrt_nonneg _) (fun _ => norm_nonneg _)
    have hg2_sq : (fun x => (g2 x) ^ 2) = fun x => ∑ k : Fin 3, ‖dirDeriv b3 k ψ₂ x‖ ^ 2 :=
      funext fun x => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [hg2_sq] at h1
    exact h1.trans ((mul_le_mul (Real.sqrt_le_sqrt hL2_dψ₂) (Real.sqrt_le_sqrt hL2_ψ₁)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq hprod_eq)
  have hi_Cn : IntegrableOn (fun x =>
      ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
        (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (continuous_finsetSum _ fun k _ =>
      ((Complex.continuous_ofReal.comp (hda_c k)).mul hE_c).mul
        (((hdψ₁_c k).mul hψ₂_c).add (hψ₁_c.mul (hdψ₂_c k)))).norm
  have hi_g1 : IntegrableOn (fun x => g1 x * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hg1_c.mul hψ₂_c.norm)
  have hi_g2 : IntegrableOn (fun x => g2 x * ‖ψ₁ x‖) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_real_of_continuous b3 L (hg2_c.mul hψ₁_c.norm)
  have hi_g12 : IntegrableOn (fun x => (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖))
      (boxSetND b3 L) volume := (hi_g1.add hi_g2).const_mul _
  calc ‖∫ x in boxSetND b3 L, ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖
      ≤ ∫ x in boxSetND b3 L, ‖∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
          (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x in boxSetND b3 L, (Real.sqrt 3 * M_a) * (g1 x * ‖ψ₂ x‖ + g2 x * ‖ψ₁ x‖) :=
        setIntegral_mono_on hi_Cn hi_g12 (measurableSet_boxSetND b3 L) hpt
    _ = (Real.sqrt 3 * M_a) *
          ((∫ x in boxSetND b3 L, g1 x * ‖ψ₂ x‖) + (∫ x in boxSetND b3 L, g2 x * ‖ψ₁ x‖)) := by
        rw [integral_const_mul, integral_add hi_g1 hi_g2]
    _ ≤ (Real.sqrt 3 * M_a) *
          ((2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 +
            (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hcs_1 hcs_2) (by positivity)
    _ = _ := by ring

/-- **Haberman–Tataru `C¹` Fourier-Mode Error Decomposition:**
combines `c1_exact_weak_alessandrini_3D`, `distLiouvilleFourier3D_sub_decomp_3D`,
`distLiouvilleFourier3D_termB_bound_3D`, and `distLiouvilleFourier3D_termC_bound_3D` to bound
`‖distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀‖` by four explicit terms. -/
private lemma distLiouvilleFourier3D_sub_approx_3D {R L c_min C_max M₁ s B_w M_g ε_lift : ℝ}
    (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    (hM₁ : 0 ≤ M₁) (hs : 0 < s) (hBw : 0 ≤ B_w) (hMg : 0 ≤ M_g) (hε_lift : 0 ≤ ε_lift)
    (ζ₀ : R3) (hs_xi : ‖(2 * Real.pi) • ζ₀‖ ≤ s) (hs_L : Real.pi / (8 * L) ≤ s)
    (hβ_L : 2 * L / Real.pi ≤ cgoBetaND ((2 * Real.pi) • ζ₀) s)
    (θ : ℝ) {τ : Fin 3 → ℝ} (hτ : τ ∈ tauBox3D L)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hγ₂_grad : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂))
    {F₁ F₂ : Finset (Fin 3 → ℤ)} {c₁ c₂ : (Fin 3 → ℤ) → ℂ}
    (hc₁_w : ∑ n ∈ F₁, (htWeight3D ((2 * Real.pi) • ζ₀) s θ 1 L τ n) ^ 2 * ‖c₁ n‖ ^ 2 ≤ B_w ^ 2)
    (hc₂_w : ∑ n ∈ F₂, (htWeight3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ n) ^ 2 * ‖c₂ n‖ ^ 2 ≤
      B_w ^ 2)
    (hg_E1 : ∀ k : Fin 3,
      htEnergy3D ((2 * Real.pi) • ζ₀) s θ 1 L τ
        (fun x => conj (((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (M_g ^ 2))
    (hg_E2 : ∀ k : Fin 3,
      htEnergy3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ
        (fun x => conj (((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)))) ≤
        ENNReal.ofReal (M_g ^ 2))
    (hlift₁ :
      have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
      let v₁ := tauFinWave3D ((2 * Real.pi) • ζ₀) s θ 1 L τ F₁ c₁
      let u₁ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
      have hu₁ : ContDiff ℝ 1 u₁ :=
        (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul
          ((contDiff_tauFinWave3D ((2 * Real.pi) • ζ₀) s θ 1 L τ F₁ c₁).of_le (by norm_num))
      let U₁ := embH1C L hL u₁ hu₁
      let H₁ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) U₁
      h1GradNormSqC L (U₁.1 - H₁.1, U₁.2 - H₁.2) ≤ ε_lift ^ 2)
    (hlift₂ :
      have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
      let v₂ := tauFinWave3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ F₂ c₂
      let u₂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₂ x
      have hu₂ : ContDiff ℝ 1 u₂ :=
        (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul
          ((contDiff_tauFinWave3D ((2 * Real.pi) • ζ₀) s θ (-1) L τ F₂ c₂).of_le (by norm_num))
      let U₂ := embH1C L hL u₂ hu₂
      let H₂ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) U₂
      h1GradNormSqC L (U₂.1 - H₂.1, U₂.2 - H₂.2) ≤ ε_lift ^ 2) :
    let ξ := (2 * Real.pi) • ζ₀
    let β := cgoBetaND ξ s
    let ρ_sq := (2 * L / (Real.pi * β)) * B_w ^ 2
    let G_sq := (32 * L * β / Real.pi) * B_w ^ 2
    let G_bd := ((3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + ρ_sq)) +
      (2 / c_min) * (2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq))) *
      Real.exp (Real.sqrt 3 * L * β)
    let M_a := M₁ / c_min
    let M_q0 := 6 * (M₁ / (2 * c_min)) ^ 2
    let W₀ := 2 * Real.pi * ‖ζ₀‖ * (3 * M_a) + M_q0
    ‖distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀‖ ≤
      4 * C_max * Real.sqrt G_bd * ε_lift +
      W₀ * (2 * L) ^ 3 * (2 * B_w + B_w ^ 2) * Real.sqrt (2 * L / (Real.pi * β)) +
      18 * (2 * L) ^ 3 * M_g * B_w +
      2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 := by
  intro ξ β ρ_sq G_sq G_bd M_a M_q0 W₀
  set b := rotFrame3D ξ θ
  have hβ : 0 < β := cgoBetaND_pos ξ hs
  have hσ1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσ2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hC_max : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set ψ₁ := tauFinRem3D b L τ F₁ c₁
  set ψ₂ := tauFinRem3D b L τ F₂ c₂
  set v₁ := tauFinWave3D ξ s θ 1 L τ F₁ c₁
  set v₂ := tauFinWave3D ξ s θ (-1) L τ F₂ c₂
  have hv₁ : ContDiff ℝ 2 v₁ := contDiff_tauFinWave3D ξ s θ 1 L τ F₁ c₁
  have hv₂ : ContDiff ℝ 2 v₂ := contDiff_tauFinWave3D ξ s θ (-1) L τ F₂ c₂
  let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hE_norm : ∀ x : R3, ‖E x‖ = 1 := fun x => by
    dsimp only [E]
    have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  let da : Fin 3 → R3 → ℝ := fun k x => b3GradLog γ₁ k x - b3GradLog γ₂ k x
  let dq : R3 → ℝ := fun x => ∑ k : Fin 3, ((b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2)
  have hda_c : ∀ k, Continuous (da k) := fun k =>
    (continuous_b3GradLog hγ₁ hγ₁_pos k).sub (continuous_b3GradLog hγ₂ hγ₂_pos k)
  have hdq_c : Continuous dq := continuous_finsetSum _ fun k _ =>
    ((continuous_b3GradLog hγ₁ hγ₁_pos k).pow 2).sub ((continuous_b3GradLog hγ₂ hγ₂_pos k).pow 2)
  have hda_bd : ∀ x ∈ boxSetND b3 L, ∀ k : Fin 3, |da k x| ≤ M_a := fun x hx k => by
    have h1 : |b3GradLog γ₁ k x| ≤ M₁ / (2 * c_min) := by
      unfold b3GradLog
      rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₁_pos x))]
      exact div_le_div₀ hM₁ (hγ₁_grad x hx k) (by positivity)
        (mul_le_mul_of_nonneg_left (hbnd₁ x).1 zero_le_two)
    have h2 : |b3GradLog γ₂ k x| ≤ M₁ / (2 * c_min) := by
      unfold b3GradLog
      rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₂_pos x))]
      exact div_le_div₀ hM₁ (hγ₂_grad x hx k) (by positivity)
        (mul_le_mul_of_nonneg_left (hbnd₂ x).1 zero_le_two)
    calc |da k x| ≤ |b3GradLog γ₁ k x| + |b3GradLog γ₂ k x| := abs_sub _ _
      _ ≤ M₁ / (2 * c_min) + M₁ / (2 * c_min) := add_le_add h1 h2
      _ = M_a := by dsimp only [M_a]; ring
  have hdq_bd : ∀ x ∈ boxSetND b3 L, |dq x| ≤ M_q0 := fun x hx => by
    have hterm : ∀ k : Fin 3, |(b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2| ≤
        2 * (M₁ / (2 * c_min)) ^ 2 := fun k => by
      have h1 : |b3GradLog γ₁ k x| ≤ M₁ / (2 * c_min) := by
        unfold b3GradLog
        rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₁_pos x))]
        exact div_le_div₀ hM₁ (hγ₁_grad x hx k) (by positivity)
          (mul_le_mul_of_nonneg_left (hbnd₁ x).1 zero_le_two)
      have h2 : |b3GradLog γ₂ k x| ≤ M₁ / (2 * c_min) := by
        unfold b3GradLog
        rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₂_pos x))]
        exact div_le_div₀ hM₁ (hγ₂_grad x hx k) (by positivity)
          (mul_le_mul_of_nonneg_left (hbnd₂ x).1 zero_le_two)
      calc |(b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2|
          ≤ |(b3GradLog γ₁ k x) ^ 2| + |(b3GradLog γ₂ k x) ^ 2| := abs_sub _ _
        _ = |b3GradLog γ₁ k x| ^ 2 + |b3GradLog γ₂ k x| ^ 2 := by rw [abs_pow, abs_pow]
        _ ≤ (M₁ / (2 * c_min)) ^ 2 + (M₁ / (2 * c_min)) ^ 2 :=
            add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2) (pow_le_pow_left₀ (abs_nonneg _) h2 2)
        _ = 2 * (M₁ / (2 * c_min)) ^ 2 := by ring
    calc |dq x| ≤ ∑ k : Fin 3, |(b3GradLog γ₁ k x) ^ 2 - (b3GradLog γ₂ k x) ^ 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin 3, 2 * (M₁ / (2 * c_min)) ^ 2 := Finset.sum_le_sum fun k _ => hterm k
      _ = M_q0 := by simp [M_q0]; ring
  obtain ⟨hL2_ψ₁, hL2_dψ₁⟩ := ht_rem_l2_and_grad_bounds_3D ξ hL hs hs_xi hs_L θ hσ1 hτ hc₁_w
  obtain ⟨hL2_ψ₂, hL2_dψ₂⟩ := ht_rem_l2_and_grad_bounds_3D ξ hL hs hs_xi hs_L θ hσ2 hτ hc₂_w
  have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus_any b hL
      (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [Measure.real] using h1
  have haless := c1_exact_weak_alessandrini_3D hL hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂
    hbnd₁ hbnd₂ hdtn hv₁ hv₂
  have hdecomp := distLiouvilleFourier3D_sub_decomp_3D (L := L) (s := s) ζ₀ θ τ
    hγ₁ hγ₂ hγ₁_pos hγ₂_pos F₁ F₂ c₁ c₂
  let I_dist : ℂ := distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀
  let I_A : ℂ := ∫ x in boxSetND b3 L,
    ((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) + (dq x : ℂ)) *
      E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)
  let I_B1 : ℂ := ∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₁ x
  let I_B2 : ℂ := ∑ k : Fin 3, ∫ x in boxSetND b3 L, ((da k x : ℝ) : ℂ) * E x * dirDeriv b3 k ψ₂ x
  let I_C : ℂ := ∫ x in boxSetND b3 L,
    ∑ k : Fin 3, ((da k x : ℝ) : ℂ) * E x *
      (dirDeriv b3 k ψ₁ x * ψ₂ x + ψ₁ x * dirDeriv b3 k ψ₂ x)
  let I_L : ℂ := ∫ x in boxSetND b3 L,
    (-(∑ k : Fin 3, ((da k x : ℝ) : ℂ) * dirDeriv b3 k (fun z => v₁ z * v₂ z) x) +
      (dq x : ℂ) * (v₁ x * v₂ x))
  have hdecomp' : I_L = I_dist + I_A - I_B1 - I_B2 - I_C := hdecomp
  have hψ₁_c : Continuous ψ₁ := (contDiff_tauFinRem3D b L τ F₁ c₁).continuous
  have hψ₂_c : Continuous ψ₂ := (contDiff_tauFinRem3D b L τ F₂ c₂).continuous
  -- Bound 1: Lift error
  have hbound_L : ‖I_L‖ ≤ 4 * C_max * Real.sqrt G_bd * ε_lift := by
    change ‖∫ x in boxSetND b3 L, _‖ ≤ _
    rw [haless]
    let u₁ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
    let w₂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₂ x
    let w₁ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₁ x
    let u₂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₂ x
    have hu₁ : ContDiff ℝ 1 u₁ :=
      (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul (hv₁.of_le (by norm_num))
    have hw₂ : ContDiff ℝ 1 w₂ :=
      (contDiff_inv_realCondSqrt_C1 hγ₁ hγ₁_pos).mul (hv₂.of_le (by norm_num))
    have hw₁ : ContDiff ℝ 1 w₁ :=
      (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul (hv₁.of_le (by norm_num))
    have hu₂ : ContDiff ℝ 1 u₂ :=
      (contDiff_inv_realCondSqrt_C1 hγ₂ hγ₂_pos).mul (hv₂.of_le (by norm_num))
    let U₁ := embH1C L hL u₁ hu₁
    let W₂ := embH1C L hL w₂ hw₂
    let W₁ := embH1C L hL w₁ hw₁
    let U₂ := embH1C L hL u₂ hu₂
    let H₁ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) U₁
    let H₂ := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) U₂
    have hW2_bd : h1GradNormSqC L W₂ ≤ G_bd :=
      tau_fin_wave_h1_grad_bound_3D ξ hL hs hc_min hM₁ hBw hs_xi hs_L θ hσ2 hτ hγ₁ hbnd₁
        hγ₁_grad hc₂_w
    have hW1_bd : h1GradNormSqC L W₁ ≤ G_bd :=
      tau_fin_wave_h1_grad_bound_3D ξ hL hs hc_min hM₁ hBw hs_xi hs_L θ hσ1 hτ hγ₂ hbnd₂
        hγ₂_grad hc₁_w
    have hb1 := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂
    have hb2 := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)
    have hrt1 : Real.sqrt (h1GradNormSqC L (U₁.1 - H₁.1, U₁.2 - H₁.2)) ≤ ε_lift := by
      calc _ ≤ Real.sqrt (ε_lift ^ 2) := Real.sqrt_le_sqrt hlift₁
        _ = ε_lift := Real.sqrt_sq hε_lift
    have hrt2 : Real.sqrt (h1GradNormSqC L (U₂.1 - H₂.1, U₂.2 - H₂.2)) ≤ ε_lift := by
      calc _ ≤ Real.sqrt (ε_lift ^ 2) := Real.sqrt_le_sqrt hlift₂
        _ = ε_lift := Real.sqrt_sq hε_lift
    have hterm1 : ‖h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂‖ ≤
        2 * C_max * Real.sqrt G_bd * ε_lift := by
      calc _ ≤ 2 * C_max * Real.sqrt (h1GradNormSqC L (U₁.1 - H₁.1, U₁.2 - H₁.2)) *
            Real.sqrt (h1GradNormSqC L W₂) := hb1
        _ ≤ 2 * C_max * ε_lift * Real.sqrt G_bd :=
            mul_le_mul (mul_le_mul_of_nonneg_left hrt1 (by positivity))
              (Real.sqrt_le_sqrt hW2_bd) (Real.sqrt_nonneg _) (by positivity)
        _ = _ := by ring
    have hterm2 : ‖h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)‖ ≤
        2 * C_max * Real.sqrt G_bd * ε_lift := by
      calc _ ≤ 2 * C_max * Real.sqrt (h1GradNormSqC L W₁) *
            Real.sqrt (h1GradNormSqC L (U₂.1 - H₂.1, U₂.2 - H₂.2)) := hb2
        _ ≤ 2 * C_max * Real.sqrt G_bd * ε_lift :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW1_bd) (by positivity))
              hrt2 (Real.sqrt_nonneg _) (by positivity)
    calc ‖h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂ -
            h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)‖
        ≤ ‖h1AnisoBilinC L (isoMat3 γ₁) (U₁.1 - H₁.1, U₁.2 - H₁.2) W₂‖ +
          ‖h1AnisoBilinC L (isoMat3 γ₂) W₁ (U₂.1 - H₂.1, U₂.2 - H₂.2)‖ := norm_sub_le _ _
      _ ≤ 2 * C_max * Real.sqrt G_bd * ε_lift + 2 * C_max * Real.sqrt G_bd * ε_lift :=
          add_le_add hterm1 hterm2
      _ = 4 * C_max * Real.sqrt G_bd * ε_lift := by ring
  -- Bound 2: Term A
  have hbound_A : ‖I_A‖ ≤
      W₀ * (2 * L) ^ 3 * (2 * B_w + B_w ^ 2) * Real.sqrt (2 * L / (Real.pi * β)) := by
    have hW_pt : ∀ x ∈ boxSetND b3 L,
        ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
          (dq x : ℂ)) * E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)‖ ≤
          W₀ * (1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) := fun x hx => by
      rw [norm_mul, norm_mul, hE_norm x, mul_one]
      have hw : ‖(∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
            (dq x : ℂ)‖ ≤ W₀ := by
        have hs : ‖∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)‖ ≤
            2 * Real.pi * ‖ζ₀‖ * (3 * M_a) := by
          calc _ ≤ ∑ k : Fin 3, ‖(2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _k : Fin 3, 2 * Real.pi * ‖ζ₀‖ * M_a := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                  Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one,
                  Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
                have hcs : |⟪b3 k, ζ₀⟫| ≤ ‖ζ₀‖ := by
                  calc |⟪b3 k, ζ₀⟫| ≤ ‖b3 k‖ * ‖ζ₀‖ := abs_real_inner_le_norm _ _
                    _ = ‖ζ₀‖ := by rw [b3.orthonormal.1 k, one_mul]
                exact mul_le_mul (mul_le_mul_of_nonneg_left hcs (by positivity))
                  (hda_bd x hx k) (abs_nonneg _) (by positivity)
            _ = 2 * Real.pi * ‖ζ₀‖ * (3 * M_a) := by simp; ring
        have hq : ‖(dq x : ℂ)‖ ≤ M_q0 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hdq_bd x hx
        exact (norm_add_le _ _).trans (add_le_add hs hq)
      have hψ : ‖ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x‖ ≤ 1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by
        calc _ ≤ ‖ψ₁ x + ψ₂ x‖ + ‖ψ₁ x * ψ₂ x‖ := norm_add_le _ _
          _ ≤ (‖ψ₁ x‖ + ‖ψ₂ x‖) + ‖ψ₁ x‖ * ‖ψ₂ x‖ := by
              rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by ring
      exact mul_le_mul hw hψ (norm_nonneg _) (by dsimp only [W₀, M_a, M_q0]; positivity)
    have hi_norm : IntegrableOn (fun x =>
        ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
          (dq x : ℂ)) * E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L
        ((((continuous_finsetSum _ fun k _ => continuous_const.mul
          (Complex.continuous_ofReal.comp (hda_c k))).add
          (Complex.continuous_ofReal.comp hdq_c)).mul hE_c).mul
          ((hψ₁_c.add hψ₂_c).add (hψ₁_c.mul hψ₂_c))).norm
    have hi_p1 : IntegrableOn (fun x => (1 : ℝ) * ‖ψ₁ x‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hψ₁_c.norm)
    have hi_p2 : IntegrableOn (fun x => (1 : ℝ) * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hψ₂_c.norm)
    have hi_p12 : IntegrableOn (fun x => ‖ψ₁ x‖ * ‖ψ₂ x‖) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L (hψ₁_c.norm.mul hψ₂_c.norm)
    have hcs1 : ∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₁ x‖ ≤
        (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
      have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box (L := L)
        continuous_const hψ₁_c.norm (fun _ => zero_le_one) (fun _ => norm_nonneg _)
      have h1sq : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 ≤ (2 * L) ^ 3 := by
        simpa [one_pow] using hvol
      calc _ ≤ Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3 * ρ_sq) :=
            h1.trans (mul_le_mul (Real.sqrt_le_sqrt h1sq) (Real.sqrt_le_sqrt hL2_ψ₁)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
            rw [Real.sqrt_mul (by positivity), ← mul_assoc,
              Real.mul_self_sqrt (by positivity),
              show ρ_sq = (2 * L / (Real.pi * β)) * B_w ^ 2 from rfl,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hBw]; ring
    have hcs2 : ∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₂ x‖ ≤
        (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
      have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box (L := L)
        continuous_const hψ₂_c.norm (fun _ => zero_le_one) (fun _ => norm_nonneg _)
      have h1sq : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 ≤ (2 * L) ^ 3 := by
        simpa [one_pow] using hvol
      calc _ ≤ Real.sqrt ((2 * L) ^ 3) * Real.sqrt ((2 * L) ^ 3 * ρ_sq) :=
            h1.trans (mul_le_mul (Real.sqrt_le_sqrt h1sq) (Real.sqrt_le_sqrt hL2_ψ₂)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w := by
            rw [Real.sqrt_mul (by positivity), ← mul_assoc,
              Real.mul_self_sqrt (by positivity),
              show ρ_sq = (2 * L / (Real.pi * β)) * B_w ^ 2 from rfl,
              Real.sqrt_mul (by positivity), Real.sqrt_sq hBw]; ring
    have hcs12 : ∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖ ≤
        (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w ^ 2 := by
      have h1 := setIntegral_mul_le_sqrt_mul_sqrt_box (L := L)
        hψ₁_c.norm hψ₂_c.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have ht_le1 : 2 * L / (Real.pi * β) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have h2 := mul_le_mul_of_nonneg_left hβ_L Real.pi_pos.le
        rwa [mul_div_cancel₀ _ Real.pi_ne_zero] at h2
      have ht_le_sqrt : 2 * L / (Real.pi * β) ≤ Real.sqrt (2 * L / (Real.pi * β)) := by
        have hsq : (2 * L / (Real.pi * β)) ^ 2 ≤ 2 * L / (Real.pi * β) := by
          nlinarith [show (0 : ℝ) ≤ 2 * L / (Real.pi * β) by positivity]
        calc 2 * L / (Real.pi * β)
            = Real.sqrt ((2 * L / (Real.pi * β)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt (2 * L / (Real.pi * β)) := Real.sqrt_le_sqrt hsq
      calc _ ≤ Real.sqrt ((2 * L) ^ 3 * ρ_sq) * Real.sqrt ((2 * L) ^ 3 * ρ_sq) :=
            h1.trans (mul_le_mul (Real.sqrt_le_sqrt hL2_ψ₁) (Real.sqrt_le_sqrt hL2_ψ₂)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (2 * L) ^ 3 * (2 * L / (Real.pi * β)) * B_w ^ 2 := by
            rw [Real.mul_self_sqrt (by dsimp only [ρ_sq]; positivity)]; dsimp only [ρ_sq]; ring
        _ ≤ (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w ^ 2 := by gcongr
    have hW0_nn : 0 ≤ W₀ := by dsimp only [W₀, M_a, M_q0]; positivity
    have hi_p12_sum : IntegrableOn (fun x => (1 : ℝ) * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖)
        (boxSetND b3 L) volume := hi_p1.add hi_p2
    have hi_p_all : IntegrableOn (fun x => W₀ * (1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖))
        (boxSetND b3 L) volume := (hi_p12_sum.add hi_p12).const_mul W₀
    calc ‖I_A‖ ≤ ∫ x in boxSetND b3 L,
          ‖((∑ k : Fin 3, (2 * Real.pi * Complex.I * (⟪b3 k, ζ₀⟫ : ℂ)) * (da k x : ℂ)) +
            (dq x : ℂ)) * E x * (ψ₁ x + ψ₂ x + ψ₁ x * ψ₂ x)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in boxSetND b3 L, W₀ * (1 * ‖ψ₁ x‖ + 1 * ‖ψ₂ x‖ + ‖ψ₁ x‖ * ‖ψ₂ x‖) :=
          setIntegral_mono_on hi_norm hi_p_all (measurableSet_boxSetND b3 L) hW_pt
      _ = W₀ * ((∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₁ x‖) +
            (∫ x in boxSetND b3 L, (1 : ℝ) * ‖ψ₂ x‖) +
            (∫ x in boxSetND b3 L, ‖ψ₁ x‖ * ‖ψ₂ x‖)) := by
          rw [integral_const_mul, integral_add hi_p12_sum hi_p12, integral_add hi_p1 hi_p2]
      _ ≤ W₀ * ((2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w +
            (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w +
            (2 * L) ^ 3 * Real.sqrt (2 * L / (Real.pi * β)) * B_w ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add hcs1 hcs2) hcs12) hW0_nn
      _ = _ := by ring
  -- Bounds 3 & 4: Terms B₁, B₂, C
  have hbound_B1 : ‖I_B1‖ ≤ 9 * (2 * L) ^ 3 * M_g * B_w :=
    distLiouvilleFourier3D_termB_bound_3D hL hRL hs hMg hBw ζ₀ θ hσ1 hτ hγ₁ hγ₂
      hγ₁_pos hγ₂_pos hsupp₁ hsupp₂ hc₁_w hg_E1
  have hbound_B2 : ‖I_B2‖ ≤ 9 * (2 * L) ^ 3 * M_g * B_w :=
    distLiouvilleFourier3D_termB_bound_3D hL hRL hs hMg hBw ζ₀ θ hσ2 hτ hγ₁ hγ₂
      hγ₁_pos hγ₂_pos hsupp₁ hsupp₂ hc₂_w hg_E2
  have hbound_C : ‖I_C‖ ≤
      2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B_w ^ 2 :=
    distLiouvilleFourier3D_termC_bound_3D hL (by dsimp only [M_a]; positivity) hβ hBw ζ₀ b τ
      hda_c hda_bd F₁ F₂ c₁ c₂ hL2_ψ₁ hL2_ψ₂ hL2_dψ₁ hL2_dψ₂
  have hrearr : I_dist = I_L - I_A + I_B1 + I_B2 + I_C := by rw [hdecomp']; ring
  change ‖I_dist‖ ≤ _
  rw [hrearr]
  have htri : ‖I_L - I_A + I_B1 + I_B2 + I_C‖ ≤ ‖I_L‖ + ‖I_A‖ + ‖I_B1‖ + ‖I_B2‖ + ‖I_C‖ := by
    calc _ ≤ ‖I_L - I_A + I_B1 + I_B2‖ + ‖I_C‖ := norm_add_le _ _
      _ ≤ (‖I_L - I_A + I_B1‖ + ‖I_B2‖) + ‖I_C‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖I_L - I_A‖ + ‖I_B1‖) + ‖I_B2‖) + ‖I_C‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (((‖I_L‖ + ‖I_A‖) + ‖I_B1‖) + ‖I_B2‖) + ‖I_C‖ :=
          add_le_add (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl) le_rfl
  linarith only [htri, hbound_L, hbound_A, hbound_B1, hbound_B2, hbound_C]

/-- **Haberman–Tataru Pointwise Distributional Liouville Fourier Equality:**
from `HasEqualWeakH1AnisoDtN` for two `ContDiff ℝ 1` conductivities `γ₁, γ₂`, establishes
`distLiouvilleFourier3D L γ₁ ζ₀ = distLiouvilleFourier3D L γ₂ ζ₀` for every frequency `ζ₀ : ℝ³`
via pure-`C⁰` uniform mollification, averaged Bourgain `X_{ζ,τ}^{1/2}` energy pigeonholing,
exact `C¹` quasimode construction, and the zero-mollification `C¹` weak Alessandrini identity. -/
private lemma distLiouvilleFourier3D_eq_of_dtn_3D {R L c_min C_max M₁ : ℝ} (hL : 0 < L)
    (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min) (hM₁_nn : 0 ≤ M₁)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hγ₁_grad_all : ∀ (x : R3) (j : Fin 3), |fderiv ℝ γ₁ x (b3 j)| ≤ M₁)
    (hγ₂_grad_all : ∀ (x : R3) (j : Fin 3), |fderiv ℝ γ₂ x (b3 j)| ≤ M₁)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂))
    (ζ₀ : R3) :
    distLiouvilleFourier3D L γ₁ ζ₀ = distLiouvilleFourier3D L γ₂ ζ₀ := by
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hC_max : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  have hCavg_pos : 0 < htAvgConst3D L := by
    unfold htAvgConst3D htPointwiseAvgConst
    have h200 : (0 : ℝ) < max (2 * L / Real.pi) 200 :=
      lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    positivity
  by_contra hne
  have hdiff_pos : 0 < ‖distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let ε₀ : ℝ := ‖distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀‖ / 2
  have hε₀ : 0 < ε₀ := half_pos hdiff_pos
  let ξ : R3 := (2 * Real.pi) • ζ₀
  let C_p : ℝ := 24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L
  have hCp_pos : 0 < C_p := by positivity
  let M_a : ℝ := M₁ / c_min
  have hMa_nn : 0 ≤ M_a := by positivity
  let M_q0 : ℝ := 6 * (M₁ / (2 * c_min)) ^ 2
  have hMq0_nn : 0 ≤ M_q0 := by positivity
  let W₀ : ℝ := 2 * Real.pi * ‖ζ₀‖ * (3 * M_a) + M_q0
  have hW0_nn : 0 ≤ W₀ := by positivity
  let M_g_base : ℝ := Real.sqrt ((2 * L) ^ 3) * (M_a + 1)
  have hMg_base_pos : 0 < M_g_base := by positivity
  let M_g : ℝ := Real.sqrt C_p * M_g_base
  have hMg_pos : 0 < M_g := by positivity
  let K_B : ℝ := 36 * Real.sqrt (C_p * (2 * L) ^ 3)
  have hKB_pos : 0 < K_B := by positivity
  let D₁ : ℝ := 144 * L / Real.pi
  have hD1_pos : 0 < D₁ := by positivity
  let D₂ : ℝ := 18 * (2 * L) ^ 3 * M_g * K_B
  have hD2_nn : 0 ≤ D₂ := by positivity
  let D₃ : ℝ := 2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * K_B ^ 2
  have hD3_nn : 0 ≤ D₃ := by positivity
  let δ₀ : ℝ := min 1 (min (1 / (4 * D₁)) (min (ε₀ / (4 * (D₂ + 1))) (ε₀ / (4 * (D₃ + 1)))))
  have hδ₀_pos : 0 < δ₀ :=
    lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hδ₀_le1 : δ₀ ≤ 1 := min_le_left _ _
  have hδ₀_D1 : D₁ * δ₀ ≤ 1 / 4 := by
    have h1 : δ₀ ≤ 1 / (4 * D₁) := (min_le_right _ _).trans (min_le_left _ _)
    calc D₁ * δ₀ ≤ D₁ * (1 / (4 * D₁)) := mul_le_mul_of_nonneg_left h1 hD1_pos.le
      _ = 1 / 4 := by field_simp [hD1_pos.ne']
  let B₀ : ℝ := K_B * δ₀
  have hB0_pos : 0 < B₀ := mul_pos hKB_pos hδ₀_pos
  have hB0_termB : 18 * (2 * L) ^ 3 * M_g * B₀ ≤ ε₀ / 4 := by
    have h1 : δ₀ ≤ ε₀ / (4 * (D₂ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hD2_p : 0 < D₂ + 1 := by linarith only [hD2_nn]
    calc 18 * (2 * L) ^ 3 * M_g * B₀ = D₂ * δ₀ := by dsimp only [D₂, B₀]; ring
      _ ≤ (D₂ + 1) * (ε₀ / (4 * (D₂ + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) h1 hδ₀_pos.le hD2_p.le
      _ = ε₀ / 4 := by field_simp [hD2_p.ne']
  have hB0_termC : 2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B₀ ^ 2 ≤
      ε₀ / 4 := by
    have h1 : δ₀ ≤ ε₀ / (4 * (D₃ + 1)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hD3_p : 0 < D₃ + 1 := by linarith only [hD3_nn]
    have hsq : δ₀ ^ 2 ≤ δ₀ := by
      calc δ₀ ^ 2 = δ₀ * δ₀ := sq δ₀
        _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left hδ₀_le1 hδ₀_pos.le
        _ = δ₀ := mul_one δ₀
    calc 2 * (Real.sqrt 3 * M_a) * (2 * L) ^ 3 * (8 * L / Real.pi) * B₀ ^ 2
        = D₃ * δ₀ ^ 2 := by dsimp only [D₃, B₀]; ring
      _ ≤ D₃ * δ₀ := mul_le_mul_of_nonneg_left hsq hD3_nn
      _ ≤ (D₃ + 1) * (ε₀ / (4 * (D₃ + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) h1 hδ₀_pos.le hD3_p.le
      _ = ε₀ / 4 := by field_simp [hD3_p.ne']
  -- Pure-C⁰ uniform mollification scale r > 0 (6 components)
  have happrox : ∀ (γ : R3 → ℝ), ContDiff ℝ 1 γ → (∀ x, 0 < γ x) →
      (tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R) →
      ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀, ∀ (k : Fin 3) (x : R3),
        |b3GradLog γ k x - mollify3D r (b3GradLog γ k) x| ≤ δ₀ := by
    intro γ hγ hγ_pos hsupp
    obtain ⟨r0, hr0, h0⟩ := mollify3D_uniform_approx_C0 hR hδ₀_pos
      (continuous_b3GradLog hγ hγ_pos 0)
      (fun x hx => b3GradLog_eq_zero_of_notMem_closedBall hsupp 0 hx)
    obtain ⟨r1, hr1, h1⟩ := mollify3D_uniform_approx_C0 hR hδ₀_pos
      (continuous_b3GradLog hγ hγ_pos 1)
      (fun x hx => b3GradLog_eq_zero_of_notMem_closedBall hsupp 1 hx)
    obtain ⟨r2, hr2, h2⟩ := mollify3D_uniform_approx_C0 hR hδ₀_pos
      (continuous_b3GradLog hγ hγ_pos 2)
      (fun x hx => b3GradLog_eq_zero_of_notMem_closedBall hsupp 2 hx)
    refine ⟨min r0 (min r1 r2), lt_min hr0 (lt_min hr1 hr2), fun r ⟨hr, hr_lt⟩ k x => ?_⟩
    rw [abs_sub_comm]
    fin_cases k
    · exact h0 r ⟨hr, lt_of_lt_of_le hr_lt (min_le_left _ _)⟩ x
    · exact h1 r ⟨hr, lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (min_le_left _ _))⟩ x
    · exact h2 r ⟨hr, lt_of_lt_of_le hr_lt ((min_le_right _ _).trans (min_le_right _ _))⟩ x
  obtain ⟨r₁, hr₁, happrox₁⟩ := happrox γ₁ hγ₁ hγ₁_pos hsupp₁
  obtain ⟨r₂, hr₂, happrox₂⟩ := happrox γ₂ hγ₂ hγ₂_pos hsupp₂
  let r_geom : ℝ := (L / 2 - R) / (2 * Real.sqrt 3)
  have hr_geom : 0 < r_geom := div_pos (by linarith only [hRL]) (by positivity)
  let r_min : ℝ := min r_geom (min r₁ r₂)
  have hr_min_pos : 0 < r_min := lt_min hr_geom (lt_min hr₁ hr₂)
  let r : ℝ := (1 / 2) * r_min
  have hr_pos : 0 < r := mul_pos (by norm_num) hr_min_pos
  have hr_lt1 : r < r₁ := by
    have h1 : r_min ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
    dsimp only [r]; linarith only [hr_min_pos, h1]
  have hr_lt2 : r < r₂ := by
    have h2 : r_min ≤ r₂ := (min_le_right _ _).trans (min_le_right _ _)
    dsimp only [r]; linarith only [hr_min_pos, h2]
  have hRr : R + Real.sqrt 3 * r < L / 2 := by
    have hr_le : r ≤ r_geom / 2 := by
      have h1 : r_min ≤ r_geom := min_le_left _ _
      dsimp only [r]; linarith only [h1]
    have h1 : Real.sqrt 3 * r ≤ Real.sqrt 3 * (r_geom / 2) :=
      mul_le_mul_of_nonneg_left hr_le (Real.sqrt_nonneg 3)
    have h2 : Real.sqrt 3 * (r_geom / 2) = (L / 2 - R) / 4 := by
      dsimp only [r_geom]
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
      ring
    linarith only [hRL, h1, h2]
  have hd₁_unif : ∀ (k : Fin 3) (x : R3),
      |b3GradLog γ₁ k x - mollify3D r (b3GradLog γ₁ k) x| ≤ δ₀ :=
    happrox₁ r ⟨hr_pos, hr_lt1⟩
  have hd₂_unif : ∀ (k : Fin 3) (x : R3),
      |b3GradLog γ₂ k x - mollify3D r (b3GradLog γ₂ k) x| ≤ δ₀ :=
    happrox₂ r ⟨hr_pos, hr_lt2⟩
  -- Global L∞ bound M_q on the smooth part div(a_r) + |a|² for both γ₁, γ₂
  have hq_exists : ∀ (γ : R3 → ℝ), ContDiff ℝ 1 γ → (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) →
      (∀ x j, |fderiv ℝ γ x (b3 j)| ≤ M₁) →
      (tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R) →
      ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ x : R3,
        |∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k) +
          ∑ k : Fin 3, (b3GradLog γ k x) ^ 2| ≤ Mq := by
    intro γ hγ hbnd hgrad hsupp
    have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
    have ha_bd : ∀ (k : Fin 3) (x : R3), |b3GradLog γ k x| ≤ M₁ / (2 * c_min) := fun k x => by
      unfold b3GradLog
      rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x))]
      exact div_le_div₀ hM₁_nn (hgrad x k) (by positivity)
        (mul_le_mul_of_nonneg_left (hbnd x).1 zero_le_two)
    have ha_c2 : ∀ k : Fin 3, ContDiff ℝ 2 (mollify3D r (b3GradLog γ k)) := fun k =>
      (contDiff_mollify3D_two hr_pos (by positivity : 0 ≤ M₁ / (2 * c_min))
        (continuous_b3GradLog hγ hγ_pos k).aestronglyMeasurable (ha_bd k)).1
    let qf : R3 → ℝ := fun x =>
      ∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k) +
        ∑ k : Fin 3, (b3GradLog γ k x) ^ 2
    have hqf_c : Continuous qf :=
      (continuous_finsetSum _ fun k _ =>
        (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
          (((ha_c2 k).of_le (by norm_num)).continuous_fderiv one_ne_zero)).add
        (continuous_finsetSum _ fun k _ => (continuous_b3GradLog hγ hγ_pos k).pow 2)
    obtain ⟨Mq_raw, hMq_raw⟩ :=
      (isCompact_closedBall (0 : R3) (R + Real.sqrt 3 * r)).exists_bound_of_continuousOn
        hqf_c.continuousOn
    refine ⟨max Mq_raw 0, le_max_right _ _, fun x => ?_⟩
    rcases le_or_gt ‖x‖ (R + Real.sqrt 3 * r) with hx | hx
    · have hm : x ∈ Metric.closedBall (0 : R3) (R + Real.sqrt 3 * r) := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      exact ((Real.norm_eq_abs _).symm.trans_le (hMq_raw x hm)).trans (le_max_left _ _)
    · have hR_lt : R < ‖x‖ :=
        lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg 3) hr_pos.le)) hx
      have h1 : ∀ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ k)) x (b3 k) = 0 := fun k => by
        rw [fderiv_eq_zero_of_eq_zero_outside
          (fun z hz => mollify3D_eq_zero_outside hr_pos
            (fun w hw => b3GradLog_eq_zero_of_notMem_closedBall hsupp k hw) hz) hx]
        simp
      have h2 : ∀ k : Fin 3, (b3GradLog γ k x) ^ 2 = 0 := fun k => by
        rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp k hR_lt, zero_pow two_ne_zero]
      rw [Finset.sum_eq_zero fun k _ => h1 k, Finset.sum_eq_zero fun k _ => h2 k, add_zero,
        abs_zero]
      exact le_max_right _ _
  obtain ⟨Mq₁, _, hMq₁⟩ := hq_exists γ₁ hγ₁ hbnd₁ hγ₁_grad_all hsupp₁
  obtain ⟨Mq₂, _, hMq₂⟩ := hq_exists γ₂ hγ₂ hbnd₂ hγ₂_grad_all hsupp₂
  let M_q : ℝ := max (max Mq₁ Mq₂) 0
  have hMq_nn : 0 ≤ M_q := le_max_right _ _
  have hq₁_bd : ∀ x : R3, |∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ₁ k)) x (b3 k) +
      ∑ k : Fin 3, (b3GradLog γ₁ k x) ^ 2| ≤ M_q := fun x =>
    (hMq₁ x).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hq₂_bd : ∀ x : R3, |∑ k : Fin 3, fderiv ℝ (mollify3D r (b3GradLog γ₂ k)) x (b3 k) +
      ∑ k : Fin 3, (b3GradLog γ₂ k x) ^ 2| ≤ M_q := fun x =>
    (hMq₂ x).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- Large scale S and Haberman–Tataru averaged energy pigeonhole
  let A_S : ℝ := (4 * (M_q + 1) / B₀) ^ 2 * (2 * L / Real.pi)
  let A_W : ℝ := (4 * (W₀ * (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2) + 1) / ε₀) ^ 2 * (2 * L / Real.pi)
  let S : ℝ := max (max (max 1 (8 * ‖ξ‖)) (max ((8 * ‖ξ‖) ^ 2) (Real.pi / (8 * L))))
    (max (max (2 * L / Real.pi) ((8 * L / Real.pi) * (M_q + 1))) (max A_S A_W))
  have hS1 : 1 ≤ S :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hSxi1 : 8 * ‖ξ‖ ≤ S :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hSxi2 : (8 * ‖ξ‖) ^ 2 ≤ S :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hSL : Real.pi / (8 * L) ≤ S :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hS2L : 2 * L / Real.pi ≤ S :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hSq : (8 * L / Real.pi) * (M_q + 1) ≤ S :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hSAS : A_S ≤ S :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hSAW : A_W ≤ S :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  let E : R3 → ℂ := fun x => Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ))
  have hE_c : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))
  have hE_norm : ∀ x : R3, ‖E x‖ = 1 := fun x => by
    dsimp only [E]
    have hre : (-2 * Real.pi * Complex.I * (⟪x, ζ₀⟫ : ℂ)).re = 0 := by simp [mul_assoc]
    rw [Complex.norm_exp, hre, Real.exp_zero]
  let d₁ : Fin 3 → R3 → ℂ := fun k x =>
    ((b3GradLog γ₁ k x - mollify3D r (b3GradLog γ₁ k) x : ℝ) : ℂ)
  let d₂ : Fin 3 → R3 → ℂ := fun k x =>
    ((b3GradLog γ₂ k x - mollify3D r (b3GradLog γ₂ k) x : ℝ) : ℂ)
  let g : Fin 3 → R3 → ℂ := fun k x =>
    conj (((b3GradLog γ₁ k x - b3GradLog γ₂ k x : ℝ) : ℂ) * E x)
  have hvol : ∫ _x in boxSetND b3 L, (1 : ℝ) ≤ (2 * L) ^ 3 := by
    have h1 := setIntegral_boxSetND_b3_le_torus_any b3 hL
      (continuous_const : Continuous fun _ : R3 => (1 : ℝ)) (fun _ => zero_le_one)
    simpa [Measure.real] using h1
  have hd_cont : ∀ (γ : R3 → ℝ), ContDiff ℝ 1 γ → (∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) →
      (∀ x j, |fderiv ℝ γ x (b3 j)| ≤ M₁) → ∀ k : Fin 3,
      Continuous (fun x => ((b3GradLog γ k x - mollify3D r (b3GradLog γ k) x : ℝ) : ℂ)) := by
    intro γ hγ hbnd hgrad k
    have hγ_pos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
    have ha_bd : ∀ x : R3, |b3GradLog γ k x| ≤ M₁ / (2 * c_min) := fun x => by
      unfold b3GradLog
      rw [abs_div, abs_of_pos (mul_pos two_pos (hγ_pos x))]
      exact div_le_div₀ hM₁_nn (hgrad x k) (by positivity)
        (mul_le_mul_of_nonneg_left (hbnd x).1 zero_le_two)
    have hm_c : Continuous (mollify3D r (b3GradLog γ k)) :=
      (contDiff_mollify3D_two hr_pos (by positivity : 0 ≤ M₁ / (2 * c_min))
        (continuous_b3GradLog hγ hγ_pos k).aestronglyMeasurable ha_bd).1.continuous
    exact Complex.continuous_ofReal.comp ((continuous_b3GradLog hγ hγ_pos k).sub hm_c)
  have hd₁_c : ∀ k, Continuous (d₁ k) := hd_cont γ₁ hγ₁ hbnd₁ hγ₁_grad_all
  have hd₂_c : ∀ k, Continuous (d₂ k) := hd_cont γ₂ hγ₂ hbnd₂ hγ₂_grad_all
  have hg_c : ∀ k, Continuous (g k) := fun k =>
    Complex.continuous_conj.comp
      ((Complex.continuous_ofReal.comp ((continuous_b3GradLog hγ₁ hγ₁_pos k).sub
        (continuous_b3GradLog hγ₂ hγ₂_pos k))).mul hE_c)
  have h2Rr : 2 * (R + Real.sqrt 3 * r) < L := by linarith only [hRr]
  have hd_zero : ∀ (γ : R3 → ℝ),
      (tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) R) →
      ∀ k x, x ∉ boxSetND b3 L →
        ((b3GradLog γ k x - mollify3D r (b3GradLog γ k) x : ℝ) : ℂ) = 0 := by
    intro γ hsupp k x hx
    have hbig : R + Real.sqrt 3 * r < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND h2Rr b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    have hR_lt : R < ‖x‖ :=
      lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg 3) hr_pos.le)) hbig
    rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp k hR_lt,
      mollify3D_eq_zero_outside hr_pos
        (fun w hw => b3GradLog_eq_zero_of_notMem_closedBall hsupp k hw) hbig]
    simp
  have hg_z : ∀ k x, x ∉ boxSetND b3 L → g k x = 0 := fun k x hx => by
    have hR_lt : R < ‖x‖ := by
      by_contra hle; push Not at hle
      exact hx (closedBall_subset_boxSetND hRL b3 (by
        rwa [Metric.mem_closedBall, dist_zero_right]))
    dsimp only [g]
    rw [b3GradLog_eq_zero_of_notMem_closedBall hsupp₁ k hR_lt,
      b3GradLog_eq_zero_of_notMem_closedBall hsupp₂ k hR_lt]
    simp
  let δ_ht : ℝ := Real.sqrt ((2 * L) ^ 3) * δ₀
  have hδ_ht_pos : 0 < δ_ht := by positivity
  have hd₁_L2 : ∀ k, ∫ x in boxSetND b3 L, ‖d₁ k x‖ ^ 2 ≤ δ_ht ^ 2 := fun k => by
    have hi1 : IntegrableOn (fun x => ‖d₁ k x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L ((hd₁_c k).norm.pow 2)
    have hi2 : IntegrableOn (fun _ : R3 => δ₀ ^ 2 * (1 : ℝ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L continuous_const
    calc ∫ x in boxSetND b3 L, ‖d₁ k x‖ ^ 2
        ≤ ∫ _x in boxSetND b3 L, δ₀ ^ 2 * (1 : ℝ) :=
          setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x _ => by
            dsimp only [d₁]; rw [Complex.norm_real, Real.norm_eq_abs, mul_one]
            exact pow_le_pow_left₀ (abs_nonneg _) (hd₁_unif k x) 2
      _ = δ₀ ^ 2 * ∫ _x in boxSetND b3 L, (1 : ℝ) := integral_const_mul _ _
      _ ≤ δ₀ ^ 2 * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left hvol (sq_nonneg _)
      _ = δ_ht ^ 2 := by
          dsimp only [δ_ht]; conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
  have hd₂_L2 : ∀ k, ∫ x in boxSetND b3 L, ‖d₂ k x‖ ^ 2 ≤ δ_ht ^ 2 := fun k => by
    have hi1 : IntegrableOn (fun x => ‖d₂ k x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L ((hd₂_c k).norm.pow 2)
    have hi2 : IntegrableOn (fun _ : R3 => δ₀ ^ 2 * (1 : ℝ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L continuous_const
    calc ∫ x in boxSetND b3 L, ‖d₂ k x‖ ^ 2
        ≤ ∫ _x in boxSetND b3 L, δ₀ ^ 2 * (1 : ℝ) :=
          setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x _ => by
            dsimp only [d₂]; rw [Complex.norm_real, Real.norm_eq_abs, mul_one]
            exact pow_le_pow_left₀ (abs_nonneg _) (hd₂_unif k x) 2
      _ = δ₀ ^ 2 * ∫ _x in boxSetND b3 L, (1 : ℝ) := integral_const_mul _ _
      _ ≤ δ₀ ^ 2 * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left hvol (sq_nonneg _)
      _ = δ_ht ^ 2 := by
          dsimp only [δ_ht]; conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
  have hg_L2 : ∀ k, ∫ x in boxSetND b3 L, ‖g k x‖ ^ 2 ≤ M_g_base ^ 2 := fun k => by
    have hi1 : IntegrableOn (fun x => ‖g k x‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L ((hg_c k).norm.pow 2)
    have hi2 : IntegrableOn (fun _ : R3 => (M_a + 1) ^ 2 * (1 : ℝ)) (boxSetND b3 L) volume :=
      integrableOn_boxSetND_real_of_continuous b3 L continuous_const
    calc ∫ x in boxSetND b3 L, ‖g k x‖ ^ 2
        ≤ ∫ _x in boxSetND b3 L, (M_a + 1) ^ 2 * (1 : ℝ) :=
          setIntegral_mono_on hi1 hi2 (measurableSet_boxSetND b3 L) fun x _ => by
            dsimp only [g]
            rw [RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, hE_norm x,
              mul_one, mul_one]
            have h1 : |b3GradLog γ₁ k x| ≤ M₁ / (2 * c_min) := by
              unfold b3GradLog
              rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₁_pos x))]
              exact div_le_div₀ hM₁_nn (hγ₁_grad_all x k) (by positivity)
                (mul_le_mul_of_nonneg_left (hbnd₁ x).1 zero_le_two)
            have h2 : |b3GradLog γ₂ k x| ≤ M₁ / (2 * c_min) := by
              unfold b3GradLog
              rw [abs_div, abs_of_pos (mul_pos two_pos (hγ₂_pos x))]
              exact div_le_div₀ hM₁_nn (hγ₂_grad_all x k) (by positivity)
                (mul_le_mul_of_nonneg_left (hbnd₂ x).1 zero_le_two)
            have h3 : |b3GradLog γ₁ k x - b3GradLog γ₂ k x| ≤ M_a + 1 := by
              have hsub := (abs_sub _ _).trans (add_le_add h1 h2)
              have heq : M₁ / (2 * c_min) + M₁ / (2 * c_min) = M_a := by dsimp only [M_a]; ring
              linarith only [hsub, heq]
            exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      _ = (M_a + 1) ^ 2 * ∫ _x in boxSetND b3 L, (1 : ℝ) := integral_const_mul _ _
      _ ≤ (M_a + 1) ^ 2 * (2 * L) ^ 3 := mul_le_mul_of_nonneg_left hvol (sq_nonneg _)
      _ = M_g_base ^ 2 := by
          dsimp only [M_g_base]; conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
          ring
  obtain ⟨s, hs_mem, θ, _, τ, hτ, hEd₁, hEd₂, hgE₁, hgE₂⟩ :=
    exists_good_ht_params_3D ξ hL hS1 hSxi1 hSxi2 hδ_ht_pos hMg_base_pos
      hd₁_c hd₂_c hg_c (hd_zero γ₁ hsupp₁) (hd_zero γ₂ hsupp₂) hg_z hd₁_L2 hd₂_L2 hg_L2
  have hS_lt_s : S < s := hs_mem.1
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (hS1.trans hS_lt_s.le)
  have hs_xi : ‖ξ‖ ≤ s := by linarith only [hSxi1, hS_lt_s, norm_nonneg ξ]
  have hs_L : Real.pi / (8 * L) ≤ s := hSL.trans hS_lt_s.le
  set β := cgoBetaND ξ s
  have hβ_pos : 0 < β := cgoBetaND_pos ξ hs_pos
  have hs_le_β : s ≤ β := by
    change s ≤ Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4)
    calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_pos.le).symm
      _ ≤ Real.sqrt (s ^ 2 + ‖ξ‖ ^ 2 / 4) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
  have hS_lt_β : S < β := lt_of_lt_of_le hS_lt_s hs_le_β
  have hβ_L : 2 * L / Real.pi ≤ β := hS2L.trans hS_lt_β.le
  have hMq1_pos : 0 < M_q + 1 := by linarith only [hMq_nn]
  have hcontr_q : (2 * L / (Real.pi * β)) * M_q ≤ 1 / 4 := by
    have h1 : (2 * L / (Real.pi * β)) * M_q ≤ (2 * L / (Real.pi * S)) * (M_q + 1) :=
      mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hS_lt_β.le Real.pi_pos.le))
        (le_add_of_nonneg_right zero_le_one) hMq_nn (by positivity)
    have h2 : (2 * L / (Real.pi * S)) * (M_q + 1) ≤ 1 / 4 := by
      have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h3 := mul_le_mul_of_nonneg_left hSq Real.pi_pos.le
      have h4 : Real.pi * ((8 * L / Real.pi) * (M_q + 1)) = 8 * L * (M_q + 1) := by
        field_simp [Real.pi_ne_zero]
      linarith only [h3, h4]
    exact h1.trans h2
  have hsqrt_le_AS : 2 * Real.sqrt (2 * L / (Real.pi * β)) * M_q ≤ B₀ / 2 := by
    have h1 : 2 * L / (Real.pi * β) ≤ (B₀ / (4 * (M_q + 1))) ^ 2 := by
      have hle : 2 * L / (Real.pi * β) ≤ 2 * L / (Real.pi * S) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hS_lt_β.le Real.pi_pos.le)
      refine hle.trans ?_
      have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
      rw [div_le_iff₀ (by positivity)]
      have hA : A_S * (B₀ / (4 * (M_q + 1))) ^ 2 = 2 * L / Real.pi := by
        dsimp only [A_S]
        field_simp [hB0_pos.ne', hMq1_pos.ne', Real.pi_ne_zero]
      have hmul := mul_le_mul_of_nonneg_right hSAS (sq_nonneg (B₀ / (4 * (M_q + 1))))
      rw [hA] at hmul
      have hpi := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hpi
      linarith only [hpi]
    have hrt : Real.sqrt (2 * L / (Real.pi * β)) ≤ B₀ / (4 * (M_q + 1)) := by
      calc _ ≤ Real.sqrt ((B₀ / (4 * (M_q + 1))) ^ 2) := Real.sqrt_le_sqrt h1
        _ = B₀ / (4 * (M_q + 1)) := Real.sqrt_sq (by positivity)
    calc 2 * Real.sqrt (2 * L / (Real.pi * β)) * M_q
        ≤ 2 * (B₀ / (4 * (M_q + 1))) * (M_q + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrt zero_le_two)
            (le_add_of_nonneg_right zero_le_one) hMq_nn (by positivity)
      _ = B₀ / 2 := by field_simp [hMq1_pos.ne']; ring
  have htermA_le : W₀ * (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2) * Real.sqrt (2 * L / (Real.pi * β)) ≤
      ε₀ / 4 := by
    let W_tot := W₀ * (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2)
    have hWt_nn : 0 ≤ W_tot := by dsimp only [W_tot]; positivity
    have hWt1_pos : 0 < W_tot + 1 := by linarith only [hWt_nn]
    have h1 : 2 * L / (Real.pi * β) ≤ (ε₀ / (4 * (W_tot + 1))) ^ 2 := by
      have hle : 2 * L / (Real.pi * β) ≤ 2 * L / (Real.pi * S) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hS_lt_β.le Real.pi_pos.le)
      refine hle.trans ?_
      have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hS1
      rw [div_le_iff₀ (by positivity)]
      have hA : A_W * (ε₀ / (4 * (W_tot + 1))) ^ 2 = 2 * L / Real.pi := by
        dsimp only [A_W, W_tot]
        have hne2 : W₀ * (2 * L) ^ 3 * (2 * B₀ + B₀ ^ 2) + 1 ≠ 0 := hWt1_pos.ne'
        field_simp [hε₀.ne', hne2, Real.pi_ne_zero]
      have hmul := mul_le_mul_of_nonneg_right hSAW (sq_nonneg (ε₀ / (4 * (W_tot + 1))))
      rw [hA] at hmul
      have hpi := mul_le_mul_of_nonneg_left hmul Real.pi_pos.le
      rw [mul_div_cancel₀ _ Real.pi_ne_zero] at hpi
      linarith only [hpi]
    have hrt : Real.sqrt (2 * L / (Real.pi * β)) ≤ ε₀ / (4 * (W_tot + 1)) := by
      calc _ ≤ Real.sqrt ((ε₀ / (4 * (W_tot + 1))) ^ 2) := Real.sqrt_le_sqrt h1
        _ = ε₀ / (4 * (W_tot + 1)) := Real.sqrt_sq (by positivity)
    calc W_tot * Real.sqrt (2 * L / (Real.pi * β))
        ≤ (W_tot + 1) * (ε₀ / (4 * (W_tot + 1))) :=
          mul_le_mul (le_add_of_nonneg_right zero_le_one) hrt (Real.sqrt_nonneg _) hWt1_pos.le
      _ = ε₀ / 4 := by field_simp [hWt1_pos.ne']
  -- Obtain both C¹ exact CGO quasimodes with F-independent B₀ bound
  let ρ_sq := (2 * L / (Real.pi * β)) * B₀ ^ 2
  let G_sq := (32 * L * β / Real.pi) * B₀ ^ 2
  let G_bd := ((3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (2 * (2 * L) ^ 3 * (1 + ρ_sq)) +
    (2 / c_min) * (2 * (2 * L) ^ 3 * (12 * β ^ 2 * (1 + ρ_sq) + G_sq))) *
    Real.exp (Real.sqrt 3 * L * β)
  let ε_lift : ℝ := ε₀ / (4 * (4 * C_max * (Real.sqrt G_bd + 1)))
  have hε_lift : 0 < ε_lift := by positivity
  have hEd_half : 18 * Real.sqrt (C_p * δ_ht ^ 2) = B₀ / 2 := by
    dsimp only [δ_ht, B₀, K_B]
    rw [mul_pow, Real.sq_sqrt (by positivity), ← mul_assoc,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hδ₀_pos.le]
    ring
  have hBw_le_B0 :
      18 * Real.sqrt (C_p * δ_ht ^ 2) + 2 * Real.sqrt (2 * L / (Real.pi * β)) * M_q ≤ B₀ := by
    linarith only [hEd_half, hsqrt_le_AS]
  have hσ1 : (1 : ℝ) ^ 2 = 1 := by norm_num
  have hσ2 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  obtain ⟨F₁, c₁, hlift₁, hc₁_w_raw⟩ := ht_c1_cgo_quasimode_exists_3D ξ hL hR hRL hr_pos hRr
    hc_min hs_pos hs_xi hs_L θ hσ1 hτ hγ₁ hsupp₁ hbnd₁ hδ₀_pos.le hMq_nn (by positivity)
    hε_lift hd₁_unif hq₁_bd hEd₁ hδ₀_D1 hcontr_q
  obtain ⟨F₂, c₂, hlift₂, hc₂_w_raw⟩ := ht_c1_cgo_quasimode_exists_3D ξ hL hR hRL hr_pos hRr
    hc_min hs_pos hs_xi hs_L θ hσ2 hτ hγ₂ hsupp₂ hbnd₂ hδ₀_pos.le hMq_nn (by positivity)
    hε_lift hd₂_unif hq₂_bd hEd₂ hδ₀_D1 hcontr_q
  have hc₁_w : ∑ n ∈ F₁, (htWeight3D ξ s θ 1 L τ n) ^ 2 * ‖c₁ n‖ ^ 2 ≤ B₀ ^ 2 :=
    hc₁_w_raw.trans (pow_le_pow_left₀ (by positivity) hBw_le_B0 2)
  have hc₂_w : ∑ n ∈ F₂, (htWeight3D ξ s θ (-1) L τ n) ^ 2 * ‖c₂ n‖ ^ 2 ≤ B₀ ^ 2 :=
    hc₂_w_raw.trans (pow_le_pow_left₀ (by positivity) hBw_le_B0 2)
  have hMg_sq : (24 * (2 * L / Real.pi) ^ 3 * htAvgConst3D L) * M_g_base ^ 2 = M_g ^ 2 := by
    change C_p * M_g_base ^ 2 = (Real.sqrt C_p * M_g_base) ^ 2
    conv_rhs => rw [mul_pow, Real.sq_sqrt hCp_pos.le]
  have hgE₁' : ∀ k : Fin 3, htEnergy3D ξ s θ 1 L τ (g k) ≤ ENNReal.ofReal (M_g ^ 2) := fun k =>
    (hgE₁ k).trans_eq (congrArg ENNReal.ofReal hMg_sq)
  have hgE₂' : ∀ k : Fin 3, htEnergy3D ξ s θ (-1) L τ (g k) ≤ ENNReal.ofReal (M_g ^ 2) := fun k =>
    (hgE₂ k).trans_eq (congrArg ENNReal.ofReal hMg_sq)
  have happrox_bd := distLiouvilleFourier3D_sub_approx_3D hL hR hRL hc_min hM₁_nn hs_pos
    hB0_pos.le hMg_pos.le hε_lift.le ζ₀ hs_xi hs_L hβ_L θ hτ hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂
    (fun x _ j => hγ₁_grad_all x j) (fun x _ j => hγ₂_grad_all x j) hdtn hc₁_w hc₂_w hgE₁' hgE₂'
    hlift₁ hlift₂
  have hlift_le : 4 * C_max * Real.sqrt G_bd * ε_lift ≤ ε₀ / 4 := by
    dsimp only [ε_lift]
    calc 4 * C_max * Real.sqrt G_bd * (ε₀ / (4 * (4 * C_max * (Real.sqrt G_bd + 1))))
        ≤ 4 * C_max * (Real.sqrt G_bd + 1) * (ε₀ / (4 * (4 * C_max * (Real.sqrt G_bd + 1)))) := by
          have h1 : Real.sqrt G_bd ≤ Real.sqrt G_bd + 1 := le_add_of_nonneg_right zero_le_one
          gcongr
      _ = ε₀ / 4 := by
          have hne1 : 4 * C_max * (Real.sqrt G_bd + 1) ≠ 0 := by positivity
          field_simp [hne1]
  have hle_eps : ‖distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀‖ ≤ ε₀ := by
    linarith only [happrox_bd, hlift_le, htermA_le, hB0_termB, hB0_termC]
  have hε_def : ε₀ = ‖distLiouvilleFourier3D L γ₁ ζ₀ - distLiouvilleFourier3D L γ₂ ζ₀‖ / 2 := rfl
  linarith only [hdiff_pos, hle_eps, hε_def]

/-- **HABERMAN–TATARU (2013) 3D `C¹` CALDERÓN GLOBAL UNIQUENESS FROM WEAK `H¹` DtN DATA (AH60):**
for ANY two `ContDiff ℝ 1` conductivities `γ₁, γ₂ : ℝ³ → ℝ` bounded in `[c_min, C_max]` with
`tsupport (γ_k - 1) ⊆ closedBall 0 R` (`2 R < L`) — requiring **ZERO second derivatives**,
**ZERO Hölder gradient modulus `α > 0`**, and **ZERO smallness restriction** — equality of the
non-vacuous weak `H¹(Q_L)` conormal Dirichlet-to-Neumann maps (`HasEqualWeakH1AnisoDtN`) implies
`γ₁ = γ₂` globally. -/
theorem haberman_tataru_c1_calderon_3D_H1 {R L c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R)
    (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1AnisoDtN hL hc_min
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ := by
  have hγ₁_pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂_pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  -- Step 1: Global uniform first-derivative bound M₁ on γ₁, γ₂
  obtain ⟨M₁₁, hM₁₁⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hγ₁.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨M₁₂, hM₁₂⟩ := (isCompact_closedBall (0 : R3) R).exists_bound_of_continuousOn
    (hγ₂.continuous_fderiv one_ne_zero).continuousOn
  let M₁ : ℝ := max (max M₁₁ M₁₂) 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hγ₁_grad_all : ∀ (x : R3) (j : Fin 3), |fderiv ℝ γ₁ x (b3 j)| ≤ M₁ := fun x j => by
    rcases le_or_gt ‖x‖ R with hx | hx
    · have hm : x ∈ Metric.closedBall (0 : R3) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      calc |fderiv ℝ γ₁ x (b3 j)| = ‖fderiv ℝ γ₁ x (b3 j)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ₁ x‖ * ‖b3 j‖ := (fderiv ℝ γ₁ x).le_opNorm _
        _ = ‖fderiv ℝ γ₁ x‖ := by rw [b3.orthonormal.1 j, mul_one]
        _ ≤ M₁₁ := hM₁₁ x hm
        _ ≤ M₁ := (le_max_left _ _).trans (le_max_left _ _)
    · rw [fderiv_eq_zero_of_notMem_closedBall_sub_one hsupp₁ hx]; simp [hM₁_nn]
  have hγ₂_grad_all : ∀ (x : R3) (j : Fin 3), |fderiv ℝ γ₂ x (b3 j)| ≤ M₁ := fun x j => by
    rcases le_or_gt ‖x‖ R with hx | hx
    · have hm : x ∈ Metric.closedBall (0 : R3) R := by rwa [Metric.mem_closedBall, dist_zero_right]
      calc |fderiv ℝ γ₂ x (b3 j)| = ‖fderiv ℝ γ₂ x (b3 j)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ γ₂ x‖ * ‖b3 j‖ := (fderiv ℝ γ₂ x).le_opNorm _
        _ = ‖fderiv ℝ γ₂ x‖ := by rw [b3.orthonormal.1 j, mul_one]
        _ ≤ M₁₂ := hM₁₂ x hm
        _ ≤ M₁ := (le_max_right _ _).trans (le_max_left _ _)
    · rw [fderiv_eq_zero_of_notMem_closedBall_sub_one hsupp₂ hx]; simp [hM₁_nn]
  -- Step 2: Distributional Liouville Fourier equality for every ζ₀ : R3
  have hD_eq : ∀ ζ₀ : R3, distLiouvilleFourier3D L γ₁ ζ₀ = distLiouvilleFourier3D L γ₂ ζ₀ :=
    distLiouvilleFourier3D_eq_of_dtn_3D hL hR hRL hc_min hM₁_nn hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂
      hγ₁_grad_all hγ₂_grad_all hdtn
  -- Step 3: Plancherel energy identity + Box Poincaré → log γ₁ = log γ₂ → γ₁ = γ₂
  let ℓ : R3 → ℝ := fun x => (1 / 2) * (Real.log (γ₁ x) - Real.log (γ₂ x))
  let σ_w : R3 → ℝ := fun x => Real.sqrt (γ₁ x * γ₂ x)
  have hℓ_c1 : ContDiff ℝ 1 ℓ :=
    contDiff_const.mul ((hγ₁.log fun x => (hγ₁_pos x).ne').sub (hγ₂.log fun x => (hγ₂_pos x).ne'))
  have hσ_c : Continuous σ_w := (hγ₁.continuous.mul hγ₂.continuous).sqrt
  have hpl := (dist_liouville_plancherel_energy_identity_C1 hL hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂
    hbnd₁ hbnd₂).2
  have hzero_L : ∫ ζ : R3, conj (𝓕 (fun x => ((σ_w x * ℓ x : ℝ) : ℂ)) ζ) *
      (distLiouvilleFourier3D L γ₁ ζ - distLiouvilleFourier3D L γ₂ ζ) = 0 :=
    integral_eq_zero_of_ae (Eventually.of_forall fun ζ => by
      dsimp only [Pi.zero_apply]; rw [hD_eq ζ, sub_self, mul_zero])
  rw [hzero_L] at hpl
  have hE_zero : ∫ x in boxSetND b3 L, σ_w x * ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 = 0 := by
    have := congrArg Complex.re hpl
    simp only [Complex.zero_re, Complex.neg_re, Complex.ofReal_re] at this
    linarith
  have hgrad_zero : ∫ x in boxSetND b3 L, ∑ k : Fin 3, (fderiv ℝ ℓ x (b3 k)) ^ 2 = 0 := by
    have hc_le_σ : ∀ x : R3, c_min ≤ σ_w x := fun x => by
      dsimp only [σ_w]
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
      exact setIntegral_mono_on
        (integrableOn_boxSetND_real_of_continuous b3 L (continuous_const.mul hgrad_c))
        (integrableOn_boxSetND_real_of_continuous b3 L (hσ_c.mul hgrad_c))
        (measurableSet_boxSetND b3 L)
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
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₁ w - 1) (fun h => hnot (hsupp₁ h))
      have e2 : γ₂ (boxPoint b3 j t y) - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) (fun h => hnot (hsupp₂ h))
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
      hx (closedBall_subset_boxSetND hRL b3 (hsupp₁ h))
    have e2 : γ₂ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun w => γ₂ w - 1) fun h =>
      hx (closedBall_subset_boxSetND hRL b3 (hsupp₂ h))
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
    exact (integrableOn_boxSetND_real_of_continuous b3 L
      (hℓ_c1.continuous.pow 2)).integrable_indicator (measurableSet_boxSetND b3 L)
  have hae : (fun x : R3 => (ℓ x) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hℓ2_int).mp hℓ2_all
  have hℓ2_eq : (fun x : R3 => (ℓ x) ^ 2) = 0 :=
    (hℓ_c1.continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
  funext x
  have hx0 : (ℓ x) ^ 2 = 0 := congrFun hℓ2_eq x
  have hℓx : ℓ x = 0 := sq_eq_zero_iff.mp hx0
  have hlog : Real.log (γ₁ x) = Real.log (γ₂ x) := by dsimp only [ℓ] at hℓx; linarith
  exact Real.log_injOn_pos (Set.mem_Ioi.mpr (hγ₁_pos x)) (Set.mem_Ioi.mpr (hγ₂_pos x)) hlog

/-- **Explicit Strict-Separation Witness (`C¹ \ ⋃_{α > 0} C^{1, α}`):**
constructs an explicit compactly supported elliptic conductivity
`γ(x) = 1 + (1 / 4) B(x) h(⟪b3 0, x⟫)` where `h(t) = t / log(4 + t⁻²)` (`h(0) = 0`) that is
globally `ContDiff ℝ 1`, supported inside `closedBall 0 1`, bounded in `[1/2, 3/2]`, and yet
**NOT `C^{1, α}` for ANY `α > 0`** — strictly separating `haberman_tataru_c1_calderon_3D_H1`
from every `C^{1, α}` (`α > 0`) uniqueness theorem! -/
theorem haberman_tataru_c1_strict_separation_witness_3D :
    ∃ γ : R3 → ℝ,
      ContDiff ℝ 1 γ ∧
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      (∀ x : R3, (1 / 2 : ℝ) ≤ γ x ∧ γ x ≤ 3 / 2) ∧
      ∀ α : ℝ, 0 < α →
        ¬∃ L₁ : ℝ, ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α := by
  let B : ContDiffBump (0 : R3) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let h : ℝ → ℝ := fun t => if t = 0 then 0 else t / Real.log (4 + (t ^ 2)⁻¹)
  let dh : ℝ → ℝ := fun t =>
    if t = 0 then 0
    else 1 / Real.log (4 + (t ^ 2)⁻¹) + 2 / ((4 * t ^ 2 + 1) * (Real.log (4 + (t ^ 2)⁻¹)) ^ 2)
  have hlog_gt1 : ∀ t : ℝ, t ≠ 0 → 1 < Real.log (4 + (t ^ 2)⁻¹) := fun t ht => by
    have h4 : Real.exp 1 < 4 + (t ^ 2)⁻¹ := by
      have he := Real.exp_one_lt_d9
      have ht2 : 0 < (t ^ 2)⁻¹ := inv_pos.mpr (sq_pos_of_ne_zero ht)
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (4 + (t ^ 2)⁻¹) := Real.log_lt_log (Real.exp_pos 1) h4
  have hinv_log_tendsto : ∀ ε : ℝ, 0 < ε →
      ∃ δ > 0, ∀ u : ℝ, u ≠ 0 → |u| < δ → (Real.log (4 + (u ^ 2)⁻¹))⁻¹ < ε := fun ε hε => by
    refine ⟨Real.exp (-(1 / ε)), Real.exp_pos _, fun u hu hlt => ?_⟩
    have hu_pos : 0 < |u| := abs_pos.mpr hu
    have hu2 : u ^ 2 < Real.exp (-(2 / ε)) := by
      calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
        _ < (Real.exp (-(1 / ε))) ^ 2 := pow_lt_pow_left₀ hlt hu_pos.le two_ne_zero
        _ = Real.exp (-(2 / ε)) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hinv : Real.exp (2 / ε) < (u ^ 2)⁻¹ := by
      have h1 : Real.exp (2 / ε) = (Real.exp (-(2 / ε)))⁻¹ := by rw [Real.exp_neg, inv_inv]
      rw [h1]
      exact (inv_lt_inv₀ (Real.exp_pos _) (sq_pos_of_ne_zero hu)).mpr hu2
    have h4 : Real.exp (2 / ε) < 4 + (u ^ 2)⁻¹ := by linarith
    have hlog : 2 / ε < Real.log (4 + (u ^ 2)⁻¹) := by
      calc 2 / ε = Real.log (Real.exp (2 / ε)) := (Real.log_exp _).symm
        _ < Real.log (4 + (u ^ 2)⁻¹) := Real.log_lt_log (Real.exp_pos _) h4
    have hlog_pos : 0 < Real.log (4 + (u ^ 2)⁻¹) := lt_trans zero_lt_one (hlog_gt1 u hu)
    rw [inv_lt_iff_one_lt_mul₀ hlog_pos]
    have hmul := mul_lt_mul_of_pos_left hlog hε
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    linarith
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (dh t) t := fun t => by
    by_cases ht : t = 0
    · subst ht
      simp only [dh, ↓reduceIte]
      rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlt⟩ := hinv_log_tendsto ε hε
      filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ),
        self_mem_nhdsWithin] with u hu hne
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      have hu_ne : u ≠ 0 := hne
      have hslope : u⁻¹ • (h (0 + u) - h 0) = (Real.log (4 + (u ^ 2)⁻¹))⁻¹ := by
        simp only [zero_add, smul_eq_mul, h, ↓reduceIte, hu_ne, sub_zero]
        field_simp [hu_ne]
      rw [hslope, Real.dist_eq, sub_zero,
        abs_of_pos (inv_pos.mpr (lt_trans zero_lt_one (hlog_gt1 u hu_ne)))]
      exact hlt u hu_ne hu
    · have hlog_pos : 0 < Real.log (4 + (t ^ 2)⁻¹) := lt_trans zero_lt_one (hlog_gt1 t ht)
      have h4_pos : 0 < 4 + (t ^ 2)⁻¹ := by positivity
      have h41_pos : 0 < 4 * t ^ 2 + 1 := by positivity
      have hd1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hd2 : HasDerivAt (fun u : ℝ => (u ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
        hd1.inv (pow_ne_zero 2 ht)
      have hd3 : HasDerivAt (fun u : ℝ => 4 + (u ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
        hd2.const_add 4
      have hd4 : HasDerivAt (fun u : ℝ => Real.log (4 + (u ^ 2)⁻¹))
          ((-(2 * t) / (t ^ 2) ^ 2) / (4 + (t ^ 2)⁻¹)) t := hd3.log h4_pos.ne'
      have hd5 := (hasDerivAt_id t).div hd4 hlog_pos.ne'
      have hev : h =ᶠ[𝓝 t] fun u => u / Real.log (4 + (u ^ 2)⁻¹) := by
        filter_upwards [isOpen_ne.mem_nhds ht] with u hu
        simp [h, hu]
      have hd_eq : (1 * Real.log (4 + (t ^ 2)⁻¹) -
            t * ((-(2 * t) / (t ^ 2) ^ 2) / (4 + (t ^ 2)⁻¹))) /
            (Real.log (4 + (t ^ 2)⁻¹)) ^ 2 = dh t := by
        simp only [dh, ht, ↓reduceIte]
        field_simp [ht, h4_pos.ne', h41_pos.ne', hlog_pos.ne']
        ring
      exact (hd5.congr_of_eventuallyEq hev).congr_deriv hd_eq
  have hdh_cont : Continuous dh := by
    rw [continuous_iff_continuousAt]
    intro t
    by_cases ht : t = 0
    · subst ht
      rw [ContinuousAt, Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ, hlt⟩ := hinv_log_tendsto (ε / 3) (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with u hu
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hu
      by_cases hu0 : u = 0
      · subst hu0; simp [dh, hε]
      · simp only [dh, hu0, ↓reduceIte, Real.dist_eq, sub_zero]
        have hlg : 1 < Real.log (4 + (u ^ 2)⁻¹) := hlog_gt1 u hu0
        have hlg_pos : 0 < Real.log (4 + (u ^ 2)⁻¹) := lt_trans zero_lt_one hlg
        have h41 : 1 ≤ 4 * u ^ 2 + 1 := by nlinarith [sq_nonneg u]
        have hterm1 : (Real.log (4 + (u ^ 2)⁻¹))⁻¹ < ε / 3 := hlt u hu0 hu
        have hterm2 : 2 / ((4 * u ^ 2 + 1) * (Real.log (4 + (u ^ 2)⁻¹)) ^ 2) ≤
            2 * (Real.log (4 + (u ^ 2)⁻¹))⁻¹ := by
          have hden : Real.log (4 + (u ^ 2)⁻¹) ≤
              (4 * u ^ 2 + 1) * (Real.log (4 + (u ^ 2)⁻¹)) ^ 2 := by
            have h1 : Real.log (4 + (u ^ 2)⁻¹) ≤ (Real.log (4 + (u ^ 2)⁻¹)) ^ 2 := by nlinarith
            nlinarith
          rw [show 2 * (Real.log (4 + (u ^ 2)⁻¹))⁻¹ = 2 / Real.log (4 + (u ^ 2)⁻¹) by
            rw [div_eq_mul_inv]]
          exact div_le_div_of_nonneg_left zero_le_two hlg_pos hden
        rw [abs_of_pos (by positivity :
          0 < 1 / Real.log (4 + (u ^ 2)⁻¹) +
            2 / ((4 * u ^ 2 + 1) * (Real.log (4 + (u ^ 2)⁻¹)) ^ 2)), one_div]
        linarith
    · have hev : dh =ᶠ[𝓝 t] fun u =>
          1 / Real.log (4 + (u ^ 2)⁻¹) +
            2 / ((4 * u ^ 2 + 1) * (Real.log (4 + (u ^ 2)⁻¹)) ^ 2) := by
        filter_upwards [isOpen_ne.mem_nhds ht] with u hu
        simp [dh, hu]
      refine ContinuousAt.congr ?_ hev.symm
      have hlog_pos : 0 < Real.log (4 + (t ^ 2)⁻¹) := lt_trans zero_lt_one (hlog_gt1 t ht)
      have h4_pos : 0 < 4 + (t ^ 2)⁻¹ := by positivity
      have h41_pos : 0 < 4 * t ^ 2 + 1 := by positivity
      have hc_inv : ContinuousAt (fun u : ℝ => (u ^ 2)⁻¹) t :=
        (continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 ht)
      have hc_4inv : ContinuousAt (fun u : ℝ => 4 + (u ^ 2)⁻¹) t :=
        continuousAt_const.add hc_inv
      have hc_log : ContinuousAt (fun u : ℝ => Real.log (4 + (u ^ 2)⁻¹)) t :=
        hc_4inv.log h4_pos.ne'
      have hc_41 : ContinuousAt (fun u : ℝ => 4 * u ^ 2 + 1) t :=
        (continuousAt_const.mul (continuousAt_id.pow 2)).add continuousAt_const
      exact (continuousAt_const.div hc_log hlog_pos.ne').add
        (continuousAt_const.div (hc_41.mul (hc_log.pow 2))
          (mul_ne_zero h41_pos.ne' (pow_ne_zero 2 hlog_pos.ne')))
  have hh_c1 : ContDiff ℝ 1 h := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hh_deriv t).differentiableAt, ?_⟩
    have : deriv h = dh := funext fun t => (hh_deriv t).deriv
    rwa [this]
  let γ : R3 → ℝ := fun x => 1 + (1 / 4) * B x * h (innerSL ℝ (b3 0) x)
  have hγ_c1 : ContDiff ℝ 1 γ :=
    contDiff_const.add
      ((contDiff_const.mul (B.contDiff (n := 1))).mul
        (hh_c1.comp (innerSL ℝ (b3 0)).contDiff))
  have hsupp : tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 := by
    have heq : (fun x => γ x - 1) = fun x => B x * ((1 / 4) * h (innerSL ℝ (b3 0) x)) :=
      funext fun x => by dsimp only [γ]; ring
    rw [heq]
    refine (tsupport_mul_subset_left (f := B)
      (g := fun x => (1 / 4) * h (innerSL ℝ (b3 0) x))).trans ?_
    rw [B.tsupport_eq]
  have hbnd : ∀ x : R3, (1 / 2 : ℝ) ≤ γ x ∧ γ x ≤ 3 / 2 := fun x => by
    rcases le_or_gt 1 ‖x‖ with hx | hx
    · have hB0 : B x = 0 := B.zero_of_le_dist (by rwa [dist_zero_right])
      dsimp only [γ]; rw [hB0]; norm_num
    · have hinner : |⟪b3 0, x⟫| ≤ 1 := by
        calc |⟪b3 0, x⟫| ≤ ‖b3 0‖ * ‖x‖ := abs_real_inner_le_norm _ _
          _ = ‖x‖ := by rw [b3.orthonormal.1 0, one_mul]
          _ ≤ 1 := hx.le
      have hh_le : |h ⟪b3 0, x⟫| ≤ 1 := by
        by_cases hz : ⟪b3 0, x⟫ = 0
        · rw [hz]; simp [h]
        · simp only [h, hz, ↓reduceIte, abs_div,
            abs_of_pos (lt_trans zero_lt_one (hlog_gt1 _ hz))]
          calc |⟪b3 0, x⟫| / Real.log (4 + (⟪b3 0, x⟫ ^ 2)⁻¹)
              ≤ 1 / 1 := div_le_div₀ zero_le_one hinner zero_lt_one (hlog_gt1 _ hz).le
            _ = 1 := div_one 1
      have hterm : |(1 / 4) * B x * h ⟪b3 0, x⟫| ≤ 1 / 4 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
          abs_of_nonneg B.nonneg]
        calc (1 / 4) * B x * |h ⟪b3 0, x⟫| ≤ (1 / 4) * 1 * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left B.le_one (by norm_num)) hh_le (abs_nonneg _)
                (by norm_num)
          _ = 1 / 4 := by ring
      have habs := abs_le.mp hterm
      dsimp only [γ]
      simp only [innerSL_apply_apply]
      constructor <;> linarith
  have hfd_ball : ∀ x : R3, ‖x‖ < 1 / 2 → fderiv ℝ γ x (b3 0) = (1 / 4) * dh ⟪b3 0, x⟫ := by
    intro x hx
    have hev : γ =ᶠ[𝓝 x] fun y => 1 + (1 / 4) * h (innerSL ℝ (b3 0) y) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show x ∈ Metric.ball (0 : R3) (1 / 2) by
        rwa [Metric.mem_ball, dist_zero_right])] with y hy
      have hB1 : B y = 1 := B.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      dsimp only [γ]; rw [hB1, mul_one]
    rw [hev.fderiv_eq]
    have hcomp : HasFDerivAt (fun y => h (innerSL ℝ (b3 0) y))
        (dh ⟪b3 0, x⟫ • innerSL ℝ (b3 0)) x :=
      (hh_deriv ⟪b3 0, x⟫).comp_hasFDerivAt x (innerSL ℝ (b3 0)).hasFDerivAt
    have hfull : HasFDerivAt (fun y => 1 + (1 / 4) * h (innerSL ℝ (b3 0) y))
        ((1 / 4 : ℝ) • (dh ⟪b3 0, x⟫ • innerSL ℝ (b3 0))) x :=
      (hcomp.const_mul (1 / 4 : ℝ)).const_add 1
    rw [hfull.fderiv]
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq,
      b3.orthonormal.1 0, one_pow, mul_one]
  refine ⟨γ, hγ_c1, hsupp, hbnd, fun α hα ⟨L₁, hL₁⟩ => ?_⟩
  let K : ℝ := max L₁ 0 + 1
  have hK_pos : 0 < K := by positivity
  let c_α : ℝ := α / (4 * (2 : ℝ) ^ (α / 4))
  have hcα_pos : 0 < c_α := by positivity
  let t : ℝ := min (1 / 4) ((c_α / (8 * K)) ^ ((α / 2)⁻¹))
  have ht_pos : 0 < t := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have ht_le : t ≤ 1 / 4 := min_le_left _ _
  have ht_lt_half : t < 1 / 2 := by linarith
  have hlog_ub : Real.log (4 + (t ^ 2)⁻¹) ≤ (4 / α) * (2 : ℝ) ^ (α / 4) * t ^ (-(α / 2)) := by
    have h4_le : 4 + (t ^ 2)⁻¹ ≤ 2 * (t ^ 2)⁻¹ := by
      have ht2 : t ^ 2 ≤ 1 / 16 := by nlinarith
      have h16 : (16 : ℝ) ≤ (t ^ 2)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (sq_pos_of_pos ht_pos)]; linarith
      linarith
    have hpos1 : 0 < (4 + (t ^ 2)⁻¹) ^ (α / 4) := Real.rpow_pos_of_pos (by positivity) _
    have hlog1 : Real.log ((4 + (t ^ 2)⁻¹) ^ (α / 4)) ≤ (4 + (t ^ 2)⁻¹) ^ (α / 4) := by
      linarith [Real.log_le_sub_one_of_pos hpos1]
    rw [Real.log_rpow (by positivity)] at hlog1
    have hpow_le : (4 + (t ^ 2)⁻¹) ^ (α / 4) ≤ (2 : ℝ) ^ (α / 4) * t ^ (-(α / 2)) := by
      calc (4 + (t ^ 2)⁻¹) ^ (α / 4)
          ≤ (2 * (t ^ 2)⁻¹) ^ (α / 4) :=
            Real.rpow_le_rpow (by positivity) h4_le (by positivity)
        _ = (2 : ℝ) ^ (α / 4) * ((t ^ 2)⁻¹) ^ (α / 4) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (α / 4) * t ^ (-(α / 2)) := by
            congr 1
            rw [show (t ^ 2)⁻¹ = t ^ (-2 : ℝ) by
              rw [Real.rpow_neg ht_pos.le, Real.rpow_two],
              ← Real.rpow_mul ht_pos.le]
            congr 1; ring
    have hmul := mul_le_mul_of_nonneg_left (hlog1.trans hpow_le) (show 0 ≤ 4 / α by positivity)
    have hlhs : (4 / α) * (α / 4 * Real.log (4 + (t ^ 2)⁻¹)) = Real.log (4 + (t ^ 2)⁻¹) := by
      field_simp [hα.ne']
    linarith [hlhs]
  have hdh_lb : c_α * t ^ (α / 2) ≤ dh t := by
    have hlog_pos : 0 < Real.log (4 + (t ^ 2)⁻¹) := lt_trans zero_lt_one (hlog_gt1 t ht_pos.ne')
    have h2_nn : 0 ≤ 2 / ((4 * t ^ 2 + 1) * (Real.log (4 + (t ^ 2)⁻¹)) ^ 2) := by positivity
    have h1 : c_α * t ^ (α / 2) ≤ 1 / Real.log (4 + (t ^ 2)⁻¹) := by
      rw [le_div_iff₀ hlog_pos]
      have hmul := mul_le_mul_of_nonneg_left hlog_ub (by positivity : 0 ≤ c_α * t ^ (α / 2))
      have hrhs : c_α * t ^ (α / 2) * ((4 / α) * (2 : ℝ) ^ (α / 4) * t ^ (-(α / 2))) = 1 := by
        have ht_cancel : t ^ (α / 2) * t ^ (-(α / 2)) = 1 := by
          rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]
        dsimp only [c_α]
        have h2p : (2 : ℝ) ^ (α / 4) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        calc α / (4 * (2 : ℝ) ^ (α / 4)) * t ^ (α / 2) *
              (4 / α * (2 : ℝ) ^ (α / 4) * t ^ (-(α / 2)))
            = (α / (4 * (2 : ℝ) ^ (α / 4)) * (4 / α * (2 : ℝ) ^ (α / 4))) *
              (t ^ (α / 2) * t ^ (-(α / 2))) := by ring
          _ = 1 * 1 := by rw [ht_cancel]; congr 1; field_simp [hα.ne', h2p]
          _ = 1 := one_mul 1
      linarith
    simp only [dh, ht_pos.ne', ↓reduceIte]
    linarith
  have hnorm_t : ‖t • b3 0‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, b3.orthonormal.1 0, mul_one]
  have hinner_t : ⟪b3 0, t • b3 0⟫ = t := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, b3.orthonormal.1 0, one_pow, mul_one]
  have hfd_t : fderiv ℝ γ (t • b3 0) (b3 0) = (1 / 4) * dh t := by
    rw [hfd_ball (t • b3 0) (by rwa [hnorm_t]), hinner_t]
  have hfd_0 : fderiv ℝ γ 0 (b3 0) = 0 := by
    rw [hfd_ball 0 (by simp), inner_zero_right]; simp [dh]
  have hlb : (1 / 4) * (c_α * t ^ (α / 2)) ≤ ‖fderiv ℝ γ (t • b3 0) - fderiv ℝ γ 0‖ := by
    have h1 : ‖(fderiv ℝ γ (t • b3 0) - fderiv ℝ γ 0) (b3 0)‖ ≤
        ‖fderiv ℝ γ (t • b3 0) - fderiv ℝ γ 0‖ := by
      simpa [b3.orthonormal.1 0] using (fderiv ℝ γ (t • b3 0) - fderiv ℝ γ 0).le_opNorm (b3 0)
    rw [sub_apply, hfd_t, hfd_0, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (by linarith [show 0 ≤ c_α * t ^ (α / 2) by positivity])] at h1
    linarith
  have hub := hL₁ (t • b3 0) 0
  rw [sub_zero, hnorm_t] at hub
  have ht_pow : t ^ (α / 2) ≤ c_α / (8 * K) := by
    have h1 : t ≤ (c_α / (8 * K)) ^ ((α / 2)⁻¹) := min_le_right _ _
    calc t ^ (α / 2) ≤ ((c_α / (8 * K)) ^ ((α / 2)⁻¹)) ^ (α / 2) :=
          Real.rpow_le_rpow ht_pos.le h1 (by positivity)
      _ = c_α / (8 * K) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by positivity), Real.rpow_one]
  have hta : t ^ α = t ^ (α / 2) * t ^ (α / 2) := by
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hK_ub : L₁ * t ^ α ≤ (c_α / 8) * t ^ (α / 2) := by
    have hL1_le : L₁ ≤ K := (le_max_left L₁ 0).trans (by dsimp only [K]; linarith)
    calc L₁ * t ^ α ≤ K * t ^ α :=
          mul_le_mul_of_nonneg_right hL1_le (Real.rpow_pos_of_pos ht_pos α).le
      _ = (K * t ^ (α / 2)) * t ^ (α / 2) := by rw [hta]; ring
      _ ≤ (K * (c_α / (8 * K))) * t ^ (α / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_pow hK_pos.le) (by positivity)
      _ = (c_α / 8) * t ^ (α / 2) := by field_simp [hK_pos.ne']
  have hpos_rhs : 0 < c_α * t ^ (α / 2) := mul_pos hcα_pos (Real.rpow_pos_of_pos ht_pos _)
  linarith

/-- **HABERMAN–TATARU (2013) 3D `C¹` CALDERÓN CAPSTONE (AH60):**
bundles (1) global 3D `C¹` Calderón uniqueness directly from weak `H¹(Q_L)` conormal DtN data
(`haberman_tataru_c1_calderon_3D_H1`) with ZERO second derivatives, ZERO Hölder modulus `α > 0`,
and ZERO smallness restriction; (2) explicit strict separation witness
`γ ∈ C¹ \ ⋃_{α > 0} C^{1, α}` (`haberman_tataru_c1_strict_separation_witness_3D`); and
(3) proved Lax–Milgram non-vacuity on the corner trace (`corner_trace_dirichlet_solvable`). -/
theorem haberman_tataru_c1_calderon_3D_capstone :
    (∀ {R L c_min C_max : ℝ} (hL : 0 < L) (_ : 0 ≤ R) (_ : 2 * R < L) (hc_min : 0 < c_min)
      {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂),
      tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R →
      ∀ (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      HasEqualWeakH1AnisoDtN hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
      γ₁ = γ₂) ∧
    (∃ γ : R3 → ℝ,
      ContDiff ℝ 1 γ ∧
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      (∀ x : R3, (1 / 2 : ℝ) ≤ γ x ∧ γ x ≤ 3 / 2) ∧
      ∀ α : ℝ, 0 < α →
        ¬∃ L₁ : ℝ, ∀ x y : R3, ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (_ : 0 < c_min)
      {A : AnisoMatR 3} (_ : ∀ i j : Fin 3, Continuous (fun x => A x i j))
      (_ : IsAnisoElliptic c_min C_max A),
      ∃! u : H1Box3 L,
        u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
          H10Box3 L hL ∧
        ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) :=
  ⟨fun {_ _ _ _} hL hR hRL hc_min {_ _} hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hdtn =>
      haberman_tataru_c1_calderon_3D_H1 hL hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hdtn,
    haberman_tataru_c1_strict_separation_witness_3D,
    fun {_ _ _} hL hc_min {_} hA_cont hE => corner_trace_dirichlet_solvable hL hc_min hA_cont hE⟩

end C1WeakAlessandriniAndUniqueness

end MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru
