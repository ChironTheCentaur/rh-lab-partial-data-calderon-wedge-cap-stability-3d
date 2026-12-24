/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
public import MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D

/-!
# Isakov Flat-Face Reflection Partial-Data 3D Calderón Uniqueness Without Known Collar (AH67)

Formalizes **Isakov's (2007) local partial-data 3D Calderón uniqueness theorem** on the cube
`Q_L = (-L/2, L/2]³` in the non-vacuous Hilbert Sobolev space `H¹(Q_L)` with weak conormal
Dirichlet-to-Neumann (DtN) pairing — with **ZERO known collar on the inaccessible flat face
`Γ₀ = {x ∈ ∂Q_L | x 0 = L/2}`**, **ZERO monotonicity**, **ZERO smallness**, and **ZERO `C²`
Dirichlet-solver assumption**.

## Architecture

1. **Section 1 — Local Partial-Data Weak `H¹(Q_L)` DtN Equality on `Γ × Γ` & `C²` Even Reflection:**
   - `VanishesPosFace0 L g`: vanishing on the inaccessible flat face `Γ₀ = {x 0 = L/2}`.
   - `HasEqualWeakH1IsakovFaceDtN` & `HasEqualWeakH1MeasIsakovFaceDtN`: true local partial-data
     equality `⟨Λ_{γ₁} g, φ⟩ = ⟨Λ_{γ₂} g, φ⟩` ONLY for `g, φ ∈ C²(ℝ³, ℝ)` BOTH vanishing on `Γ₀`
     (zero Dirichlet input and zero Neumann measurement on `Γ₀`).
   - `reflect0Lin`, `reflect0`, `evenReflect0`, `shiftedEven0`, and the exact `C²` reflection
     smoothness theorem `contDiff_evenReflect0` from `∂₀ γ = 0` on `{x 0 = L/2}` (allowing
     completely unknown, arbitrary values `γ(L/2, x₁, x₂) ≠ 1` and tangential variation right on
     the inaccessible face `Γ₀`).
2. **Section 2 — Reflection-Invariant Rotated `C²` CGO Quasimodes & Exact 4-Term Cancellation:**
   - `rotated_cgo_H1_signed_exists_3D`: `σ ∈ {-1, 1}` rotated smooth CGO quasimodes with
     `ε`-independent `H¹` remainder bounds via `cgo_dual_quasimode_H1_rem_3D`.
   - `isakovOmega ζ := (0, -ζ₂ / r_⊥, ζ₁ / r_⊥)` for `(ζ₁, ζ₂) ≠ (0, 0)`: satisfies `ω 0 = 0`,
     `‖ω‖ = 1`, `⟪ω, ζ⟫ = 0`, `⟪ω, reflect0Lin y⟫ = ⟪ω, y⟫`, and
     `(rotBasis3D hζ hω horth 1) 0 = r_⊥ / ‖ζ‖ > 0`.
   - Exact 4-term plane-wave product cancellation (`rotPlaneWave3D_cross_pos`,
     `rotPlaneWave3D_cross_neg`): real exponential factors `e^{±β ⟪ω, ·⟫}` cancel identically in
     ALL FOUR products of `v₁^odd · v₂^odd`, leaving pure norm-1 oscillations at frequency
     `±2 s (r_⊥ / ‖ζ‖)` in the cross terms.
3. **Section 3 — Odd-Reflected Alessandrini Bridge, Riemann–Lebesgue Killing & Isakov Uniqueness:**
   - Odd-reflected quasimodes `u_k^odd(x) = (√γ_k)⁻¹ (v_k(x - c) - v_k(R(x - c)))` vanish
     identically on `Γ₀`, enabling `HasEqualWeakH1IsakovFaceDtN`, `H¹₀` trace matching on all 6
     faces even when `γ₁ ≠ γ₂` on `Γ₀`, and `liouville_bilin_identity_C`.
   - Sending `ε → 0⁺` then `s → ∞` kills the cross terms via Mathlib's Riemann–Lebesgue lemma
     (`tendsto_integral_exp_inner_smul_cocompact`), yielding `𝓕(q₁^{sh} - q₂^{sh}) = 0` on the
     dense set `{(ζ₀, ζ₁, ζ₂) | (ζ₁, ζ₂) ≠ (0, 0)}`, hence everywhere by continuity, and
     `γ₁ = γ₂` everywhere on `closedBox3 L` (including right on `Γ₀`) via
     `liouville_potential_to_cond_uniqueness_ND` on the doubled cube `Q_{3L}`
     (`isakov_partial_data_calderon_uniqueness_3D_H1`).
4. **Section 4 — Non-Vacuous Face-Peaked Witness (`γ ≠ 1` on `Γ₀`), Measurable `L∞` Anisotropic
   Local-Data Monotone Uniqueness (Zero `∂₀ A = 0`), & Capstone:**
   - Explicit `C²` non-constant witness `isakovFacePeakedCond` peaked at `(L/2, 0, 0) ∈ Γ₀` with
     `γ(L/2, 0, 0) = 1 + c ≠ 1`, distinguished from `1` by its local DtN map on `Γ × Γ`, and
     admitting a unique weak `H¹` solution on `cornerSqTrace L`.
   - `isakov_face_measurable_aniso_monotone_ge_const_bg_3D_H1`: for ANY constant SPD matrix `M₀`
     and ANY measurable `L∞` elliptic symmetric tensor `A₂ ⪰ M₀` (zero regularity, zero collar,
     zero normal-derivative condition on `Γ₀`), equal local DtN on `Γ × Γ` forces `A₂ =ᵐ M₀`,
     proved via three explicit `M₀`-harmonic polynomials vanishing on `Γ₀`.
   - `isakov_partial_data_calderon_3D_capstone`.

## Attribution & Honest Scope

Formalizes Isakov (2007), *On uniqueness in the inverse conductivity problem with local data*,
Inverse Problems & Imaging 1(1), 95–105, on the 3D cube `Q_L` with one inaccessible flat face
`Γ₀ = {x 0 = L/2}` in the non-vacuous Hilbert Sobolev space `H¹(Q_L)`. The `C²` even-reflection
uniqueness theorem requires `∂₀ γ_k = 0` on `Γ₀` (allowing arbitrary unknown values
`γ_k(L/2, x₁, x₂) ≠ 1` and tangential/second-normal derivatives on `Γ₀`, with zero known collar
near `Γ₀`) and accessible-face background agreement near `∂Q_L \ Γ₀`; the measurable `L∞`
anisotropic monotone theorem requires zero regularity and zero normal-derivative condition on `Γ₀`.
Arbitrary non-flat / non-spherical inaccessible boundaries without a known collar remain open in 3D.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D

open MeasureTheory Filter Topology Real Matrix Laplacian
open scoped BigOperators RealInnerProductSpace ENNReal Matrix ComplexConjugate FourierTransform

open MathlibExt.Analysis.Scattering.BeltramiCGOInversion
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversion3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderonUnrestricted3D hiding b3
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.IsakovFlatFaceReflection3D

/-! ## Section 0: Small Shared Helpers -/

section SharedHelpers

def mk3 (a b c : ℝ) : R3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma mk3_0 (a b c : ℝ) : mk3 a b c 0 = a := rfl
@[simp] lemma mk3_1 (a b c : ℝ) : mk3 a b c 1 = b := rfl
@[simp] lemma mk3_2 (a b c : ℝ) : mk3 a b c 2 = c := rfl

private lemma mem_closedBox3_iff {L : ℝ} {x : R3} :
    x ∈ closedBox3 L ↔ ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    have hj : (boxCoordEquiv b3 y) j = y j := by
      have h1 : ⟪b3 j, boxCoordEquiv b3 y⟫ = (boxCoordEquiv b3 y) j := by
        simp [b3, EuclideanSpace.inner_single_left]
      rw [← h1, boxCoordEquiv_apply, ← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rw [hj]; exact hy j (Set.mem_univ _)
  · intro hx
    refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
    ext j
    have h1 : ⟪b3 j, boxCoordEquiv b3 (fun k => x k)⟫ = (boxCoordEquiv b3 (fun k => x k)) j := by
      simp [b3, EuclideanSpace.inner_single_left]
    rw [← h1, boxCoordEquiv_apply, ← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma continuous_finsetSum_isakov {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_box3_R {L : ℝ} {f : R3 → ℝ} (hf : Continuous f) :
    IntegrableOn f (boxSetND b3 L) volume :=
  (memLp_two_μBox3_of_continuous L hf).integrable one_le_two

private lemma laplacian_sub_c {f g : R3 → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : R3) :
    laplacian (fun z => f z - g z) x = laplacian f x - laplacian g x := by
  rw [laplacian_eq_sum_dirDeriv2 b3, laplacian_eq_sum_dirDeriv2 b3,
    laplacian_eq_sum_dirDeriv2 b3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dirDeriv_dirDeriv b3 j (hf.sub hg), ← dirDeriv_dirDeriv b3 j hf,
    ← dirDeriv_dirDeriv b3 j hg]
  have hd1 : dirDeriv b3 j (fun z => f z - g z) = fun z => dirDeriv b3 j f z - dirDeriv b3 j g z :=
    funext fun z => by
      unfold dirDeriv
      have hfd := (hf.differentiable (by norm_num) z).hasFDerivAt.sub
        (hg.differentiable (by norm_num) z).hasFDerivAt
      change fderiv ℝ (f - g) z (b3 j) = _
      rw [hfd.fderiv]; rfl
  rw [hd1]
  unfold dirDeriv
  have hfd2 := ((contDiff_dirDeriv b3 j hf).differentiable one_ne_zero x).hasFDerivAt.sub
    ((contDiff_dirDeriv b3 j hg).differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (dirDeriv b3 j f - dirDeriv b3 j g) x (b3 j) = _
  rw [hfd2.fderiv]; rfl

private lemma continuous_liouvillePotentialReal {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (hp : ∀ w, 0 < f w) : Continuous (liouvillePotentialReal f) := by
  have hs := contDiff_realCondSqrt hf hp
  have hl : Continuous (laplacian (realCondSqrt f)) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 b3 (realCondSqrt f))]
    exact continuous_finsetSum_isakov _ fun j _ => continuous_dirDeriv2 b3 j hs
  exact hl.div hs.continuous (realCondSqrt_ne_zero hp)

private lemma norm_exp_I_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

end SharedHelpers

/-! ## Section 1: Local Partial-Data DtN on `Γ × Γ` & `C²` Even Reflection Across `Γ₀` -/

section IsakovFaceDtNAndEvenReflection

/-- A real function `g : R3 → ℝ` vanishes on the **inaccessible flat face**
`Γ₀ = {x ∈ ∂Q_L | x 0 = L/2}` of the cube `Q_L = [-L/2, L/2]³`. -/
def VanishesPosFace0 (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    g (boxPoint b3 0 (L / 2) y) = 0

/-- **Local Partial-Data Weak `H¹(Q_L)` DtN Equality on `Γ × Γ` (`Γ = ∂Q_L \ Γ₀`):**
Both Dirichlet boundary inputs `g` and Neumann test functions `φ` vanish identically on the
inaccessible flat face `Γ₀ = {x 0 = L/2}`. Zero measurements and zero boundary inputs are
supported on `Γ₀`. -/
def HasEqualWeakH1IsakovFaceDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    VanishesPosFace0 L g → VanishesPosFace0 L φ →
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num)))

/-- Measurable `L∞` anisotropic local partial-data weak `H¹(Q_L)` DtN equality on `Γ × Γ`
(zero Dirichlet input and zero Neumann measurement on the inaccessible face `Γ₀ = {x 0 = L/2}`). -/
def HasEqualWeakH1MeasIsakovFaceDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    VanishesPosFace0 L g → VanishesPosFace0 L φ →
    weakAnisoDtNPairingMeas hL hc_min hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) =
    weakAnisoDtNPairingMeas hL hc_min hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num)))

/-- Complexification of `HasEqualWeakH1IsakovFaceDtN`: equal weak complex DtN pairings for all
`C²` complex traces `g₁, g₂` vanishing on the inaccessible face `Γ₀`. -/
theorem weakIsoDtNPairingC_eq_of_isakovFaceDtN {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1IsakovFaceDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂)
    {g₁ g₂ : R3 → ℂ} (hg₁ : ContDiff ℝ 2 g₁) (hg₂ : ContDiff ℝ 2 g₂)
    (hvan₁ : ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
      g₁ (boxPoint b3 0 (L / 2) y) = 0)
    (hvan₂ : ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
      g₂ (boxPoint b3 0 (L / 2) y) = 0) :
    weakIsoDtNPairingC hL hc_min hγ₁ hbnd₁
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
        (embH1C L hL g₂ (hg₂.of_le (by norm_num))) =
      weakIsoDtNPairingC hL hc_min hγ₂ hbnd₂
        (embH1C L hL g₁ (hg₁.of_le (by norm_num)))
        (embH1C L hL g₂ (hg₂.of_le (by norm_num))) := by
  have hg1r : ContDiff ℝ 2 (fun x => (g₁ x).re) := Complex.reCLM.contDiff.comp hg₁
  have hg1i : ContDiff ℝ 2 (fun x => (g₁ x).im) := Complex.imCLM.contDiff.comp hg₁
  have hg2r : ContDiff ℝ 2 (fun x => (g₂ x).re) := Complex.reCLM.contDiff.comp hg₂
  have hg2i : ContDiff ℝ 2 (fun x => (g₂ x).im) := Complex.imCLM.contDiff.comp hg₂
  have hv1r : VanishesPosFace0 L (fun x => (g₁ x).re) := fun y hy => by simp [hvan₁ y hy]
  have hv1i : VanishesPosFace0 L (fun x => (g₁ x).im) := fun y hy => by simp [hvan₁ y hy]
  have hv2r : VanishesPosFace0 L (fun x => (g₂ x).re) := fun y hy => by simp [hvan₂ y hy]
  have hv2i : VanishesPosFace0 L (fun x => (g₂ x).im) := fun y hy => by simp [hvan₂ y hy]
  unfold weakIsoDtNPairingC h1AnisoBilinC weakAnisoDirichletLiftC embH1C
  have hrr := hdtn _ _ hg1r hg2r hv1r hv2r
  have hii := hdtn _ _ hg1i hg2i hv1i hv2i
  have hri := hdtn _ _ hg1r hg2i hv1r hv2i
  have hir := hdtn _ _ hg1i hg2r hv1i hv2r
  unfold weakAnisoDtNPairing at hrr hii hri hir
  rw [hrr, hii, hri, hir]

/-- Linear isometric reflection across `{x 0 = 0}`: `(x₀, x₁, x₂) ↦ (-x₀, x₁, x₂)`. -/
def reflect0Lin : R3 ≃ₗᵢ[ℝ] R3 :=
  reflectLin (b3.orthonormal.1 0)

lemma b3_0_apply (k : Fin 3) : (b3 0) k = if k = 0 then 1 else 0 := by
  simp [b3, EuclideanSpace.basisFun_apply]

lemma inner_b3_zero (x : R3) : ⟪x, b3 0⟫ = x 0 := by
  rw [real_inner_comm]
  simp [b3, EuclideanSpace.inner_single_left]

lemma reflect0Lin_apply_0 (x : R3) : (reflect0Lin x) 0 = -x 0 := by
  change (x - (2 * ⟪x, b3 0⟫) • b3 0) 0 = -x 0
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, inner_b3_zero, b3_0_apply]
  simp; ring

lemma reflect0Lin_apply_1 (x : R3) : (reflect0Lin x) 1 = x 1 := by
  change (x - (2 * ⟪x, b3 0⟫) • b3 0) 1 = x 1
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]
  simp

lemma reflect0Lin_apply_2 (x : R3) : (reflect0Lin x) 2 = x 2 := by
  change (x - (2 * ⟪x, b3 0⟫) • b3 0) 2 = x 2
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]
  simp

lemma reflect0Lin_involutive (x : R3) : reflect0Lin (reflect0Lin x) = x :=
  reflectLinFun_involutive (b3.orthonormal.1 0) x

lemma reflect0Lin_eq_self_of_zero {x : R3} (h0 : x 0 = 0) : reflect0Lin x = x := by
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [reflect0Lin_apply_0, h0, neg_zero]
  · exact reflect0Lin_apply_1 x
  · exact reflect0Lin_apply_2 x

lemma reflect0Lin_b3_0 : reflect0Lin (b3 0) = -(b3 0) := by
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [reflect0Lin_apply_0, PiLp.neg_apply]
  · rw [reflect0Lin_apply_1, PiLp.neg_apply, b3_0_apply]; simp
  · rw [reflect0Lin_apply_2, PiLp.neg_apply, b3_0_apply]; simp

/-- Affine reflection across the inaccessible face hyperplane `{x 0 = L/2}`:
`(x₀, x₁, x₂) ↦ (L - x₀, x₁, x₂)`. -/
def reflect0 (L : ℝ) (x : R3) : R3 :=
  reflectPlane (b3 0) ((L / 2) • b3 0) x

lemma reflect0_eq_add (L : ℝ) (x : R3) :
    reflect0 L x = reflect0Lin x + L • b3 0 := by
  unfold reflect0 reflect0Lin
  rw [reflectPlane_eq_reflectLin_add (b3.orthonormal.1 0), real_inner_smul_left,
    real_inner_self_eq_norm_sq, b3.orthonormal.1 0, one_pow, mul_one]
  congr 2; ring

lemma reflect0_apply_0 (L : ℝ) (x : R3) : (reflect0 L x) 0 = L - x 0 := by
  rw [reflect0_eq_add, PiLp.add_apply, reflect0Lin_apply_0, PiLp.smul_apply, smul_eq_mul,
    b3_0_apply]
  simp; ring

lemma reflect0_apply_1 (L : ℝ) (x : R3) : (reflect0 L x) 1 = x 1 := by
  rw [reflect0_eq_add, PiLp.add_apply, reflect0Lin_apply_1, PiLp.smul_apply, smul_eq_mul,
    b3_0_apply]
  simp

lemma reflect0_apply_2 (L : ℝ) (x : R3) : (reflect0 L x) 2 = x 2 := by
  rw [reflect0_eq_add, PiLp.add_apply, reflect0Lin_apply_2, PiLp.smul_apply, smul_eq_mul,
    b3_0_apply]
  simp

lemma reflect0_involutive (L : ℝ) (x : R3) : reflect0 L (reflect0 L x) = x :=
  reflectPlane_involutive (b3.orthonormal.1 0) ((L / 2) • b3 0) x

lemma reflect0_eq_self_of_eq {L : ℝ} {x : R3} (hx : x 0 = L / 2) : reflect0 L x = x := by
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [reflect0_apply_0, hx]; ring
  · exact reflect0_apply_1 L x
  · exact reflect0_apply_2 L x

lemma reflect0_shift (L : ℝ) (y : R3) :
    reflect0 L ((L / 2) • b3 0 + y) = (L / 2) • b3 0 + reflect0Lin y := by
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [reflect0_apply_0, PiLp.add_apply, PiLp.add_apply, reflect0Lin_apply_0, PiLp.smul_apply,
      smul_eq_mul, b3_0_apply]; simp; ring
  · rw [reflect0_apply_1, PiLp.add_apply, PiLp.add_apply, reflect0Lin_apply_1]
  · rw [reflect0_apply_2, PiLp.add_apply, PiLp.add_apply, reflect0Lin_apply_2]

lemma boxPoint_0_apply (t : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 0 t y 0 = t ∧ boxPoint b3 0 t y 1 = y 0 ∧ boxPoint b3 0 t y 2 = y 1 := by
  have h0 : boxPoint b3 0 t y 0 = t := by
    have h := boxPoint_inner_same b3 0 t y
    rwa [show ⟪b3 0, boxPoint b3 0 t y⟫ = boxPoint b3 0 t y 0 by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  have h1 : boxPoint b3 0 t y 1 = y 0 := by
    have h := boxPoint_inner_succAbove b3 0 t y 0
    have hs : (0 : Fin 3).succAbove (0 : Fin 2) = 1 := rfl
    rw [hs] at h
    rwa [show ⟪b3 1, boxPoint b3 0 t y⟫ = boxPoint b3 0 t y 1 by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  have h2 : boxPoint b3 0 t y 2 = y 1 := by
    have h := boxPoint_inner_succAbove b3 0 t y 1
    have hs : (0 : Fin 3).succAbove (1 : Fin 2) = 2 := rfl
    rw [hs] at h
    rwa [show ⟪b3 2, boxPoint b3 0 t y⟫ = boxPoint b3 0 t y 2 by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  exact ⟨h0, h1, h2⟩

lemma eq_boxPoint_0_of_apply_0 {L : ℝ} {x : R3} (hx : x 0 = L / 2) :
    x = boxPoint b3 0 (L / 2) ![x 1, x 2] := by
  have hbp := boxPoint_0_apply (L / 2) ![x 1, x 2]
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact hx.trans hbp.1.symm
  · exact hbp.2.1.symm
  · exact hbp.2.2.symm

/-- Even reflection of `γ : R3 → ℝ` across the hyperplane `{x 0 = L/2}`:
agrees with `γ` on `{x 0 ≤ L/2}` and equals `γ (reflect0 L x)` on `{x 0 > L/2}`. -/
def evenReflect0 (L : ℝ) (γ : R3 → ℝ) (x : R3) : ℝ :=
  if x 0 ≤ L / 2 then γ x else γ (reflect0 L x)

lemma evenReflect0_of_le {L : ℝ} {γ : R3 → ℝ} {x : R3} (hx : x 0 ≤ L / 2) :
    evenReflect0 L γ x = γ x := by
  unfold evenReflect0; exact ite_eq_left_iff.mpr fun h => absurd hx h

lemma evenReflect0_of_ge {L : ℝ} {γ : R3 → ℝ} {x : R3} (hx : L / 2 ≤ x 0) :
    evenReflect0 L γ x = γ (reflect0 L x) := by
  unfold evenReflect0
  split_ifs with h
  · rw [reflect0_eq_self_of_eq (le_antisymm h hx)]
  · rfl

lemma evenReflect0_reflect0 (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    evenReflect0 L γ (reflect0 L x) = evenReflect0 L γ x := by
  by_cases hx : x 0 ≤ L / 2
  · rw [evenReflect0_of_le hx, evenReflect0_of_ge (by rw [reflect0_apply_0]; linarith),
      reflect0_involutive]
  · push Not at hx
    rw [evenReflect0_of_ge hx.le, evenReflect0_of_le (by rw [reflect0_apply_0]; linarith)]

/-- Shifted even reflection centered at `(L/2, 0, 0)`: `y ↦ evenReflect0 L γ ((L/2) e₀ + y)`. -/
def shiftedEven0 (L : ℝ) (γ : R3 → ℝ) (y : R3) : ℝ :=
  evenReflect0 L γ ((L / 2) • b3 0 + y)

lemma shiftedEven0_even (L : ℝ) (γ : R3 → ℝ) (y : R3) :
    shiftedEven0 L γ (reflect0Lin y) = shiftedEven0 L γ y := by
  unfold shiftedEven0
  rw [← reflect0_shift L y, evenReflect0_reflect0]

private lemma continuous_evenReflect0 {L : ℝ} {γ : R3 → ℝ} (hγ : Continuous γ) :
    Continuous (evenReflect0 L γ) := by
  have hc0 : Continuous (fun x : R3 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have href : Continuous (reflect0 L) := (contDiff_reflectPlane (b3.orthonormal.1 0) _).continuous
  exact hγ.if_le (hγ.comp href) hc0 continuous_const fun x hx => by
    rw [reflect0_eq_self_of_eq hx]

/-- Helper: gluing two `HasFDerivAt` germs across the hyperplane `{x 0 = L/2}` when they agree on
the hyperplane. -/
private lemma hasFDerivAt_piecewise_halfplane {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {F f₁ f₂ : R3 → E} {D : R3 →L[ℝ] E} {x : R3}
    (hx : x 0 = L / 2)
    (h1 : ∀ z, z 0 ≤ L / 2 → F z = f₁ z)
    (h2 : ∀ z, L / 2 ≤ z 0 → F z = f₂ z)
    (hd1 : HasFDerivAt f₁ D x) (hd2 : HasFDerivAt f₂ D x) :
    HasFDerivAt F D x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hd1 hd2 ⊢
  rw [Asymptotics.isLittleO_iff] at hd1 hd2 ⊢
  intro c hc
  filter_upwards [hd1 hc, hd2 hc] with h hh1 hh2
  by_cases hle : (x + h) 0 ≤ L / 2
  · rw [h1 (x + h) hle, h1 x hx.le]; exact hh1
  · push Not at hle
    rw [h2 (x + h) hle.le, h2 x hx.ge]; exact hh2

/-- **Exact `C²` Smoothness of Even Reflection Across `{x 0 = L/2}`:**
If `γ : R3 → ℝ` is `ContDiff ℝ 2` and has vanishing normal derivative `∂₀ γ = 0` everywhere on
the hyperplane `{x 0 = L/2}` (with completely arbitrary values and tangential/second-normal
derivatives on `{x 0 = L/2}`!), then its even reflection `evenReflect0 L γ` is globally
`ContDiff ℝ 2` on `ℝ³`! -/
theorem contDiff_evenReflect0 {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd : ∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0) :
    ContDiff ℝ 2 (evenReflect0 L γ) := by
  set R : R3 →L[ℝ] R3 := reflect0Lin.toContinuousLinearMap
  have hR_decomp : ∀ v : R3, R v = v - (2 * v 0) • b3 0 := fun v => by
    change v - (2 * ⟪v, b3 0⟫) • b3 0 = v - (2 * v 0) • b3 0
    rw [inner_b3_zero]
  have hnd_eq : ∀ x : R3, x 0 = L / 2 → fderiv ℝ γ x (b3 0) = 0 := fun x hx => by
    rw [eq_boxPoint_0_of_apply_0 hx]; exact hnd ![x 1, x 2]
  have href_fd : ∀ x : R3, HasFDerivAt (reflect0 L) R x := fun x => by
    have hfun : reflect0 L = fun z => R z + L • b3 0 := funext fun z => reflect0_eq_add L z
    rw [hfun]; exact R.hasFDerivAt.add_const (L • b3 0)
  have hγ1 : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hγ_df_cd : ContDiff ℝ 1 (fderiv ℝ γ) := hγ.fderiv_right (m := 1) (by norm_num)
  have hγ_df_diff : Differentiable ℝ (fderiv ℝ γ) := hγ_df_cd.differentiable one_ne_zero
  -- Explicit first derivative D1 of evenReflect0 L γ
  let D1 : R3 → (R3 →L[ℝ] ℝ) := fun x =>
    if x 0 ≤ L / 2 then fderiv ℝ γ x else (fderiv ℝ γ (reflect0 L x)).comp R
  have hD1_eq_at : ∀ x : R3, x 0 = L / 2 → (fderiv ℝ γ (reflect0 L x)).comp R = fderiv ℝ γ x := by
    intro x hx
    rw [reflect0_eq_self_of_eq hx]
    ext v
    simp only [ContinuousLinearMap.comp_apply, hR_decomp v, map_sub, map_smul, smul_eq_mul,
      hnd_eq x hx, mul_zero, sub_zero]
  have hD1_le : ∀ x : R3, x 0 ≤ L / 2 → D1 x = fderiv ℝ γ x := fun x hx => by
    dsimp only [D1]; exact ite_eq_left_iff.mpr fun h => absurd hx h
  have hD1_ge : ∀ x : R3, L / 2 ≤ x 0 → D1 x = (fderiv ℝ γ (reflect0 L x)).comp R := fun x hx => by
    dsimp only [D1]
    split_ifs with h
    · exact (hD1_eq_at x (le_antisymm h hx)).symm
    · rfl
  have hfd_even : ∀ x : R3, HasFDerivAt (evenReflect0 L γ) (D1 x) x := by
    intro x
    have hc0 : Continuous (fun z : R3 => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    by_cases hlt : x 0 < L / 2
    · have hev : evenReflect0 L γ =ᶠ[𝓝 x] γ :=
        Filter.eventually_of_mem ((isOpen_lt hc0 continuous_const).mem_nhds hlt)
          fun z hz => evenReflect0_of_le hz.le
      rw [hD1_le x hlt.le]
      exact (hγ1 x).hasFDerivAt.congr_of_eventuallyEq hev
    · by_cases hgt : L / 2 < x 0
      · have hev : evenReflect0 L γ =ᶠ[𝓝 x] fun z => γ (reflect0 L z) :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const hc0).mem_nhds hgt)
            fun z hz => evenReflect0_of_ge hz.le
        rw [hD1_ge x hgt.le]
        exact ((hγ1 (reflect0 L x)).hasFDerivAt.comp x (href_fd x)).congr_of_eventuallyEq hev
      · have heq : x 0 = L / 2 := by linarith
        rw [hD1_le x heq.le]
        refine hasFDerivAt_piecewise_halfplane heq (fun z hz => evenReflect0_of_le hz)
          (fun z hz => evenReflect0_of_ge hz) (hγ1 x).hasFDerivAt ?_
        rw [← hD1_eq_at x heq]
        exact (hγ1 (reflect0 L x)).hasFDerivAt.comp x (href_fd x)
  have hfderiv_eq : fderiv ℝ (evenReflect0 L γ) = D1 := funext fun x => (hfd_even x).fderiv
  -- Now prove ContDiff ℝ 1 D1 by computing its explicit Fréchet derivative D2!
  let postR : (R3 →L[ℝ] ℝ) →L[ℝ] (R3 →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ R3 R3 ℝ).flip R
  let D2_right : R3 → (R3 →L[ℝ] (R3 →L[ℝ] ℝ)) := fun x =>
    postR.comp ((fderiv ℝ (fderiv ℝ γ) (reflect0 L x)).comp R)
  have hD2_right_apply : ∀ (x u v : R3),
      D2_right x u v = fderiv ℝ (fderiv ℝ γ) (reflect0 L x) (R u) (R v) := fun _ _ _ => rfl
  -- Key Hessian symmetry + tangential vanishing of ∂₀ γ on {x 0 = L/2}:
  have hD2_eq_at : ∀ x : R3, x 0 = L / 2 → D2_right x = fderiv ℝ (fderiv ℝ γ) x := by
    intro x hx
    have htang : ∀ u : R3, u 0 = 0 → fderiv ℝ (fderiv ℝ γ) x u (b3 0) = 0 := by
      intro u hu
      have hcurve : ∀ t : ℝ, (x + t • u) 0 = L / 2 := fun t => by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx, hu, mul_zero, add_zero]
      have hconst0 : (fun t : ℝ => fderiv ℝ γ (x + t • u) (b3 0)) = fun _ => 0 :=
        funext fun t => hnd_eq (x + t • u) (hcurve t)
      have hlin : HasDerivAt (fun t : ℝ => x + t • u) u (0 : ℝ) := by
        have h1 := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const u)
        rw [zero_add, one_smul] at h1
        exact h1
      have hcomp_eval : HasFDerivAt (fun z : R3 => fderiv ℝ γ z (b3 0))
          ((ContinuousLinearMap.apply ℝ ℝ (b3 0)).comp (fderiv ℝ (fderiv ℝ γ) x)) x :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 0)).hasFDerivAt.comp x (hγ_df_diff x).hasFDerivAt
      have hcomp_at : HasFDerivAt (fun z : R3 => fderiv ℝ γ z (b3 0))
          ((ContinuousLinearMap.apply ℝ ℝ (b3 0)).comp (fderiv ℝ (fderiv ℝ γ) x))
          (x + (0 : ℝ) • u) := by simpa using hcomp_eval
      have hderiv_val : HasDerivAt (fun t : ℝ => fderiv ℝ γ (x + t • u) (b3 0))
          (((ContinuousLinearMap.apply ℝ ℝ (b3 0)).comp (fderiv ℝ (fderiv ℝ γ) x)) u) (0 : ℝ) := by
        convert hcomp_at.comp_hasDerivAt (0 : ℝ) hlin; rfl
      have hderiv_zero : HasDerivAt (fun t : ℝ => fderiv ℝ γ (x + t • u) (b3 0)) 0 (0 : ℝ) := by
        rw [hconst0]; exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
      exact hderiv_val.unique hderiv_zero
    have hsymm := (hγ.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    ext u v
    rw [hD2_right_apply, reflect0_eq_self_of_eq hx]
    set u_t : R3 := u - (u 0) • b3 0
    set v_t : R3 := v - (v 0) • b3 0
    have hut0 : u_t 0 = 0 := by
      dsimp only [u_t]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
    have hvt0 : v_t 0 = 0 := by
      dsimp only [v_t]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
    have hu_eq : u = u_t + (u 0) • b3 0 := by dsimp only [u_t]; abel
    have hv_eq : v = v_t + (v 0) • b3 0 := by dsimp only [v_t]; abel
    have hRu_eq : R u = u_t - (u 0) • b3 0 := by
      rw [hR_decomp u]; dsimp only [u_t]; module
    have hRv_eq : R v = v_t - (v 0) • b3 0 := by
      rw [hR_decomp v]; dsimp only [v_t]; module
    have h1 : fderiv ℝ (fderiv ℝ γ) x u_t (b3 0) = 0 := htang u_t hut0
    have h2 : fderiv ℝ (fderiv ℝ γ) x (b3 0) v_t = 0 := by
      rw [hsymm (b3 0) v_t]; exact htang v_t hvt0
    conv_lhs => rw [hRu_eq, hRv_eq]
    conv_rhs => rw [hu_eq, hv_eq]
    simp only [map_sub, map_add, map_smul, sub_apply, add_apply, smul_apply, smul_eq_mul, h1, h2]
    ring
  let D2 : R3 → (R3 →L[ℝ] (R3 →L[ℝ] ℝ)) := fun x =>
    if x 0 ≤ L / 2 then fderiv ℝ (fderiv ℝ γ) x else D2_right x
  have hD2_le : ∀ x : R3, x 0 ≤ L / 2 → D2 x = fderiv ℝ (fderiv ℝ γ) x := fun x hx => by
    dsimp only [D2]; exact ite_eq_left_iff.mpr fun h => absurd hx h
  have hD2_ge : ∀ x : R3, L / 2 ≤ x 0 → D2 x = D2_right x := fun x hx => by
    dsimp only [D2]
    split_ifs with h
    · exact (hD2_eq_at x (le_antisymm h hx)).symm
    · rfl
  have hfd_D1_right : ∀ x : R3,
      HasFDerivAt (fun z => (fderiv ℝ γ (reflect0 L z)).comp R) (D2_right x) x := fun x => by
    have hcomp : HasFDerivAt (fun z => fderiv ℝ γ (reflect0 L z))
        ((fderiv ℝ (fderiv ℝ γ) (reflect0 L x)).comp R) x :=
      (hγ_df_diff (reflect0 L x)).hasFDerivAt.comp x (href_fd x)
    exact postR.hasFDerivAt.comp x hcomp
  have hfd_D1 : ∀ x : R3, HasFDerivAt D1 (D2 x) x := by
    intro x
    have hc0 : Continuous (fun z : R3 => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    by_cases hlt : x 0 < L / 2
    · have hev : D1 =ᶠ[𝓝 x] fderiv ℝ γ :=
        Filter.eventually_of_mem ((isOpen_lt hc0 continuous_const).mem_nhds hlt)
          fun z hz => hD1_le z hz.le
      rw [hD2_le x hlt.le]
      exact (hγ_df_diff x).hasFDerivAt.congr_of_eventuallyEq hev
    · by_cases hgt : L / 2 < x 0
      · have hev : D1 =ᶠ[𝓝 x] fun z => (fderiv ℝ γ (reflect0 L z)).comp R :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const hc0).mem_nhds hgt)
            fun z hz => hD1_ge z hz.le
        rw [hD2_ge x hgt.le]
        exact (hfd_D1_right x).congr_of_eventuallyEq hev
      · have heq : x 0 = L / 2 := by linarith
        rw [hD2_le x heq.le]
        refine hasFDerivAt_piecewise_halfplane heq hD1_le hD1_ge (hγ_df_diff x).hasFDerivAt ?_
        rw [← hD2_eq_at x heq]
        exact hfd_D1_right x
  have hD2_cont : Continuous D2 := by
    have hc0 : Continuous (fun z : R3 => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have href_cont : Continuous (reflect0 L) :=
      (contDiff_reflectPlane (b3.orthonormal.1 0) _).continuous
    have hleft_cont : Continuous (fderiv ℝ (fderiv ℝ γ)) := hγ_df_cd.continuous_fderiv one_ne_zero
    have hright_cont : Continuous D2_right :=
      continuous_const.clm_comp ((hleft_cont.comp href_cont).clm_comp continuous_const)
    exact hleft_cont.if_le hright_cont hc0 continuous_const fun x hx => (hD2_eq_at x hx).symm
  have hD1_cd : ContDiff ℝ 1 D1 := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x => (hfd_D1 x).differentiableAt, ?_⟩
    have hf : fderiv ℝ D1 = D2 := funext fun x => (hfd_D1 x).fderiv
    rw [hf]; exact hD2_cont
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_fderiv]
  refine ⟨fun x => (hfd_even x).differentiableAt, by simp, ?_⟩
  rw [hfderiv_eq]; exact hD1_cd

lemma contDiff_shiftedEven0 {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd : ∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0) :
    ContDiff ℝ 2 (shiftedEven0 L γ) :=
  (contDiff_evenReflect0 hγ hnd).comp (contDiff_const.add contDiff_id)

lemma shiftedEven0_bounds {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (y : R3) :
    c_min ≤ shiftedEven0 L γ y ∧ shiftedEven0 L γ y ≤ C_max := by
  unfold shiftedEven0 evenReflect0
  split_ifs <;> exact hbnd _

lemma shiftedEven0_pos {L : ℝ} {γ : R3 → ℝ} (hpos : ∀ x, 0 < γ x) (y : R3) :
    0 < shiftedEven0 L γ y := by
  unfold shiftedEven0 evenReflect0
  split_ifs <;> exact hpos _

/-- **Accessible-5-Face Collar Condition (ZERO Collar on the Inaccessible Face `Γ₀`!):**
On the half-space `{x 0 ≤ L/2}`, `γ` equals `1` within distance `δ` of the 5 accessible faces
(`x 0 = -L/2`, `x 1 = ±L/2`, `x 2 = ±L/2`) and outside `Q_L`, while remaining completely
unconstrained near and ON the inaccessible face `Γ₀ = {x 0 = L/2}`! -/
def HasAccessibleFacesCollar (L δ : ℝ) (γ : R3 → ℝ) : Prop :=
  ∀ x : R3, x 0 ≤ L / 2 →
    (x 0 ≤ -L / 2 + δ ∨ L / 2 - δ ≤ |x 1| ∨ L / 2 - δ ≤ |x 2|) → γ x = 1

lemma tsupport_shiftedEven0_subset {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {γ : R3 → ℝ} (hcol : HasAccessibleFacesCollar L δ γ) :
    tsupport (fun y : R3 => shiftedEven0 L γ y - 1) ⊆ Metric.closedBall (0 : R3) (5 * L / 4) := by
  let K : Set R3 := {y : R3 | |y 0| ≤ L ∧ |y 1| ≤ L / 2 ∧ |y 2| ≤ L / 2}
  have hK_closed : IsClosed K := by
    have h0 : Continuous (fun y : R3 => |y 0|) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs
    have h1 : Continuous (fun y : R3 => |y 1|) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
    have h2 : Continuous (fun y : R3 => |y 2|) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs
    exact (isClosed_le h0 continuous_const).inter
      ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const))
  have hK_ball : K ⊆ Metric.closedBall (0 : R3) (5 * L / 4) := by
    intro y ⟨hy0, hy1, hy2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖y‖ ^ 2 ≤ (5 * L / 4) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs]
      have h0 : |y 0| ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy0 2
      have h1 : |y 1| ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy1 2
      have h2 : |y 2| ^ 2 ≤ (L / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy2 2
      nlinarith
    nlinarith [norm_nonneg y]
  refine (closure_minimal ?_ hK_closed).trans hK_ball
  intro y hy
  by_contra hnotK
  apply hy
  have hsh_eq1 : shiftedEven0 L γ y = 1 := by
    have hcase : ∀ z : R3, z 0 ≤ 0 → (z 0 ≤ -L + δ ∨ L / 2 - δ ≤ |z 1| ∨ L / 2 - δ ≤ |z 2|) →
        shiftedEven0 L γ z = 1 := fun z hz0 hcond => by
      unfold shiftedEven0
      have hxz0 : ((L / 2) • b3 0 + z) 0 = L / 2 + z 0 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
      have hxz1 : ((L / 2) • b3 0 + z) 1 = z 1 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
      have hxz2 : ((L / 2) • b3 0 + z) 2 = z 2 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
      rw [evenReflect0_of_le (by rw [hxz0]; linarith)]
      refine hcol _ (by rw [hxz0]; linarith) ?_
      rcases hcond with h | h | h
      · left; rw [hxz0]; linarith
      · right; left; rwa [hxz1]
      · right; right; rwa [hxz2]
    have hor : L < |y 0| ∨ L / 2 < |y 1| ∨ L / 2 < |y 2| := by
      simp only [K, Set.mem_ofPred_eq, not_and_or, not_le] at hnotK
      exact hnotK
    by_cases hy0 : y 0 ≤ 0
    · refine hcase y hy0 ?_
      rcases hor with h | h | h
      · left; rw [abs_of_nonpos hy0] at h; linarith
      · right; left; linarith
      · right; right; linarith
    · push Not at hy0
      rw [← shiftedEven0_even L γ y]
      refine hcase (reflect0Lin y) (by rw [reflect0Lin_apply_0]; linarith) ?_
      rcases hor with h | h | h
      · left; rw [reflect0Lin_apply_0]; rw [abs_of_pos hy0] at h; linarith
      · right; left; rw [reflect0Lin_apply_1]; linarith
      · right; right; rw [reflect0Lin_apply_2]; linarith
  simp [hsh_eq1]

lemma liouvillePotentialReal_shiftedEven0_eq {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hpos : ∀ x, 0 < γ x)
    (hnd : ∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    {x : R3} (hx : x 0 ≤ L / 2) :
    liouvillePotentialReal (shiftedEven0 L γ) (x - (L / 2) • b3 0) =
      liouvillePotentialReal γ x := by
  have hsh_cd := contDiff_shiftedEven0 hγ hnd
  have hsh_pos := shiftedEven0_pos (L := L) hpos
  have hopen : ∀ z : R3, z 0 < L / 2 →
      liouvillePotentialReal (shiftedEven0 L γ) (z - (L / 2) • b3 0) =
        liouvillePotentialReal γ z := by
    intro z hz
    have hc0 : Continuous (fun w : R3 => w 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hev_γ : (fun w : R3 => shiftedEven0 L γ (w - (L / 2) • b3 0)) =ᶠ[𝓝 z] γ := by
      refine Filter.eventually_of_mem ((isOpen_lt hc0 continuous_const).mem_nhds hz) fun w hw => ?_
      change evenReflect0 L γ ((L / 2) • b3 0 + (w - (L / 2) • b3 0)) = γ w
      rw [add_sub_cancel, evenReflect0_of_le hw.le]
    have hev_sq : (fun w : R3 => realCondSqrt (shiftedEven0 L γ) (w - (L / 2) • b3 0)) =ᶠ[𝓝 z]
        realCondSqrt γ := hev_γ.mono fun w hw => by
          dsimp only at hw ⊢; unfold realCondSqrt; rw [hw]
    have hcd_s := contDiff_realCondSqrt hsh_cd hsh_pos
    have hshift_s : ContDiff ℝ 2 (fun w => realCondSqrt (shiftedEven0 L γ) (w - (L / 2) • b3 0)) :=
      hcd_s.comp (contDiff_id.sub contDiff_const)
    have htrans_lap : laplacian (realCondSqrt (shiftedEven0 L γ)) (z - (L / 2) • b3 0) =
        laplacian (fun w => realCondSqrt (shiftedEven0 L γ) (w - (L / 2) • b3 0)) z := by
      rw [laplacian_eq_sum_dirDeriv2 b3, laplacian_eq_sum_dirDeriv2 b3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← dirDeriv_dirDeriv b3 j hcd_s, ← dirDeriv_dirDeriv b3 j hshift_s]
      have hfd1 : ∀ w : R3, dirDeriv b3 j (fun u => realCondSqrt (shiftedEven0 L γ)
            (u - (L / 2) • b3 0)) w =
          dirDeriv b3 j (realCondSqrt (shiftedEven0 L γ)) (w - (L / 2) • b3 0) := fun w => by
        unfold dirDeriv
        have hd := ((hcd_s.differentiable (by norm_num) (w - (L / 2) • b3 0)).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const ((L / 2) • b3 0)))
        change fderiv ℝ ((realCondSqrt (shiftedEven0 L γ)) ∘ fun u => id u - (L / 2) • b3 0) w
          (b3 j) = _
        rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      rw [funext hfd1]
      unfold dirDeriv
      have hds := contDiff_dirDeriv b3 j hcd_s
      have hd2 := ((hds.differentiable one_ne_zero (z - (L / 2) • b3 0)).hasFDerivAt.comp z
        ((hasFDerivAt_id z).sub_const ((L / 2) • b3 0)))
      change _ = fderiv ℝ ((dirDeriv b3 j (realCondSqrt (shiftedEven0 L γ))) ∘
        fun u => id u - (L / 2) • b3 0) z (b3 j)
      rw [hd2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]; rfl
    have hlap_eq : laplacian (fun w => realCondSqrt (shiftedEven0 L γ) (w - (L / 2) • b3 0)) z =
        laplacian (realCondSqrt γ) z := by
      have hfd_ev : fderiv ℝ (fun w => realCondSqrt (shiftedEven0 L γ) (w - (L / 2) • b3 0)) =ᶠ[𝓝 z]
          fderiv ℝ (realCondSqrt γ) :=
        hev_sq.eventuallyEq_nhds.mono fun w hw => hw.fderiv_eq
      rw [laplacian_eq_sum_dirDeriv2 b3, laplacian_eq_sum_dirDeriv2 b3]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← dirDeriv_dirDeriv b3 j hshift_s,
        ← dirDeriv_dirDeriv b3 j (contDiff_realCondSqrt hγ hpos)]
      have hdir_ev : dirDeriv b3 j (fun w => realCondSqrt (shiftedEven0 L γ) (w - (L / 2) • b3 0))
          =ᶠ[𝓝 z] dirDeriv b3 j (realCondSqrt γ) :=
        hfd_ev.mono fun w hw => by unfold dirDeriv; rw [hw]
      exact congrArg (fun T : R3 →L[ℝ] ℂ => T (b3 j)) hdir_ev.fderiv_eq
    unfold liouvillePotentialReal liouvillePotential
    rw [htrans_lap, hlap_eq, hev_sq.eq_of_nhds]
  have hc1 : Continuous (fun z : R3 =>
      liouvillePotentialReal (shiftedEven0 L γ) (z - (L / 2) • b3 0)) :=
    (continuous_liouvillePotentialReal hsh_cd hsh_pos).comp (continuous_id.sub continuous_const)
  have hc2 : Continuous (liouvillePotentialReal γ) := continuous_liouvillePotentialReal hγ hpos
  let seq : ℕ → R3 := fun n => x - (((n : ℝ) + 1)⁻¹) • b3 0
  have hseq : Tendsto seq atTop (𝓝 x) := by
    have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [seq] using tendsto_const_nhds.sub (h0.smul_const (b3 0))
  have h1 := (hc1.tendsto x).comp hseq
  have h2 := (hc2.tendsto x).comp hseq
  have hseq_eq : ∀ n : ℕ,
      liouvillePotentialReal (shiftedEven0 L γ) (seq n - (L / 2) • b3 0) =
        liouvillePotentialReal γ (seq n) := fun n => by
    refine hopen (seq n) ?_
    dsimp only [seq]
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]
    simp only [↓reduceIte, mul_one]
    have hpos_n : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    linarith
  exact tendsto_nhds_unique h1 (h2.congr fun n => (hseq_eq n).symm)

lemma liouvillePotentialReal_shiftedEven0_even {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hpos : ∀ x, 0 < γ x)
    (hnd : ∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0) (y : R3) :
    liouvillePotentialReal (shiftedEven0 L γ) (reflect0Lin y) =
      liouvillePotentialReal (shiftedEven0 L γ) y := by
  have h := liouvillePotentialReal_comp_iso reflect0Lin (contDiff_shiftedEven0 hγ hnd)
    (shiftedEven0_pos hpos) y
  have hfun : (fun z => shiftedEven0 L γ (reflect0Lin z)) = shiftedEven0 L γ :=
    funext (shiftedEven0_even L γ)
  rw [hfun] at h
  exact h.symm

end IsakovFaceDtNAndEvenReflection

/-! ## Section 2: Reflection-Invariant Rotated CGO Quasimodes & Exact 4-Term Cancellation -/

section ReflectionInvariantCGO

/-- **Signed Rotated Smooth CGO Quasimode (`σ ∈ {-1, 1}`) with `ε`-Independent `H¹` Remainder
Bound:** lifts `cgo_dual_quasimode_H1_rem_3D` (`AH57`) through `cgoRotIso hζ hω horth` for BOTH
signs `σ = +1` and `σ = -1`. -/
theorem rotated_cgo_H1_signed_exists_3D {X : Set R3} (hX : MeasurableSet X)
    {R L M : ℝ} (hR : 0 < R) (_hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (hRL : 2 * R < L) (hM : 0 ≤ M)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hsupp : tsupport (fun x => γ x - 1) ⊆ X)
    (hq_le : ∀ x, ‖liouvillePotentialReal γ x‖ ≤ M)
    {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    {s : ℝ} (hs : 0 < s) (hs_big : 2 * L * M / Real.pi < s)
    (σ : ℝ) (hσ : σ ^ 2 = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (v ψ : R3 → ℂ),
      ContDiff ℝ 2 v ∧ ContDiff ℝ 2 ψ ∧
      (∀ x, v x = rotPlaneWave3D hζ hω horth s σ x * (1 + ψ x)) ∧
      (∫ x in boxSetND b3 L, ‖-laplacian v x + liouvillePotentialReal γ x * v x‖ ^ 2 ≤ ε) ∧
      (∫ x in boxSetND b3 L, ‖ψ x‖ ^ 2 ≤
        (4 * L) ^ 3 * (2 * L * M / (Real.pi * s - 2 * L * M)) ^ 2) ∧
      (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2 ≤
        (4 * L) ^ 3 * (max (6 * L / Real.pi) (1 / cgoBetaND (‖ζ‖ • b3 0) s)) ^ 2 *
          (M * (1 + 2 * L * M / (Real.pi * s - 2 * L * M))) ^ 2) := by
  have hL : 0 < L := by linarith
  let T := cgoRotIso hζ hω horth
  let X_r : Set R3 := T.symm '' X
  have hX_r : MeasurableSet X_r :=
    T.symm.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hX
  let γ_r : R3 → ℝ := fun y => γ (T y)
  have hγ_r : ContDiff ℝ 2 γ_r := hγ.comp T.toContinuousLinearMap.contDiff
  have hγ_r_pos : ∀ y, 0 < γ_r y := fun y => hγpos (T y)
  have hsupp_r : tsupport (fun y => γ_r y - 1) ⊆ X_r := by
    intro y hy
    have hTy : T y ∈ tsupport (fun x => γ x - 1) :=
      T.toHomeomorph.continuous.closure_preimage_subset (Function.support (fun x => γ x - 1)) hy
    exact ⟨T y, hsupp hTy, T.symm_apply_apply y⟩
  have hq_r_le : ∀ y, ‖liouvillePotentialReal γ_r y‖ ≤ M := fun y => by
    rw [liouvillePotentialReal_comp_iso T hγ hγpos y]; exact hq_le (T y)
  obtain ⟨F, c, hres, hrem, hgrad⟩ := cgo_dual_quasimode_H1_rem_3D hX_r hR
    (by linarith : 2 * R < 2 * L) hM hγ_r hγ_r_pos hsupp_r hq_r_le (‖ζ‖ • b3 0) hs hs_big σ hσ hε
  let v_r := cgoFinWave3D (‖ζ‖ • b3 0) s (2 * (2 * L)) σ F c
  let ψ_r := cgoFinRem3D (‖ζ‖ • b3 0) (2 * (2 * L)) F c
  let v : R3 → ℂ := fun x => v_r (T.symm x)
  let ψ : R3 → ℂ := fun x => ψ_r (T.symm x)
  have hv_r : ContDiff ℝ 2 v_r := (contDiff_cgoFinWave3D _ _ _ _ _ _).of_le (by simp)
  have hψ_r : ContDiff ℝ 2 ψ_r := (contDiff_cgoFinRem3D _ _ _ _).of_le (by simp)
  have hv : ContDiff ℝ 2 v := hv_r.comp T.symm.toContinuousLinearMap.contDiff
  have hψ : ContDiff ℝ 2 ψ := hψ_r.comp T.symm.toContinuousLinearMap.contDiff
  refine ⟨v, ψ, hv, hψ, fun _ => rfl, ?_, ?_, ?_⟩
  · have hpt : ∀ x : R3,
        -laplacian v x + liouvillePotentialReal γ x * v x =
          -laplacian v_r (T.symm x) + liouvillePotentialReal γ_r (T.symm x) * v_r (T.symm x) := by
      intro x
      rw [laplacian_comp_iso T.symm hv_r x,
        liouvillePotentialReal_comp_iso T hγ hγpos (T.symm x),
        LinearIsometryEquiv.apply_symm_apply]
    simp_rw [hpt]
    have hcont : Continuous (fun y =>
        ‖-laplacian v_r y + liouvillePotentialReal γ_r y * v_r y‖ ^ 2) := by
      have hl : Continuous (laplacian v_r) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 b3 v_r)]
        exact continuous_finsetSum_isakov _ fun j _ => continuous_dirDeriv2 b3 j hv_r
      exact (hl.neg.add ((continuous_liouvillePotentialReal hγ_r hγ_r_pos).mul
        hv_r.continuous)).norm.pow 2
    exact (setIntegral_boxSetND_comp_iso_le hL T.symm hcont (fun _ => sq_nonneg _)).trans hres
  · exact (setIntegral_boxSetND_comp_iso_le hL T.symm (hψ_r.continuous.norm.pow 2)
      (fun _ => sq_nonneg _)).trans (hrem.trans_eq (by ring))
  · have hgr_eq : ∀ x : R3,
        ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2 = ∑ j : Fin 3, ‖dirDeriv b3 j ψ_r (T.symm x)‖ ^ 2 :=
      fun x => sum_sq_dirDeriv_comp_iso T.symm (hψ_r.of_le (by norm_num)) x
    simp_rw [hgr_eq]
    have hcont_g : Continuous (fun y => ∑ j : Fin 3, ‖dirDeriv b3 j ψ_r y‖ ^ 2) :=
      continuous_finsetSum_isakov _ fun j _ => (continuous_dirDeriv b3 j hψ_r).norm.pow 2
    have hle := (setIntegral_boxSetND_comp_iso_le hL T.symm hcont_g
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hgrad
    refine hle.trans_eq ?_
    have h6 : 3 * (2 * L) / Real.pi = 6 * L / Real.pi := by ring
    rw [h6]; ring

/-- Reflection-invariant unit vector `ω(ζ) = (0, -ζ₂ / r_⊥, ζ₁ / r_⊥)` orthogonal to both `ζ`
and the reflection normal `e₀ = (1, 0, 0)`, where `r_⊥ = √(ζ₁² + ζ₂²)`. -/
def isakovOmega (ζ : R3) : R3 :=
  let r := Real.sqrt (ζ 1 ^ 2 + ζ 2 ^ 2)
  mk3 0 (-(ζ 2) / r) (ζ 1 / r)

lemma isakovOmega_apply_0 (ζ : R3) : isakovOmega ζ 0 = 0 := rfl

lemma norm_isakovOmega {ζ : R3} (hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0) :
    ‖isakovOmega ζ‖ = 1 := by
  have hr_pos : 0 < ζ 1 ^ 2 + ζ 2 ^ 2 := lt_of_le_of_ne (by positivity) hperp.symm
  have hsq : ‖isakovOmega ζ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [isakovOmega, mk3_0, mk3_1, mk3_2, Real.norm_eq_abs, sq_abs]
    have hrt : Real.sqrt (ζ 1 ^ 2 + ζ 2 ^ 2) ^ 2 = ζ 1 ^ 2 + ζ 2 ^ 2 := Real.sq_sqrt hr_pos.le
    have hrt_ne : Real.sqrt (ζ 1 ^ 2 + ζ 2 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
    field_simp [hrt_ne]
    linarith
  nlinarith [norm_nonneg (isakovOmega ζ)]

lemma inner_isakovOmega_zeta (ζ : R3) : ⟪isakovOmega ζ, ζ⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, isakovOmega, mk3_0, mk3_1, mk3_2]
  ring

lemma inner_isakovOmega_reflect0Lin (ζ y : R3) :
    ⟪isakovOmega ζ, reflect0Lin y⟫ = ⟪isakovOmega ζ, y⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, reflect0Lin_apply_0,
    reflect0Lin_apply_1, reflect0Lin_apply_2, isakovOmega_apply_0, mul_zero]

lemma zeta_ne_zero_of_perp {ζ : R3} (hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0) : ζ ≠ 0 := by
  intro h0; subst h0; simp at hperp

lemma rotBasis3D_apply_1 {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    rotBasis3D hζ hω horth 1 = NonVacuousPartialDataCalderon3D.cross3 ω (-(‖ζ‖⁻¹ • ζ)) := by
  unfold rotBasis3D; simp

lemma cgoRotIso_apply_idx1 {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0) :
    cgoRotIso hζ hω horth (cgoFrameND hd3 (‖ζ‖ • b3 0) (idx1 hd3)) = rotBasis3D hζ hω horth 1 := by
  unfold cgoRotIso; simp [idx1]

/-- Exact `0`-th coordinate of the oscillatory CGO basis vector `e₁ = ω × (-ζ/‖ζ‖)`:
`e₁ 0 = √(ζ₁² + ζ₂²) / ‖ζ‖ > 0`! -/
theorem rotBasis3D_isakov_e1_zero {ζ : R3} (hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0) :
    (rotBasis3D (zeta_ne_zero_of_perp hperp) (norm_isakovOmega hperp)
      (inner_isakovOmega_zeta ζ) 1) 0 =
      Real.sqrt (ζ 1 ^ 2 + ζ 2 ^ 2) / ‖ζ‖ := by
  have hr_pos : 0 < ζ 1 ^ 2 + ζ 2 ^ 2 := lt_of_le_of_ne (by positivity) hperp.symm
  have hrt_pos : 0 < Real.sqrt (ζ 1 ^ 2 + ζ 2 ^ 2) := Real.sqrt_pos.mpr hr_pos
  have hζn_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr (zeta_ne_zero_of_perp hperp)
  rw [rotBasis3D_apply_1]
  have hc0 : (NonVacuousPartialDataCalderon3D.cross3 (isakovOmega ζ) (-(‖ζ‖⁻¹ • ζ))) 0 =
      isakovOmega ζ 1 * (-(‖ζ‖⁻¹ • ζ)) 2 - isakovOmega ζ 2 * (-(‖ζ‖⁻¹ • ζ)) 1 := rfl
  rw [hc0]
  simp only [isakovOmega, mk3_1, mk3_2, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
  have hrt2 : Real.sqrt (ζ 1 ^ 2 + ζ 2 ^ 2) ^ 2 = ζ 1 ^ 2 + ζ 2 ^ 2 := Real.sq_sqrt hr_pos.le
  field_simp [hrt_pos.ne', hζn_pos.ne']
  nlinarith

/-- Explicit formula for `rotPlaneWave3D` in spatial coordinates `y : R3`:
`rotPlaneWave3D s σ y = exp(i * (⟪(1/2) ζ + (σ s) e₁, y⟫ + i (σ β) ⟪ω, y⟫))`. -/
lemma rotPlaneWave3D_explicit {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    (s σ : ℝ) (y : R3) :
    rotPlaneWave3D hζ hω horth s σ y =
      Complex.exp (Complex.I *
        ((1 / 2 : ℝ) * ⟪ζ, y⟫ + (σ * s) * ⟪rotBasis3D hζ hω horth 1, y⟫ : ℝ) -
        ((σ * cgoBetaND (‖ζ‖ • b3 0) s) * ⟪ω, y⟫ : ℝ)) := by
  set T := cgoRotIso hζ hω horth
  unfold rotPlaneWave3D cgoPlaneWaveND evalRND cgoSignedVec3D
  congr 1
  have hre : ⟪(-(1 / 2 : ℝ)) • (‖ζ‖ • b3 0) +
        (σ * s) • cgoFrameND hd3 (‖ζ‖ • b3 0) (idx1 hd3), T.symm y⟫ =
      (1 / 2 : ℝ) * ⟪ζ, y⟫ + (σ * s) * ⟪rotBasis3D hζ hω horth 1, y⟫ := by
    have h1 : ⟪‖ζ‖ • b3 0, T.symm y⟫ = -⟪ζ, y⟫ := by
      rw [← T.inner_map_map, cgoRotIso_apply_xi0, LinearIsometryEquiv.apply_symm_apply,
        inner_neg_left]
    have h2 : ⟪cgoFrameND hd3 (‖ζ‖ • b3 0) (idx1 hd3), T.symm y⟫ =
        ⟪rotBasis3D hζ hω horth 1, y⟫ := by
      rw [← T.inner_map_map, cgoRotIso_apply_idx1, LinearIsometryEquiv.apply_symm_apply]
    rw [inner_add_left, real_inner_smul_left, h1, real_inner_smul_left, h2]
    ring
  have him : ⟪(σ * cgoBetaND (‖ζ‖ • b3 0) s) • cgoFrameND hd3 (‖ζ‖ • b3 0) (idx2 hd3),
        T.symm y⟫ =
      (σ * cgoBetaND (‖ζ‖ • b3 0) s) * ⟪ω, y⟫ := by
    rw [real_inner_smul_left, ← T.inner_map_map, cgoRotIso_apply_idx2,
      LinearIsometryEquiv.apply_symm_apply]
  change Complex.I * ((⟪(-(1 / 2 : ℝ)) • (‖ζ‖ • b3 0) +
      (σ * s) • cgoFrameND hd3 (‖ζ‖ • b3 0) (idx1 hd3), T.symm y⟫ : ℂ) +
    Complex.I * (⟪(σ * cgoBetaND (‖ζ‖ • b3 0) s) • cgoFrameND hd3 (‖ζ‖ • b3 0) (idx2 hd3),
      T.symm y⟫ : ℂ)) = _
  rw [hre, him]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **Exact Cross-Term Exponential Cancellation (`+` branch):**
Because `ω 0 = 0`, `⟪ω, reflect0Lin y⟫ = ⟪ω, y⟫`, so the growing and decaying real exponentials
cancel **IDENTICALLY** in `W(+1, y) * W(-1, R y)`, leaving a pure norm-1 oscillation at frequency
`+2 s e₁₀` along `y 0`! -/
theorem rotPlaneWave3D_cross_pos {ζ : R3} (hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0) (s : ℝ) (y : R3) :
    let hζ := zeta_ne_zero_of_perp hperp
    let hω := norm_isakovOmega hperp
    let horth := inner_isakovOmega_zeta ζ
    let e10 := (rotBasis3D hζ hω horth 1) 0
    rotPlaneWave3D hζ hω horth s 1 y * rotPlaneWave3D hζ hω horth s (-1) (reflect0Lin y) =
      Complex.exp (Complex.I *
        ((ζ 1 * y 1 + ζ 2 * y 2 + 2 * s * e10 * y 0 : ℝ) : ℂ)) := by
  intro hζ hω horth e10
  rw [rotPlaneWave3D_explicit hζ hω horth s 1 y,
    rotPlaneWave3D_explicit hζ hω horth s (-1) (reflect0Lin y), ← Complex.exp_add]
  congr 1
  rw [inner_isakovOmega_reflect0Lin]
  have hin_z1 : ⟪ζ, y⟫ = ζ 0 * y 0 + ζ 1 * y 1 + ζ 2 * y 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three]; ring
  have hin_z2 : ⟪ζ, reflect0Lin y⟫ = -(ζ 0 * y 0) + ζ 1 * y 1 + ζ 2 * y 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, reflect0Lin_apply_0,
      reflect0Lin_apply_1, reflect0Lin_apply_2]; ring
  set e1 := rotBasis3D hζ hω horth 1
  have hin_e1 : ⟪e1, y⟫ = e1 0 * y 0 + e1 1 * y 1 + e1 2 * y 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three]; ring
  have hin_e2 : ⟪e1, reflect0Lin y⟫ = -(e1 0 * y 0) + e1 1 * y 1 + e1 2 * y 2 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_three, reflect0Lin_apply_0,
      reflect0Lin_apply_1, reflect0Lin_apply_2]; ring
  rw [hin_z1, hin_z2, hin_e1, hin_e2]
  dsimp only [e10, e1]
  push_cast; ring

/-- **Exact Cross-Term Exponential Cancellation (`-` branch):**
`W(+1, R y) * W(-1, y)` has identically cancelling real exponentials and reduces to a pure
norm-1 oscillation at frequency `-2 s e₁₀` along `y 0`! -/
theorem rotPlaneWave3D_cross_neg {ζ : R3} (hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0) (s : ℝ) (y : R3) :
    let hζ := zeta_ne_zero_of_perp hperp
    let hω := norm_isakovOmega hperp
    let horth := inner_isakovOmega_zeta ζ
    let e10 := (rotBasis3D hζ hω horth 1) 0
    rotPlaneWave3D hζ hω horth s 1 (reflect0Lin y) * rotPlaneWave3D hζ hω horth s (-1) y =
      Complex.exp (Complex.I *
        ((ζ 1 * y 1 + ζ 2 * y 2 - 2 * s * e10 * y 0 : ℝ) : ℂ)) := by
  intro hζ hω horth e10
  have h := rotPlaneWave3D_cross_pos hperp s (reflect0Lin y)
  dsimp only at h
  rw [reflect0Lin_involutive, reflect0Lin_apply_0, reflect0Lin_apply_1, reflect0Lin_apply_2] at h
  rw [h]
  congr 2; push_cast; ring

end ReflectionInvariantCGO

/-! ## Section 3: Odd-Reflected Alessandrini Bridge, Riemann–Lebesgue & Isakov Uniqueness -/

section IsakovPartialDataUniqueness3D

private lemma volume_hyperplane_zero : volume {y : R3 | y 0 = 0} = 0 := by
  let S : Submodule ℝ R3 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : b3 0 ∈ S := by rw [htop]; trivial
    change (b3 0) 0 = 0 at hmem
    rw [b3_0_apply] at hmem
    norm_num at hmem
  have hset : ({y : R3 | y 0 = 0} : Set R3) = (S : Set R3) := rfl
  rw [hset]
  exact Measure.addHaar_submodule volume S hS_ne

private lemma shift_boxSetND_subset_3L {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ boxSetND b3 L) :
    x - (L / 2) • b3 0 ∈ boxSetND b3 (3 * L) := by
  intro j
  have hj := hx j
  have h0 : ⟪b3 j, x - (L / 2) • b3 0⟫ = ⟪b3 j, x⟫ - (L / 2) * ⟪b3 j, b3 0⟫ := by
    rw [inner_sub_right, real_inner_smul_right]
  rw [h0]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [real_inner_self_eq_norm_sq, b3.orthonormal.1 0, one_pow, mul_one]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  · rw [b3.orthonormal.2 (by decide : (1 : Fin 3) ≠ 0), mul_zero, sub_zero]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  · rw [b3.orthonormal.2 (by decide : (2 : Fin 3) ≠ 0), mul_zero, sub_zero]
    exact ⟨by linarith [hj.1], by linarith [hj.2]⟩

private lemma reflect_shift_boxSetND_subset_3L {L : ℝ} (hL : 0 < L) {x : R3}
    (hx : x ∈ boxSetND b3 L) :
    reflect0Lin (x - (L / 2) • b3 0) ∈ boxSetND b3 (3 * L) := by
  have hs := shift_boxSetND_subset_3L hL hx
  intro j
  have hj := hs j
  have hinner : ∀ (k : Fin 3) (z : R3), ⟪b3 k, z⟫ = z k := fun k z => by
    simp [b3, EuclideanSpace.inner_single_left]
  rw [hinner] at hj ⊢
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · rw [reflect0Lin_apply_0]
    have h0 := hx 0
    rw [hinner] at h0
    have hsh0 : (x - (L / 2) • b3 0) 0 = x 0 - L / 2 := by
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
    rw [hsh0]
    exact ⟨by linarith [h0.2], by linarith [h0.1]⟩
  · rw [reflect0Lin_apply_1]; exact hj
  · rw [reflect0Lin_apply_2]; exact hj

private lemma setIntegral_shift_le_3L {L : ℝ} (hL : 0 < L) {f : R3 → ℝ} (hf : Continuous f)
    (hnn : ∀ y, 0 ≤ f y) :
    ∫ x in boxSetND b3 L, f (x - (L / 2) • b3 0) ≤ ∫ y in boxSetND b3 (3 * L), f y := by
  let g : R3 → R3 := fun x => x - (L / 2) • b3 0
  have hmp : MeasurePreserving g volume volume := measurePreserving_sub_right volume _
  have hemb : MeasurableEmbedding g := measurableEmbedding_subRight _
  rw [← hmp.setIntegral_image_emb hemb f (boxSetND b3 L)]
  refine setIntegral_mono_set (integrableOn_box3_R hf)
    (Eventually.of_forall hnn) (Eventually.of_forall ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact shift_boxSetND_subset_3L hL hx

private lemma setIntegral_reflect_shift_le_3L {L : ℝ} (hL : 0 < L) {f : R3 → ℝ}
    (hf : Continuous f) (hnn : ∀ y, 0 ≤ f y) :
    ∫ x in boxSetND b3 L, f (reflect0Lin (x - (L / 2) • b3 0)) ≤
      ∫ y in boxSetND b3 (3 * L), f y := by
  let g : R3 → R3 := fun x => reflect0Lin (x - (L / 2) • b3 0)
  have hmp : MeasurePreserving g volume volume :=
    (measurePreserving_iso3D reflect0Lin).comp (measurePreserving_sub_right volume _)
  have hemb : MeasurableEmbedding g :=
    reflect0Lin.toHomeomorph.measurableEmbedding.comp (measurableEmbedding_subRight _)
  rw [← hmp.setIntegral_image_emb hemb f (boxSetND b3 L)]
  refine setIntegral_mono_set (integrableOn_box3_R hf)
    (Eventually.of_forall hnn) (Eventually.of_forall ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact reflect_shift_boxSetND_subset_3L hL hx

/-- **Riemann–Lebesgue Cross-Term Killing Lemma:**
For any continuous function `F : R3 → ℂ` and any nonzero speed `a ≠ 0`,
`∫_{Q_L - c} F(y) e^{i (ζ₁ y₁ + ζ₂ y₂ + a s y₀)} dy → 0` as `s → +∞`. -/
private lemma tendsto_cross_integral_zero {L a : ℝ} (_hL : 0 < L) (ha : a ≠ 0) (ζ : R3)
    {F : R3 → ℂ} :
    Tendsto (fun s : ℝ =>
      ∫ y in (fun x : R3 => x - (L / 2) • b3 0) '' boxSetND b3 L,
        F y * Complex.exp (Complex.I * ((ζ 1 * y 1 + ζ 2 * y 2 + a * s * y 0 : ℝ) : ℂ)))
      atTop (𝓝 0) := by
  let S : Set R3 := (fun x : R3 => x - (L / 2) • b3 0) '' boxSetND b3 L
  have hS_meas : MeasurableSet S :=
    (measurableEmbedding_subRight _).measurableSet_image.mpr (measurableSet_boxSetND b3 L)
  let G : R3 → ℂ := S.indicator fun y =>
    F y * Complex.exp (Complex.I * ((ζ 1 * y 1 + ζ 2 * y 2 : ℝ) : ℂ))
  have hRL := tendsto_integral_exp_inner_smul_cocompact G
  let w : ℝ → R3 := fun s => (-(a * s) / (2 * Real.pi)) • b3 0
  have hw_coc : Tendsto w atTop (cocompact R3) := by
    rw [(Filter.hasBasis_cocompact (X := R3)).tendsto_right_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : R3)
    have ha_pos : 0 < |a| := abs_pos.mpr ha
    filter_upwards [eventually_gt_atTop (max 0 (2 * Real.pi * R / |a|))] with s hs hmem
    have hnorm_le : ‖w s‖ ≤ R := by
      have hb := hR hmem
      rwa [Metric.mem_closedBall, dist_zero_right] at hb
    have hnorm_eq : ‖w s‖ = (|a| * s) / (2 * Real.pi) := by
      have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
      dsimp only [w]
      rw [norm_smul, b3.orthonormal.1 0, mul_one, Real.norm_eq_abs, abs_div, abs_neg, abs_mul,
        abs_of_pos hs0, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hgt : 2 * Real.pi * R / |a| < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hmul : 2 * Real.pi * R < |a| * s := by
      have := (div_lt_iff₀ ha_pos).mp hgt; linarith
    have hgtR : R < (|a| * s) / (2 * Real.pi) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)]; linarith
    linarith
  have hcomp := hRL.comp hw_coc
  refine hcomp.congr fun s => ?_
  dsimp only [Function.comp_apply]
  rw [← integral_indicator hS_meas]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ S
  · simp only [G, Set.indicator_of_mem hy]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm (Complex.exp _), mul_assoc,
      ← Complex.exp_add]
    congr 2
    have hin : ⟪y, w s⟫ = (-(a * s) / (2 * Real.pi)) * y 0 := by
      dsimp only [w]; rw [real_inner_smul_right, inner_b3_zero]
    rw [hin]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    push_cast
    field_simp [hpi]
  · simp [G, hy]

/-- Private Helper 1: Normal derivative of `√γ` vanishes on all 6 faces of `∂Q_L` under
`HasAccessibleFacesCollar L δ γ` and `∂₀ γ = 0` on `Γ₀`. -/
private lemma isakov_sqrt_bdry_dirDeriv_zero {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hp : ∀ x, 0 < γ x)
    (hcol : HasAccessibleFacesCollar L δ γ)
    (hnd : ∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0) :
    ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      dirDeriv b3 j (realCondSqrt γ) (boxPoint b3 j (L / 2) y) = 0 ∧
      dirDeriv b3 j (realCondSqrt γ) (boxPoint b3 j (-L / 2) y) = 0 := by
  intro j y hy
  have hdir_sqrt : ∀ (k : Fin 3) (x : R3),
      dirDeriv b3 k (realCondSqrt γ) x =
        (((1 / (2 * Real.sqrt (γ x))) * fderiv ℝ γ x (b3 k) : ℝ) : ℂ) := fun k x => by
    have hfd_r : HasFDerivAt (fun z => Real.sqrt (γ z))
        ((1 / (2 * Real.sqrt (γ x)) : ℝ) • fderiv ℝ γ x) x :=
      (Real.hasDerivAt_sqrt (hp x).ne').comp_hasFDerivAt x
        (hγ.differentiable (by norm_num) x).hasFDerivAt
    have hfd_c : HasFDerivAt (realCondSqrt γ)
        (Complex.ofRealCLM.comp ((1 / (2 * Real.sqrt (γ x)) : ℝ) • fderiv ℝ γ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hfd_r
    unfold dirDeriv
    rw [hfd_c.fderiv]
    simp
  have hconst_face : ∀ (k : Fin 3) (x : R3), x 0 < L / 2 →
      (x 0 < -L / 2 + δ ∨ L / 2 - δ < |x 1| ∨ L / 2 - δ < |x 2|) →
      fderiv ℝ γ x (b3 k) = 0 := fun k x hx0 hcond => by
    have hc0 : Continuous (fun z : R3 => z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
    have hc1 : Continuous (fun z : R3 => |z 1|) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
    have hc2 : Continuous (fun z : R3 => |z 2|) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs
    have hU_open : IsOpen ({z : R3 | z 0 < L / 2} ∩
        ({z : R3 | z 0 < -L / 2 + δ} ∪ {z : R3 | L / 2 - δ < |z 1|} ∪
          {z : R3 | L / 2 - δ < |z 2|})) :=
      (isOpen_lt hc0 continuous_const).inter
        (((isOpen_lt hc0 continuous_const).union (isOpen_lt continuous_const hc1)).union
          (isOpen_lt continuous_const hc2))
    have hxU : x ∈ {z : R3 | z 0 < L / 2} ∩
        ({z : R3 | z 0 < -L / 2 + δ} ∪ {z : R3 | L / 2 - δ < |z 1|} ∪
          {z : R3 | L / 2 - δ < |z 2|}) := by
      refine ⟨hx0, ?_⟩
      rcases hcond with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hev : γ =ᶠ[𝓝 x] Function.const R3 (1 : ℝ) :=
      Filter.eventually_of_mem (hU_open.mem_nhds hxU) fun z ⟨hz0, hzc⟩ => by
        refine hcol z hz0.le ?_
        rcases hzc with (h | h) | h
        · exact Or.inl h.le
        · exact Or.inr (Or.inl h.le)
        · exact Or.inr (Or.inr h.le)
    rw [hev.fderiv_eq, fderiv_const]; simp
  have hhy0 : -L / 2 < y 0 ∧ y 0 ≤ L / 2 := hy 0 (Set.mem_univ _)
  have hcoord_bp : ∀ (k : Fin 3) (t : ℝ), boxPoint b3 k t y k = t := fun k t => by
    have h := boxPoint_inner_same b3 k t y
    rwa [show ⟪b3 k, boxPoint b3 k t y⟫ = boxPoint b3 k t y k by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  have hsucc_bp : ∀ (k : Fin 3) (t : ℝ) (a : Fin 2),
      boxPoint b3 k t y (k.succAbove a) = y a := fun k t a => by
    have h := boxPoint_inner_succAbove b3 k t y a
    rwa [show ⟪b3 (k.succAbove a), boxPoint b3 k t y⟫ = boxPoint b3 k t y (k.succAbove a) by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  have hzero_lim : ∀ (k : Fin 3) (x : R3), x 0 ≤ L / 2 →
      (x 0 < -L / 2 + δ ∨ L / 2 - δ < |x 1| ∨ L / 2 - δ < |x 2|) →
      fderiv ℝ γ x (b3 k) = 0 := fun k x hx0 hcond => by
    by_cases hlt : x 0 < L / 2
    · exact hconst_face k x hlt hcond
    · let seq : ℕ → R3 := fun n => x - (((n : ℝ) + 1)⁻¹) • b3 0
      have hseq : Tendsto seq atTop (𝓝 x) := by
        have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa [seq] using tendsto_const_nhds.sub (h0.smul_const (b3 0))
      have hcont_fd : Continuous (fun z : R3 => fderiv ℝ γ z (b3 k)) :=
        (ContinuousLinearMap.apply ℝ ℝ (b3 k)).continuous.comp
          (hγ.continuous_fderiv (by norm_num))
      have ht1 := (hcont_fd.tendsto x).comp hseq
      have hev_z : ∀ n : ℕ, fderiv ℝ γ (seq n) (b3 k) = 0 := fun n => by
        have hs0 : (seq n) 0 < L / 2 := by
          dsimp only [seq]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]
          simp only [↓reduceIte, mul_one]
          have hp_n : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith
        have hs1 : (seq n) 1 = x 1 := by
          dsimp only [seq]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        have hs2 : (seq n) 2 = x 2 := by
          dsimp only [seq]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        refine hconst_face k (seq n) hs0 ?_
        rcases hcond with h | h | h
        · left
          dsimp only [seq]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]
          simp only [↓reduceIte, mul_one]
          have hp_n : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
          linarith
        · right; left; rwa [hs1]
        · right; right; rwa [hs2]
      exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr fun n => (hev_z n).symm)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨?_, ?_⟩
    · rw [hdir_sqrt 0, hnd y, mul_zero, Complex.ofReal_zero]
    · rw [hdir_sqrt 0, hzero_lim 0 _ (by rw [hcoord_bp]; linarith)
        (Or.inl (by rw [hcoord_bp]; linarith)), mul_zero, Complex.ofReal_zero]
  · have h0_p : boxPoint b3 1 (L / 2) y 0 = y 0 := hsucc_bp 1 (L / 2) 0
    have h0_m : boxPoint b3 1 (-L / 2) y 0 = y 0 := hsucc_bp 1 (-L / 2) 0
    refine ⟨?_, ?_⟩
    · rw [hdir_sqrt 1, hzero_lim 1 _ (by rw [h0_p]; exact hhy0.2)
        (Or.inr (Or.inl (by rw [hcoord_bp, abs_of_pos (by linarith)]; linarith))),
        mul_zero, Complex.ofReal_zero]
    · rw [hdir_sqrt 1, hzero_lim 1 _ (by rw [h0_m]; exact hhy0.2)
        (Or.inr (Or.inl (by rw [hcoord_bp, neg_div, abs_neg, abs_of_pos (by linarith)]; linarith))),
        mul_zero, Complex.ofReal_zero]
  · have h0_p : boxPoint b3 2 (L / 2) y 0 = y 0 := hsucc_bp 2 (L / 2) 0
    have h0_m : boxPoint b3 2 (-L / 2) y 0 = y 0 := hsucc_bp 2 (-L / 2) 0
    refine ⟨?_, ?_⟩
    · rw [hdir_sqrt 2, hzero_lim 2 _ (by rw [h0_p]; exact hhy0.2)
        (Or.inr (Or.inr (by rw [hcoord_bp, abs_of_pos (by linarith)]; linarith))),
        mul_zero, Complex.ofReal_zero]
    · rw [hdir_sqrt 2, hzero_lim 2 _ (by rw [h0_m]; exact hhy0.2)
        (Or.inr (Or.inr (by rw [hcoord_bp, neg_div, abs_neg, abs_of_pos (by linarith)]; linarith))),
        mul_zero, Complex.ofReal_zero]

/-- Private Helper 2: `γ = 1` on all 5 accessible faces of `∂Q_L` under
`HasAccessibleFacesCollar`. -/
private lemma isakov_acc_faces_eq_one {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {γ : R3 → ℝ} (hcol : HasAccessibleFacesCollar L δ γ) :
    ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
      (j ≠ 0 → γ (boxPoint b3 j (L / 2) y) = 1) ∧ γ (boxPoint b3 j (-L / 2) y) = 1 := by
  intro j y hy
  have hhy0 : -L / 2 < y 0 ∧ y 0 ≤ L / 2 := hy 0 (Set.mem_univ _)
  have hcoord_bp : ∀ (k : Fin 3) (t : ℝ), boxPoint b3 k t y k = t := fun k t => by
    have h := boxPoint_inner_same b3 k t y
    rwa [show ⟪b3 k, boxPoint b3 k t y⟫ = boxPoint b3 k t y k by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  have hsucc_bp : ∀ (k : Fin 3) (t : ℝ) (a : Fin 2),
      boxPoint b3 k t y (k.succAbove a) = y a := fun k t a => by
    have h := boxPoint_inner_succAbove b3 k t y a
    rwa [show ⟪b3 (k.succAbove a), boxPoint b3 k t y⟫ = boxPoint b3 k t y (k.succAbove a) by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · refine ⟨fun h => absurd rfl h,
      hcol _ (by rw [hcoord_bp]; linarith) (Or.inl (by rw [hcoord_bp]; linarith))⟩
  · have h0_p : boxPoint b3 1 (L / 2) y 0 = y 0 := hsucc_bp 1 (L / 2) 0
    have h0_m : boxPoint b3 1 (-L / 2) y 0 = y 0 := hsucc_bp 1 (-L / 2) 0
    refine ⟨fun _ => hcol _ (by rw [h0_p]; exact hhy0.2)
        (Or.inr (Or.inl (by rw [hcoord_bp, abs_of_pos (by linarith)]; linarith))),
      hcol _ (by rw [h0_m]; exact hhy0.2)
        (Or.inr (Or.inl (by
          rw [hcoord_bp, neg_div, abs_neg, abs_of_pos (by linarith)]; linarith)))⟩
  · have h0_p : boxPoint b3 2 (L / 2) y 0 = y 0 := hsucc_bp 2 (L / 2) 0
    have h0_m : boxPoint b3 2 (-L / 2) y 0 = y 0 := hsucc_bp 2 (-L / 2) 0
    refine ⟨fun _ => hcol _ (by rw [h0_p]; exact hhy0.2)
        (Or.inr (Or.inr (by rw [hcoord_bp, abs_of_pos (by linarith)]; linarith))),
      hcol _ (by rw [h0_m]; exact hhy0.2)
        (Or.inr (Or.inr (by
          rw [hcoord_bp, neg_div, abs_neg, abs_of_pos (by linarith)]; linarith)))⟩

/-- Private Helper 3: `L²(Q_L)` PDE residual of an odd-reflected quasimode `u^odd`
is `≤ 4 C_max ε`. -/
private lemma isakov_odd_pde_residual_le {L c_min C_max ε : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hgp : ∀ x, 0 < γ x)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hnd : ∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    {v : R3 → ℂ} (hv : ContDiff ℝ 2 v)
    (hres : ∫ y in boxSetND b3 (3 * L),
      ‖-laplacian v y + liouvillePotentialReal (shiftedEven0 L γ) y * v y‖ ^ 2 ≤ ε) :
    ∫ x in boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ))
        (fun z => (realCondSqrt γ z)⁻¹ *
          (v (z - (L / 2) • b3 0) - v (reflect0Lin (z - (L / 2) • b3 0)))) x‖ ^ 2 ≤
      4 * C_max * ε := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd 0).1.trans (hbnd 0).2)
  set c : R3 := (L / 2) • b3 0
  have hsh_cd : ContDiff ℝ 2 (fun x : R3 => x - c) := contDiff_id.sub contDiff_const
  have hrf_cd : ContDiff ℝ 2 (fun x : R3 => reflect0Lin (x - c)) :=
    reflect0Lin.toContinuousLinearMap.contDiff.comp hsh_cd
  have hv1 : ContDiff ℝ 2 (fun z => v (z - c)) := hv.comp hsh_cd
  have hv2 : ContDiff ℝ 2 (fun z => v (reflect0Lin (z - c))) := hv.comp hrf_cd
  let vo : R3 → ℂ := fun z => v (z - c) - v (reflect0Lin (z - c))
  have hvo_cd : ContDiff ℝ 2 vo := hv1.sub hv2
  have hlap_sh : ∀ {f : R3 → ℂ}, ContDiff ℝ 2 f → ∀ x : R3,
      laplacian (fun z => f (z - c)) x = laplacian f (x - c) := fun {f} hf x => by
    have hf_sh : ContDiff ℝ 2 (fun z => f (z - c)) := hf.comp hsh_cd
    rw [laplacian_eq_sum_dirDeriv2 b3, laplacian_eq_sum_dirDeriv2 b3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← dirDeriv_dirDeriv b3 j hf_sh, ← dirDeriv_dirDeriv b3 j hf]
    have hd1 : ∀ w : R3, dirDeriv b3 j (fun z => f (z - c)) w = dirDeriv b3 j f (w - c) :=
      fun w => by
        unfold dirDeriv
        have hfd := (hf.differentiable (by norm_num) (w - c)).hasFDerivAt.comp w
          ((hasFDerivAt_id w).sub_const c)
        change fderiv ℝ (f ∘ fun z => id z - c) w (b3 j) = _
        rw [hfd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    rw [funext hd1]
    unfold dirDeriv
    have hfd2 := ((contDiff_dirDeriv b3 j hf).differentiable one_ne_zero (x - c)).hasFDerivAt.comp
      x ((hasFDerivAt_id x).sub_const c)
    change fderiv ℝ ((dirDeriv b3 j f) ∘ fun z => id z - c) x (b3 j) = _
    rw [hfd2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]; rfl
  have hlap_vo : ∀ x : R3,
      laplacian vo x = laplacian v (x - c) - laplacian v (reflect0Lin (x - c)) := fun x => by
    rw [laplacian_sub_c hv1 hv2 x, hlap_sh hv x]
    have hvR : ContDiff ℝ 2 (fun y => v (reflect0Lin y)) :=
      hv.comp reflect0Lin.toContinuousLinearMap.contDiff
    have hrf : laplacian (fun z => v (reflect0Lin (z - c))) x =
        laplacian (fun y => v (reflect0Lin y)) (x - c) := hlap_sh hvR x
    rw [hrf, laplacian_comp_iso reflect0Lin hv (x - c)]
  let F_res : R3 → ℝ := fun y =>
    ‖-laplacian v y + liouvillePotentialReal (shiftedEven0 L γ) y * v y‖ ^ 2
  have hF_cont : Continuous F_res := by
    have hl : Continuous (laplacian v) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 v)]
      exact continuous_finsetSum_isakov _ fun j _ => continuous_dirDeriv2 b3 j hv
    have hqc := continuous_liouvillePotentialReal (contDiff_shiftedEven0 hγ hnd)
      (shiftedEven0_pos hgp)
    exact (hl.neg.add (hqc.mul hv.continuous)).norm.pow 2
  have hpt : ∀ x ∈ boxSetND b3 L,
      ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ))
          (fun z => (realCondSqrt γ z)⁻¹ * vo z) x‖ ^ 2 ≤
        2 * C_max * (F_res (x - c) + F_res (reflect0Lin (x - c))) := by
    intro x hx
    have hx0 : x 0 ≤ L / 2 := by
      have h0 := hx 0
      rw [show ⟪b3 0, x⟫ = x 0 by simp [b3, EuclideanSpace.inner_single_left]] at h0
      exact h0.2
    rw [divAnisoOpND_isoMat3_liouville hγ hgp hvo_cd x, hlap_vo x]
    have hq_eq1 : liouvillePotentialReal γ x =
        liouvillePotentialReal (shiftedEven0 L γ) (x - c) :=
      (liouvillePotentialReal_shiftedEven0_eq hγ hgp hnd hx0).symm
    have hq_eq2 : liouvillePotentialReal γ x =
        liouvillePotentialReal (shiftedEven0 L γ) (reflect0Lin (x - c)) := by
      rw [hq_eq1, liouvillePotentialReal_shiftedEven0_even hγ hgp hnd]
    set A := -laplacian v (x - c) +
      liouvillePotentialReal (shiftedEven0 L γ) (x - c) * v (x - c)
    set B := -laplacian v (reflect0Lin (x - c)) +
      liouvillePotentialReal (shiftedEven0 L γ) (reflect0Lin (x - c)) * v (reflect0Lin (x - c))
    have halg : laplacian v (x - c) - laplacian v (reflect0Lin (x - c)) -
        liouvillePotentialReal γ x * vo x = B - A := by
      dsimp only [A, B, vo]
      rw [mul_sub]
      conv_lhs => rhs; lhs; rw [hq_eq1]
      conv_lhs => rhs; rhs; rw [hq_eq2]
      ring
    rw [halg, norm_mul, mul_pow]
    have hsq_le : ‖realCondSqrt γ x‖ ^ 2 ≤ C_max := by
      unfold realCondSqrt
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (hgp x).le]
      exact (hbnd x).2
    have hba : ‖B - A‖ ^ 2 ≤ 2 * (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
      have h1 : ‖B - A‖ ≤ ‖A‖ + ‖B‖ := (norm_sub_le B A).trans_eq (add_comm _ _)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖A‖ - ‖B‖)]
    calc ‖realCondSqrt γ x‖ ^ 2 * ‖B - A‖ ^ 2
        ≤ C_max * (2 * (‖A‖ ^ 2 + ‖B‖ ^ 2)) :=
          mul_le_mul hsq_le hba (sq_nonneg _) hC_pos.le
      _ = 2 * C_max * (F_res (x - c) + F_res (reflect0Lin (x - c))) := by ring
  have hcont_lhs : Continuous (fun x =>
      ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ))
        (fun z => (realCondSqrt γ z)⁻¹ * vo z) x‖ ^ 2) := by
    simp_rw [divAnisoOpND_isoMat3_liouville hγ hgp hvo_cd]
    have hl : Continuous (laplacian vo) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 b3 vo)]
      exact continuous_finsetSum_isakov _ fun j _ => continuous_dirDeriv2 b3 j hvo_cd
    exact ((contDiff_realCondSqrt hγ hgp).continuous.mul
      (hl.sub ((continuous_liouvillePotentialReal hγ hgp).mul hvo_cd.continuous))).norm.pow 2
  have hi_1 : IntegrableOn (fun x => F_res (x - c)) (boxSetND b3 L) volume :=
    integrableOn_box3_R (hF_cont.comp (continuous_id.sub continuous_const))
  have hi_2 : IntegrableOn (fun x => F_res (reflect0Lin (x - c))) (boxSetND b3 L) volume :=
    integrableOn_box3_R (hF_cont.comp (reflect0Lin.continuous.comp
      (continuous_id.sub continuous_const)))
  calc ∫ x in boxSetND b3 L,
          ‖divAnisoOpND b3 (anisoRealToC (isoMat3 γ))
            (fun z => (realCondSqrt γ z)⁻¹ * vo z) x‖ ^ 2
      ≤ ∫ x in boxSetND b3 L, 2 * C_max * (F_res (x - c) + F_res (reflect0Lin (x - c))) :=
        setIntegral_mono_on (integrableOn_box3_R hcont_lhs)
          ((hi_1.add hi_2).const_mul (2 * C_max)) (measurableSet_boxSetND b3 L) hpt
    _ = 2 * C_max * ((∫ x in boxSetND b3 L, F_res (x - c)) +
          ∫ x in boxSetND b3 L, F_res (reflect0Lin (x - c))) := by
        rw [integral_const_mul, integral_add hi_1 hi_2]
    _ ≤ 2 * C_max * (ε + ε) := by
        have h1 := (setIntegral_shift_le_3L hL hF_cont (fun _ => sq_nonneg _)).trans hres
        have h2 := (setIntegral_reflect_shift_le_3L hL hF_cont (fun _ => sq_nonneg _)).trans hres
        exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)
    _ = 4 * C_max * ε := by ring

/-- Private Helper 4a: `L²(Q_L)` and `H¹`-seminorm bounds on odd-reflected `v^odd`. -/
private lemma isakov_odd_v_L2_and_grad_le {L s σ B_ψ B_dψ : ℝ} (hL : 0 < L)
    (hs : 0 < s) (hσ : σ ^ 2 = 1)
    {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    {v ψ : R3 → ℂ} (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ)
    (hveq : ∀ y, v y = rotPlaneWave3D hζ hω horth s σ y * (1 + ψ y))
    (hψL2 : ∫ y in boxSetND b3 (3 * L), ‖ψ y‖ ^ 2 ≤ B_ψ)
    (hdψL2 : ∫ y in boxSetND b3 (3 * L), ∑ j : Fin 3, ‖dirDeriv b3 j ψ y‖ ^ 2 ≤ B_dψ) :
    let β := cgoBetaND (‖ζ‖ • b3 0) s
    let E_β := Real.exp (2 * (3 * L) * β)
    let vo : R3 → ℂ := fun x => v (x - (L / 2) • b3 0) - v (reflect0Lin (x - (L / 2) • b3 0))
    (∫ x in boxSetND b3 L, ‖vo x‖ ^ 2) ≤ 8 * E_β ^ 2 * (L ^ 3 + B_ψ) ∧
    (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2) ≤
      16 * E_β ^ 2 * (4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ) := by
  set c : R3 := (L / 2) • b3 0
  set L_ext : ℝ := 3 * L
  set β := cgoBetaND (‖ζ‖ • b3 0) s
  have hβ_pos : 0 < β := cgoBetaND_pos _ hs
  set E_β := Real.exp (2 * L_ext * β)
  set B_vL2 := 8 * E_β ^ 2 * (L ^ 3 + B_ψ)
  set B_dvL2 := 16 * E_β ^ 2 * (4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ)
  let vo : R3 → ℂ := fun x => v (x - c) - v (reflect0Lin (x - c))
  have hsh_cd : ContDiff ℝ 2 (fun x : R3 => x - c) := contDiff_id.sub contDiff_const
  have hrf_cd : ContDiff ℝ 2 (fun x : R3 => reflect0Lin (x - c)) :=
    reflect0Lin.toContinuousLinearMap.contDiff.comp hsh_cd
  have hv1 : ContDiff ℝ 2 (fun z => v (z - c)) := hv.comp hsh_cd
  have hv2 : ContDiff ℝ 2 (fun z => v (reflect0Lin (z - c))) := hv.comp hrf_cd
  have hBψ_nn : 0 ≤ B_ψ :=
    le_trans (setIntegral_nonneg (measurableSet_boxSetND b3 L_ext) fun _ _ => sq_nonneg _) hψL2
  have hBdψ_nn : 0 ≤ B_dψ :=
    le_trans (setIntegral_nonneg (measurableSet_boxSetND b3 L_ext)
      fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hdψL2
  have hσ_abs : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    nlinarith [abs_nonneg σ]
  have hW_norm_le : ∀ y ∈ boxSetND b3 L_ext, ‖rotPlaneWave3D hζ hω horth s σ y‖ ≤ E_β := by
    intro y hy
    rw [norm_rotPlaneWave3D]
    refine Real.exp_le_exp.mpr ?_
    have hny : ‖y‖ ≤ 2 * L_ext := by
      have hsq : ‖y‖ ^ 2 ≤ (2 * L_ext) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        have hc : ∀ j : Fin 3, ‖y j‖ ^ 2 ≤ (L_ext / 2) ^ 2 := fun j => by
          have hj := hy j
          rw [show ⟪b3 j, y⟫ = y j by simp [b3, EuclideanSpace.inner_single_left]] at hj
          rw [Real.norm_eq_abs, sq_abs]
          have hab : |y j| ≤ L_ext / 2 := abs_le.mpr ⟨by linarith [hj.1], hj.2⟩
          nlinarith [sq_abs (y j), abs_nonneg (y j)]
        have h3 := add_le_add (add_le_add (hc 0) (hc 1)) (hc 2)
        nlinarith
      nlinarith [norm_nonneg y]
    have hcs : |⟪ω, y⟫| ≤ 2 * L_ext :=
      (abs_real_inner_le_norm _ _).trans (by rw [hω, one_mul]; exact hny)
    have habs : |-(σ * β) * ⟪ω, y⟫| ≤ 2 * L_ext * β := by
      rw [abs_mul, abs_neg, abs_mul, hσ_abs, one_mul, abs_of_pos hβ_pos]; nlinarith
    exact (le_abs_self _).trans habs
  have hvol_L : ∫ _x in boxSetND b3 L, (1 : ℝ) = L ^ 3 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND_b3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  -- Step 1: ∫_{Q_L} ‖vo‖² ≤ B_vL2
  have hv_pt : ∀ y ∈ boxSetND b3 L_ext, ‖v y‖ ^ 2 ≤ 2 * E_β ^ 2 * (1 + ‖ψ y‖ ^ 2) := by
    intro y hy
    rw [hveq y, norm_mul, mul_pow]
    have h1 : ‖rotPlaneWave3D hζ hω horth s σ y‖ ^ 2 ≤ E_β ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hW_norm_le y hy) 2
    have h2 : ‖1 + ψ y‖ ^ 2 ≤ 2 * (1 + ‖ψ y‖ ^ 2) := by
      have ha : ‖(1 : ℂ) + ψ y‖ ≤ 1 + ‖ψ y‖ := by simpa using norm_add_le (1 : ℂ) (ψ y)
      have hb := pow_le_pow_left₀ (norm_nonneg _) ha 2
      nlinarith [sq_nonneg (1 - ‖ψ y‖)]
    exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hv_L2 : ∫ x in boxSetND b3 L, ‖vo x‖ ^ 2 ≤ B_vL2 := by
    have hpt : ∀ x ∈ boxSetND b3 L, ‖vo x‖ ^ 2 ≤
        4 * E_β ^ 2 * (2 + ‖ψ (x - c)‖ ^ 2 + ‖ψ (reflect0Lin (x - c))‖ ^ 2) := by
      intro x hx
      have hsub_sq : ‖vo x‖ ^ 2 ≤ 2 * (‖v (x - c)‖ ^ 2 + ‖v (reflect0Lin (x - c))‖ ^ 2) := by
        have h1 : ‖vo x‖ ≤ ‖v (x - c)‖ + ‖v (reflect0Lin (x - c))‖ := norm_sub_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖v (x - c)‖ - ‖v (reflect0Lin (x - c))‖)]
      have h1 := hv_pt (x - c) (shift_boxSetND_subset_3L hL hx)
      have h2 := hv_pt (reflect0Lin (x - c)) (reflect_shift_boxSetND_subset_3L hL hx)
      linarith
    have hvo_c : Continuous (fun x => ‖vo x‖ ^ 2) := (hv1.sub hv2).continuous.norm.pow 2
    have hi_c : IntegrableOn (fun _x : R3 => (2 : ℝ)) (boxSetND b3 L) volume :=
      integrableOn_box3_R continuous_const
    have hi_1 : IntegrableOn (fun x => ‖ψ (x - c)‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_box3_R ((hψ.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2)
    have hi_2 : IntegrableOn (fun x => ‖ψ (reflect0Lin (x - c))‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_box3_R ((hψ.continuous.comp
        (reflect0Lin.continuous.comp (continuous_id.sub continuous_const))).norm.pow 2)
    have hi_12 : IntegrableOn (fun x => 2 + ‖ψ (x - c)‖ ^ 2) (boxSetND b3 L) volume :=
      hi_c.add hi_1
    have hi_123 : IntegrableOn (fun x => 2 + ‖ψ (x - c)‖ ^ 2 + ‖ψ (reflect0Lin (x - c))‖ ^ 2)
        (boxSetND b3 L) volume := hi_12.add hi_2
    have hi_rhs : IntegrableOn
        (fun x => 4 * E_β ^ 2 * (2 + ‖ψ (x - c)‖ ^ 2 + ‖ψ (reflect0Lin (x - c))‖ ^ 2))
        (boxSetND b3 L) volume := hi_123.const_mul (4 * E_β ^ 2)
    calc ∫ x in boxSetND b3 L, ‖vo x‖ ^ 2
        ≤ ∫ x in boxSetND b3 L, 4 * E_β ^ 2 *
            (2 + ‖ψ (x - c)‖ ^ 2 + ‖ψ (reflect0Lin (x - c))‖ ^ 2) :=
          setIntegral_mono_on (integrableOn_box3_R hvo_c) hi_rhs (measurableSet_boxSetND b3 L) hpt
      _ = 4 * E_β ^ 2 * ((∫ _x in boxSetND b3 L, (2 : ℝ)) +
            (∫ x in boxSetND b3 L, ‖ψ (x - c)‖ ^ 2) +
            ∫ x in boxSetND b3 L, ‖ψ (reflect0Lin (x - c))‖ ^ 2) := by
          rw [integral_const_mul, integral_add hi_12 hi_2, integral_add hi_c hi_1]
      _ ≤ 4 * E_β ^ 2 * (2 * L ^ 3 + B_ψ + B_ψ) := by
          have hc2 : ∫ _x in boxSetND b3 L, (2 : ℝ) = 2 * L ^ 3 := by
            rw [show (fun _x : R3 => (2 : ℝ)) = fun _x => 2 * (1 : ℝ) by ext; ring,
              integral_const_mul, hvol_L]
          have h1 : ∫ x in boxSetND b3 L, ‖ψ (x - c)‖ ^ 2 ≤ B_ψ :=
            (setIntegral_shift_le_3L hL (f := fun x => ‖ψ x‖ ^ 2) (hψ.continuous.norm.pow 2)
              (fun _ => sq_nonneg _)).trans hψL2
          have h2 : ∫ x in boxSetND b3 L, ‖ψ (reflect0Lin (x - c))‖ ^ 2 ≤ B_ψ :=
            (setIntegral_reflect_shift_le_3L hL (f := fun x => ‖ψ x‖ ^ 2)
              (hψ.continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hψL2
          rw [hc2]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = B_vL2 := by dsimp only [B_vL2]; ring
  -- Step 2: ∫_{Q_L} ∑ j, ‖∂_j vo‖² ≤ B_dvL2
  have hdv_pt : ∀ y ∈ boxSetND b3 L_ext,
      ∑ j : Fin 3, ‖dirDeriv b3 j v y‖ ^ 2 ≤
        2 * E_β ^ 2 * (4 * β ^ 2 * (1 + ‖ψ y‖ ^ 2) + ∑ j : Fin 3, ‖dirDeriv b3 j ψ y‖ ^ 2) := by
    intro y hy
    set T := cgoRotIso hζ hω horth
    set b_rot := cgoFrameND hd3 (‖ζ‖ • b3 0)
    set z_vec := cgoSignedVec3D (‖ζ‖ • b3 0) s σ
    have hW_cd : ContDiff ℝ 1 (rotPlaneWave3D hζ hω horth s σ) :=
      ((contDiff_cgoPlaneWaveND z_vec).comp T.symm.toContinuousLinearMap.contDiff).of_le (by simp)
    have hdir_W : ∀ j : Fin 3,
        dirDeriv b3 j (rotPlaneWave3D hζ hω horth s σ) y =
          rotPlaneWave3D hζ hω horth s σ y * (Complex.I * evalRND z_vec (T.symm (b3 j))) :=
      fun j => by
        unfold rotPlaneWave3D dirDeriv
        have h1 := ((contDiff_cgoPlaneWaveND z_vec).differentiable (by simp)
          (T.symm y)).hasFDerivAt.comp y T.symm.toContinuousLinearMap.hasFDerivAt
        change fderiv ℝ ((cgoPlaneWaveND z_vec) ∘ T.symm) y (b3 j) = _
        rw [h1.fderiv, ContinuousLinearMap.comp_apply]
        change fderiv ℝ (cgoPlaneWaveND z_vec) (T.symm y) (T.symm (b3 j)) = _
        have h2 := dirDeriv_cgoPlaneWaveND (b3.map T.symm) j z_vec (T.symm y)
        unfold dirDeriv at h2
        have h2' : fderiv ℝ (cgoPlaneWaveND z_vec) (T.symm y) (T.symm (b3 j)) =
            Complex.I * evalRND z_vec (T.symm (b3 j)) * cgoPlaneWaveND z_vec (T.symm y) := by
          simpa using h2
        rw [h2']; ring
    have hsum_z : ∑ j : Fin 3, ‖Complex.I * evalRND z_vec (T.symm (b3 j))‖ ^ 2 = 2 * β ^ 2 := by
      have hre_s : ∑ j : Fin 3, ⟪z_vec.re, T.symm (b3 j)⟫ ^ 2 = β ^ 2 := by
        have h := ((b3.map T.symm).repr.norm_map z_vec.re).symm
        rw [norm_re_cgoSignedVec3D (‖ζ‖ • b3 0) hs σ hσ] at h
        change β = ‖(b3.map T.symm).repr z_vec.re‖ at h
        rw [h, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]; rfl
      have him_s : ∑ j : Fin 3, ⟪z_vec.im, T.symm (b3 j)⟫ ^ 2 = β ^ 2 := by
        have hni : ‖z_vec.im‖ = β := by
          change ‖(σ * β) • b_rot (idx2 hd3)‖ = β
          rw [norm_smul, Real.norm_eq_abs, b_rot.orthonormal.1 _, mul_one, abs_mul, hσ_abs,
            one_mul, abs_of_pos hβ_pos]
        have h := ((b3.map T.symm).repr.norm_map z_vec.im).symm
        rw [hni] at h
        rw [h, EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [OrthonormalBasis.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]; rfl
      have hterm : ∀ j : Fin 3, ‖Complex.I * evalRND z_vec (T.symm (b3 j))‖ ^ 2 =
          ⟪z_vec.re, T.symm (b3 j)⟫ ^ 2 + ⟪z_vec.im, T.symm (b3 j)⟫ ^ 2 := fun j => by
        rw [norm_mul, Complex.norm_I, one_mul, evalRND, Complex.sq_norm, Complex.normSq_apply]
        simp [sq]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, hre_s, him_s]; ring
    have hterm_v : ∀ j : Fin 3,
        ‖dirDeriv b3 j v y‖ ^ 2 ≤
          2 * E_β ^ 2 * (‖Complex.I * evalRND z_vec (T.symm (b3 j))‖ ^ 2 * ‖1 + ψ y‖ ^ 2 +
            ‖dirDeriv b3 j ψ y‖ ^ 2) := fun j => by
      have hv_fun : v = fun z => rotPlaneWave3D hζ hω horth s σ z * (1 + ψ z) := funext hveq
      have hdv : dirDeriv b3 j v y = rotPlaneWave3D hζ hω horth s σ y *
          (Complex.I * evalRND z_vec (T.symm (b3 j)) * (1 + ψ y) + dirDeriv b3 j ψ y) := by
        rw [hv_fun, dirDeriv_mul b3 j (hW_cd.differentiable one_ne_zero y)
            ((contDiff_const.add hψ).differentiable (by norm_num) y),
          hdir_W j, dirDeriv_add b3 j (differentiableAt_const (1 : ℂ))
            (hψ.differentiable (by norm_num) y)]
        have hd1 : dirDeriv b3 j (fun _ : R3 => (1 : ℂ)) y = 0 := by unfold dirDeriv; simp
        rw [hd1, zero_add]; ring
      rw [hdv, norm_mul, mul_pow]
      have h1 : ‖rotPlaneWave3D hζ hω horth s σ y‖ ^ 2 ≤ E_β ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hW_norm_le y hy) 2
      have h2 : ‖Complex.I * evalRND z_vec (T.symm (b3 j)) * (1 + ψ y) + dirDeriv b3 j ψ y‖ ^ 2 ≤
          2 * (‖Complex.I * evalRND z_vec (T.symm (b3 j))‖ ^ 2 * ‖1 + ψ y‖ ^ 2 +
            ‖dirDeriv b3 j ψ y‖ ^ 2) := by
        have ha := norm_add_le (Complex.I * evalRND z_vec (T.symm (b3 j)) * (1 + ψ y))
          (dirDeriv b3 j ψ y)
        rw [norm_mul] at ha
        have hb := pow_le_pow_left₀ (norm_nonneg _) ha 2
        nlinarith [sq_nonneg (‖Complex.I * evalRND z_vec (T.symm (b3 j))‖ * ‖1 + ψ y‖ -
          ‖dirDeriv b3 j ψ y‖)]
      exact (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    have h1ψ : ‖1 + ψ y‖ ^ 2 ≤ 2 * (1 + ‖ψ y‖ ^ 2) := by
      have ha : ‖(1 : ℂ) + ψ y‖ ≤ 1 + ‖ψ y‖ := by simpa using norm_add_le (1 : ℂ) (ψ y)
      have hb := pow_le_pow_left₀ (norm_nonneg _) ha 2
      nlinarith [sq_nonneg (1 - ‖ψ y‖)]
    calc ∑ j : Fin 3, ‖dirDeriv b3 j v y‖ ^ 2
        ≤ ∑ j : Fin 3, 2 * E_β ^ 2 *
            (‖Complex.I * evalRND z_vec (T.symm (b3 j))‖ ^ 2 * ‖1 + ψ y‖ ^ 2 +
              ‖dirDeriv b3 j ψ y‖ ^ 2) := Finset.sum_le_sum fun j _ => hterm_v j
      _ = 2 * E_β ^ 2 * ((∑ j : Fin 3, ‖Complex.I * evalRND z_vec (T.symm (b3 j))‖ ^ 2) *
            ‖1 + ψ y‖ ^ 2 + ∑ j : Fin 3, ‖dirDeriv b3 j ψ y‖ ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ 2 * E_β ^ 2 * (4 * β ^ 2 * (1 + ‖ψ y‖ ^ 2) + ∑ j : Fin 3, ‖dirDeriv b3 j ψ y‖ ^ 2) := by
          rw [hsum_z]
          exact mul_le_mul_of_nonneg_left (add_le_add (by nlinarith) le_rfl) (by positivity)
  have hdv_L2 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2 ≤ B_dvL2 := by
    have hdir_sh : ∀ (j : Fin 3) (x : R3),
        dirDeriv b3 j (fun z => v (z - c)) x = dirDeriv b3 j v (x - c) := fun j x => by
      unfold dirDeriv
      have hd := (hv.differentiable (by norm_num) (x - c)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const c)
      change fderiv ℝ (v ∘ fun z => id z - c) x (b3 j) = _
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
    have hdir_rf : ∀ (j : Fin 3) (x : R3),
        ‖dirDeriv b3 j (fun z => v (reflect0Lin (z - c))) x‖ =
          ‖dirDeriv b3 j v (reflect0Lin (x - c))‖ := fun j x => by
      unfold dirDeriv
      have hd := (hv.differentiable (by norm_num) (reflect0Lin (x - c))).hasFDerivAt.comp x
        (reflect0Lin.toContinuousLinearMap.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c))
      change ‖fderiv ℝ (v ∘ reflect0Lin.toContinuousLinearMap ∘ fun z => id z - c) x (b3 j)‖ = _
      rw [hd.fderiv]
      change ‖fderiv ℝ v (reflect0Lin (x - c)) (reflect0Lin (b3 j))‖ = _
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [reflect0Lin_b3_0, map_neg, norm_neg]
      · have h1 : reflect0Lin (b3 1) = b3 1 := by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [reflect0Lin_apply_0]; simp [b3, EuclideanSpace.basisFun_apply]
          · rw [reflect0Lin_apply_1]
          · rw [reflect0Lin_apply_2]
        rw [h1]
      · have h2 : reflect0Lin (b3 2) = b3 2 := by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [reflect0Lin_apply_0]; simp [b3, EuclideanSpace.basisFun_apply]
          · rw [reflect0Lin_apply_1]
          · rw [reflect0Lin_apply_2]
        rw [h2]
    let G_d : R3 → ℝ := fun y => 4 * β ^ 2 * (1 + ‖ψ y‖ ^ 2) +
      ∑ j : Fin 3, ‖dirDeriv b3 j ψ y‖ ^ 2
    have hGd_cont : Continuous G_d :=
      (continuous_const.mul (continuous_const.add (hψ.continuous.norm.pow 2))).add
        (continuous_finsetSum_isakov _ fun j _ => (continuous_dirDeriv b3 j hψ).norm.pow 2)
    have hpt : ∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2 ≤
        4 * E_β ^ 2 * (G_d (x - c) + G_d (reflect0Lin (x - c))) := by
      intro x hx
      have h1 : ∀ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2 ≤
          2 * (‖dirDeriv b3 j v (x - c)‖ ^ 2 + ‖dirDeriv b3 j v (reflect0Lin (x - c))‖ ^ 2) := by
        intro j
        have hsub_d : dirDeriv b3 j vo x = dirDeriv b3 j (fun z => v (z - c)) x -
            dirDeriv b3 j (fun z => v (reflect0Lin (z - c))) x := by
          unfold dirDeriv
          have hd := (hv1.differentiable (by norm_num) x).hasFDerivAt.sub
            (hv2.differentiable (by norm_num) x).hasFDerivAt
          change fderiv ℝ ((fun z => v (z - c)) - fun z => v (reflect0Lin (z - c))) x (b3 j) = _
          rw [hd.fderiv]; rfl
        rw [hsub_d, hdir_sh j x]
        have ha := norm_sub_le (dirDeriv b3 j v (x - c))
          (dirDeriv b3 j (fun z => v (reflect0Lin (z - c))) x)
        rw [hdir_rf j x] at ha
        have hb := pow_le_pow_left₀ (norm_nonneg _) ha 2
        nlinarith [sq_nonneg (‖dirDeriv b3 j v (x - c)‖ -
          ‖dirDeriv b3 j v (reflect0Lin (x - c))‖)]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j
      rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
      have hd1 := hdv_pt (x - c) (shift_boxSetND_subset_3L hL hx)
      have hd2 := hdv_pt (reflect0Lin (x - c)) (reflect_shift_boxSetND_subset_3L hL hx)
      dsimp only [G_d]; linarith
    have hlhs_c : Continuous (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2) :=
      continuous_finsetSum_isakov _ fun j _ =>
        (continuous_dirDeriv b3 j (hv1.sub hv2)).norm.pow 2
    have hi_1 : IntegrableOn (fun x => G_d (x - c)) (boxSetND b3 L) volume :=
      integrableOn_box3_R (hGd_cont.comp (continuous_id.sub continuous_const))
    have hi_2 : IntegrableOn (fun x => G_d (reflect0Lin (x - c))) (boxSetND b3 L) volume :=
      integrableOn_box3_R (hGd_cont.comp (reflect0Lin.continuous.comp
        (continuous_id.sub continuous_const)))
    have hi_12 : IntegrableOn (fun x => G_d (x - c) + G_d (reflect0Lin (x - c)))
        (boxSetND b3 L) volume := hi_1.add hi_2
    have hi_c1 : IntegrableOn (fun _x : R3 => 4 * β ^ 2) (boxSetND b3 L) volume :=
      integrableOn_box3_R continuous_const
    have hi_p1 : IntegrableOn (fun x => 4 * β ^ 2 * ‖ψ (x - c)‖ ^ 2) (boxSetND b3 L) volume :=
      integrableOn_box3_R (continuous_const.mul
        ((hψ.continuous.comp (continuous_id.sub continuous_const)).norm.pow 2))
    have hi_cp1 : IntegrableOn (fun x => 4 * β ^ 2 + 4 * β ^ 2 * ‖ψ (x - c)‖ ^ 2)
        (boxSetND b3 L) volume := hi_c1.add hi_p1
    have hi_d1 : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j ψ (x - c)‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_box3_R ((continuous_finsetSum_isakov _ fun j _ =>
        (continuous_dirDeriv b3 j hψ).norm.pow 2).comp (continuous_id.sub continuous_const))
    have hi_p2 : IntegrableOn (fun x => 4 * β ^ 2 * ‖ψ (reflect0Lin (x - c))‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_box3_R (continuous_const.mul ((hψ.continuous.comp
        (reflect0Lin.continuous.comp (continuous_id.sub continuous_const))).norm.pow 2))
    have hi_cp2 : IntegrableOn (fun x => 4 * β ^ 2 + 4 * β ^ 2 * ‖ψ (reflect0Lin (x - c))‖ ^ 2)
        (boxSetND b3 L) volume := hi_c1.add hi_p2
    have hi_d2 : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j ψ (reflect0Lin (x - c))‖ ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_box3_R ((continuous_finsetSum_isakov _ fun j _ =>
        (continuous_dirDeriv b3 j hψ).norm.pow 2).comp
          (reflect0Lin.continuous.comp (continuous_id.sub continuous_const)))
    have hGd_sh : ∫ x in boxSetND b3 L, G_d (x - c) ≤ 4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ := by
      have heq : (fun x => G_d (x - c)) = fun x =>
          (4 * β ^ 2 + 4 * β ^ 2 * ‖ψ (x - c)‖ ^ 2) +
            ∑ j : Fin 3, ‖dirDeriv b3 j ψ (x - c)‖ ^ 2 := funext fun x => by
        dsimp only [G_d]; ring
      rw [heq, integral_add hi_cp1 hi_d1, integral_add hi_c1 hi_p1,
        show (fun _x : R3 => 4 * β ^ 2) = fun _x => (4 * β ^ 2) * (1 : ℝ) by ext; ring,
        integral_const_mul, hvol_L, integral_const_mul]
      have h1 : ∫ x in boxSetND b3 L, ‖ψ (x - c)‖ ^ 2 ≤ B_ψ :=
        (setIntegral_shift_le_3L hL (f := fun x => ‖ψ x‖ ^ 2) (hψ.continuous.norm.pow 2)
          (fun _ => sq_nonneg _)).trans hψL2
      have h2 : ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j ψ (x - c)‖ ^ 2 ≤ B_dψ :=
        (setIntegral_shift_le_3L hL (f := fun x => ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2)
          (continuous_finsetSum_isakov _ fun j _ => (continuous_dirDeriv b3 j hψ).norm.pow 2)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hdψL2
      have h1' : 4 * β ^ 2 * (∫ x in boxSetND b3 L, ‖ψ (x - c)‖ ^ 2) ≤ 4 * β ^ 2 * B_ψ :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hGd_rf : ∫ x in boxSetND b3 L, G_d (reflect0Lin (x - c)) ≤
        4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ := by
      have heq : (fun x => G_d (reflect0Lin (x - c))) = fun x =>
          (4 * β ^ 2 + 4 * β ^ 2 * ‖ψ (reflect0Lin (x - c))‖ ^ 2) +
            ∑ j : Fin 3, ‖dirDeriv b3 j ψ (reflect0Lin (x - c))‖ ^ 2 := funext fun x => by
        dsimp only [G_d]; ring
      rw [heq, integral_add hi_cp2 hi_d2, integral_add hi_c1 hi_p2,
        show (fun _x : R3 => 4 * β ^ 2) = fun _x => (4 * β ^ 2) * (1 : ℝ) by ext; ring,
        integral_const_mul, hvol_L, integral_const_mul]
      have h1 : ∫ x in boxSetND b3 L, ‖ψ (reflect0Lin (x - c))‖ ^ 2 ≤ B_ψ :=
        (setIntegral_reflect_shift_le_3L hL (f := fun x => ‖ψ x‖ ^ 2) (hψ.continuous.norm.pow 2)
          (fun _ => sq_nonneg _)).trans hψL2
      have h2 : ∫ x in boxSetND b3 L,
            ∑ j : Fin 3, ‖dirDeriv b3 j ψ (reflect0Lin (x - c))‖ ^ 2 ≤ B_dψ :=
        (setIntegral_reflect_shift_le_3L hL (f := fun x => ∑ j : Fin 3, ‖dirDeriv b3 j ψ x‖ ^ 2)
          (continuous_finsetSum_isakov _ fun j _ => (continuous_dirDeriv b3 j hψ).norm.pow 2)
          (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hdψL2
      have h1' : 4 * β ^ 2 * (∫ x in boxSetND b3 L, ‖ψ (reflect0Lin (x - c))‖ ^ 2) ≤
          4 * β ^ 2 * B_ψ := mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    have hnn_term : 0 ≤ 4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ := by positivity
    calc ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2
        ≤ ∫ x in boxSetND b3 L, 4 * E_β ^ 2 * (G_d (x - c) + G_d (reflect0Lin (x - c))) :=
          setIntegral_mono_on (integrableOn_box3_R hlhs_c)
            (hi_12.const_mul (4 * E_β ^ 2)) (measurableSet_boxSetND b3 L) hpt
      _ = 4 * E_β ^ 2 * ((∫ x in boxSetND b3 L, G_d (x - c)) +
            ∫ x in boxSetND b3 L, G_d (reflect0Lin (x - c))) := by
          rw [integral_const_mul, integral_add hi_1 hi_2]
      _ ≤ 4 * E_β ^ 2 * ((4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ) +
            (4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ)) :=
          mul_le_mul_of_nonneg_left (add_le_add hGd_sh hGd_rf) (by positivity)
      _ = 8 * E_β ^ 2 * (4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ) := by ring
      _ ≤ B_dvL2 := by
          dsimp only [B_dvL2]
          exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg E_β]) hnn_term
  exact ⟨hv_L2, hdv_L2⟩

/-- Private Helper 4b: `ε`-independent `H¹` gradient norm squared bound on odd-reflected waves
`w^odd = (√γ)⁻¹ (v(· - c) - v(R(· - c)))`. -/
private lemma isakov_odd_w_grad_H1_le {L c_min C_max M₁ s σ B_ψ B_dψ : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (hs : 0 < s) (hσ : σ ^ 2 = 1)
    {ζ ω : R3} (hζ : ζ ≠ 0) (hω : ‖ω‖ = 1) (horth : ⟪ω, ζ⟫ = 0)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hgp : ∀ x, 0 < γ x)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hgb : ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M₁)
    {v ψ : R3 → ℂ} (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ)
    (hveq : ∀ y, v y = rotPlaneWave3D hζ hω horth s σ y * (1 + ψ y))
    (hψL2 : ∫ y in boxSetND b3 (3 * L), ‖ψ y‖ ^ 2 ≤ B_ψ)
    (hdψL2 : ∫ y in boxSetND b3 (3 * L), ∑ j : Fin 3, ‖dirDeriv b3 j ψ y‖ ^ 2 ≤ B_dψ)
    (hwo_cd : ContDiff ℝ 1 (fun x => (realCondSqrt γ x)⁻¹ *
      (v (x - (L / 2) • b3 0) - v (reflect0Lin (x - (L / 2) • b3 0))))) :
    let β := cgoBetaND (‖ζ‖ • b3 0) s
    let E_β := Real.exp (2 * (3 * L) * β)
    let B_vL2 := 8 * E_β ^ 2 * (L ^ 3 + B_ψ)
    let B_dvL2 := 16 * E_β ^ 2 * (4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ)
    h1GradNormSqC L (embH1C L hL (fun x => (realCondSqrt γ x)⁻¹ *
      (v (x - (L / 2) • b3 0) - v (reflect0Lin (x - (L / 2) • b3 0)))) hwo_cd) ≤
      (2 / c_min) * B_dvL2 + (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * B_vL2 := by
  set c : R3 := (L / 2) • b3 0
  set β := cgoBetaND (‖ζ‖ • b3 0) s
  set E_β := Real.exp (2 * (3 * L) * β)
  set B_vL2 := 8 * E_β ^ 2 * (L ^ 3 + B_ψ)
  set B_dvL2 := 16 * E_β ^ 2 * (4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ)
  let vo : R3 → ℂ := fun x => v (x - c) - v (reflect0Lin (x - c))
  let wo : R3 → ℂ := fun x => (realCondSqrt γ x)⁻¹ * vo x
  have hsh_cd : ContDiff ℝ 2 (fun x : R3 => x - c) := contDiff_id.sub contDiff_const
  have hrf_cd : ContDiff ℝ 2 (fun x : R3 => reflect0Lin (x - c)) :=
    reflect0Lin.toContinuousLinearMap.contDiff.comp hsh_cd
  have hvo_cd : ContDiff ℝ 2 vo := (hv.comp hsh_cd).sub (hv.comp hrf_cd)
  have hsinv_cd : ContDiff ℝ 2 (fun z => (realCondSqrt γ z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hgp z)).comp z
      (contDiff_realCondSqrt hγ hgp).contDiffAt
  have ⟨hv_L2, hdv_L2⟩ :=
    isakov_odd_v_L2_and_grad_le hL hs hσ hζ hω horth hv hψ hveq hψL2 hdψL2
  have hgrad_wo_eq : h1GradNormSqC L (embH1C L hL wo hwo_cd) =
      ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j wo x‖ ^ 2 := by
    unfold h1GradNormSqC embH1C
    have hre_c : ContDiff ℝ 1 (fun z => (wo z).re) := Complex.reCLM.contDiff.comp hwo_cd
    have him_c : ContDiff ℝ 1 (fun z => (wo z).im) := Complex.imCLM.contDiff.comp hwo_cd
    rw [h1GradNormSq_embH1 hL hre_c, h1GradNormSq_embH1 hL him_c]
    have hi_re : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (wo z).re) x j) ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_box3_R (continuous_finsetSum_isakov _ fun j _ =>
        (continuous_gradVec_coord_h1 hre_c j).pow 2)
    have hi_im : IntegrableOn (fun x => ∑ j : Fin 3, (gradVec (fun z => (wo z).im) x j) ^ 2)
        (boxSetND b3 L) volume :=
      integrableOn_box3_R (continuous_finsetSum_isakov _ fun j _ =>
        (continuous_gradVec_coord_h1 him_c j).pow 2)
    rw [← integral_add hi_re hi_im]
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hb3_eq : b3 j = EuclideanSpace.single j (1 : ℝ) := by
      ext k; simp [b3, EuclideanSpace.basisFun_apply]
    have hre_d : gradVec (fun z => (wo z).re) x j = (dirDeriv b3 j wo x).re := by
      unfold gradVec dirDeriv
      have hd := Complex.reCLM.hasFDerivAt.comp x (hwo_cd.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (Complex.reCLM ∘ wo) x (EuclideanSpace.single j 1) = _
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply, hb3_eq]
    have him_d : gradVec (fun z => (wo z).im) x j = (dirDeriv b3 j wo x).im := by
      unfold gradVec dirDeriv
      have hd := Complex.imCLM.hasFDerivAt.comp x (hwo_cd.differentiable one_ne_zero x).hasFDerivAt
      change fderiv ℝ (Complex.imCLM ∘ wo) x (EuclideanSpace.single j 1) = _
      rw [hd.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply, hb3_eq]
    rw [hre_d, him_d, Complex.sq_norm, Complex.normSq_apply]; ring
  change h1GradNormSqC L (embH1C L hL wo hwo_cd) ≤ _
  rw [hgrad_wo_eq]
  have hpt_wo : ∀ x ∈ boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j wo x‖ ^ 2 ≤
      (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2) +
        (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2 := by
    intro x hx
    have hgx_ge : c_min ≤ γ x := (hbnd x).1
    have hterm : ∀ j : Fin 3, ‖dirDeriv b3 j wo x‖ ^ 2 ≤
        (2 / c_min) * ‖dirDeriv b3 j vo x‖ ^ 2 + (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2 :=
      fun j => by
        have hinv_d : dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x =
            -(((2 * γ x * Real.sqrt (γ x))⁻¹ * fderiv ℝ γ x (b3 j) : ℝ) : ℂ) := by
          have hfd_s : HasFDerivAt (fun z => (Real.sqrt (γ z))⁻¹)
              (-((2 * γ x * Real.sqrt (γ x))⁻¹ : ℝ) • fderiv ℝ γ x) x := by
            have h1 := (Real.hasDerivAt_sqrt (hgp x).ne').inv (Real.sqrt_pos.mpr (hgp x)).ne'
            have h2 := h1.comp_hasFDerivAt x (hγ.differentiable (by norm_num) x).hasFDerivAt
            refine h2.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
            simp only [smul_apply, smul_eq_mul]
            rw [Real.sq_sqrt (hgp x).le]; ring
          have hfd_c : HasFDerivAt (fun z => (realCondSqrt γ z)⁻¹)
              (Complex.ofRealCLM.comp (-((2 * γ x * Real.sqrt (γ x))⁻¹ : ℝ) • fderiv ℝ γ x)) x :=
            by
              have hfun : (fun z => (realCondSqrt γ z)⁻¹) =
                  (⇑Complex.ofRealCLM) ∘ fun z => (Real.sqrt (γ z))⁻¹ :=
                funext fun z => by simp [realCondSqrt]
              rw [hfun]; exact Complex.ofRealCLM.hasFDerivAt.comp x hfd_s
          unfold dirDeriv; rw [hfd_c.fderiv]; simp
        have hd_wo : dirDeriv b3 j wo x = (realCondSqrt γ x)⁻¹ * dirDeriv b3 j vo x +
            dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x * vo x := by
          rw [add_comm]
          exact dirDeriv_mul b3 j (hsinv_cd.differentiable (by norm_num) x)
            (hvo_cd.differentiable (by norm_num) x)
        rw [hd_wo]
        have h1 := norm_add_le ((realCondSqrt γ x)⁻¹ * dirDeriv b3 j vo x)
          (dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x * vo x)
        have h2 : ‖(realCondSqrt γ x)⁻¹ * dirDeriv b3 j vo x +
            dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x * vo x‖ ^ 2 ≤
            2 * (‖(realCondSqrt γ x)⁻¹‖ ^ 2 * ‖dirDeriv b3 j vo x‖ ^ 2 +
              ‖dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x‖ ^ 2 * ‖vo x‖ ^ 2) := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
          rw [norm_mul, norm_mul] at hsq
          nlinarith [sq_nonneg (‖(realCondSqrt γ x)⁻¹‖ * ‖dirDeriv b3 j vo x‖ -
            ‖dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x‖ * ‖vo x‖)]
        have hinv_sq : ‖(realCondSqrt γ x)⁻¹‖ ^ 2 ≤ 1 / c_min := by
          unfold realCondSqrt
          rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            inv_pow, Real.sq_sqrt (hgp x).le, one_div]
          exact inv_anti₀ hc_min hgx_ge
        have hdinv_sq : ‖dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x‖ ^ 2 ≤
            M₁ ^ 2 / (4 * c_min ^ 3) := by
          have hgx_pos : 0 < γ x := hgp x
          rw [hinv_d, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < (2 * γ x * Real.sqrt (γ x))⁻¹), mul_pow,
            inv_pow, mul_pow, mul_pow, Real.sq_sqrt hgx_pos.le]
          have hden : 4 * c_min ^ 3 ≤ 2 ^ 2 * γ x ^ 2 * γ x := by
            have hpow : c_min ^ 3 ≤ γ x ^ 3 := pow_le_pow_left₀ hc_min.le hgx_ge 3
            linarith
          have hinv_le : (2 ^ 2 * γ x ^ 2 * γ x)⁻¹ ≤ (4 * c_min ^ 3)⁻¹ :=
            inv_anti₀ (by positivity) hden
          have hnum_le : |fderiv ℝ γ x (b3 j)| ^ 2 ≤ M₁ ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hgb x hx j) 2
          calc (2 ^ 2 * γ x ^ 2 * γ x)⁻¹ * |fderiv ℝ γ x (b3 j)| ^ 2
              ≤ (4 * c_min ^ 3)⁻¹ * M₁ ^ 2 :=
                mul_le_mul hinv_le hnum_le (sq_nonneg _) (by positivity)
            _ = M₁ ^ 2 / (4 * c_min ^ 3) := by ring
        calc ‖(realCondSqrt γ x)⁻¹ * dirDeriv b3 j vo x +
                dirDeriv b3 j (fun z => (realCondSqrt γ z)⁻¹) x * vo x‖ ^ 2
            ≤ 2 * ((1 / c_min) * ‖dirDeriv b3 j vo x‖ ^ 2 +
                (M₁ ^ 2 / (4 * c_min ^ 3)) * ‖vo x‖ ^ 2) :=
              h2.trans (mul_le_mul_of_nonneg_left
                (add_le_add (mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _))
                  (mul_le_mul_of_nonneg_right hdinv_sq (sq_nonneg _))) (by norm_num))
          _ = (2 / c_min) * ‖dirDeriv b3 j vo x‖ ^ 2 +
                (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2 := by ring
    calc ∑ j : Fin 3, ‖dirDeriv b3 j wo x‖ ^ 2
        ≤ ∑ j : Fin 3, ((2 / c_min) * ‖dirDeriv b3 j vo x‖ ^ 2 +
            (M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2) := Finset.sum_le_sum fun j _ => hterm j
      _ = (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2) +
            (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hwo_c : Continuous (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j wo x‖ ^ 2) :=
    continuous_finsetSum_isakov _ fun j _ =>
      (continuous_dirDeriv b3 j (hsinv_cd.mul hvo_cd)).norm.pow 2
  have hi_dv : IntegrableOn (fun x => ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2)
      (boxSetND b3 L) volume :=
    integrableOn_box3_R (continuous_finsetSum_isakov _ fun j _ =>
      (continuous_dirDeriv b3 j hvo_cd).norm.pow 2)
  have hi_v : IntegrableOn (fun x => ‖vo x‖ ^ 2) (boxSetND b3 L) volume :=
    integrableOn_box3_R (hvo_cd.continuous.norm.pow 2)
  have hi_dv_m : IntegrableOn (fun x => (2 / c_min) * ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2)
      (boxSetND b3 L) volume := hi_dv.const_mul (2 / c_min)
  have hi_v_m : IntegrableOn (fun x => (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2)
      (boxSetND b3 L) volume := hi_v.const_mul (3 * M₁ ^ 2 / (2 * c_min ^ 3))
  have hi_sum : IntegrableOn
      (fun x => (2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2) +
        (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2) (boxSetND b3 L) volume := hi_dv_m.add hi_v_m
  calc ∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j wo x‖ ^ 2
      ≤ ∫ x in boxSetND b3 L, ((2 / c_min) * (∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * ‖vo x‖ ^ 2) :=
        setIntegral_mono_on (integrableOn_box3_R hwo_c) hi_sum (measurableSet_boxSetND b3 L) hpt_wo
    _ = (2 / c_min) * (∫ x in boxSetND b3 L, ∑ j : Fin 3, ‖dirDeriv b3 j vo x‖ ^ 2) +
          (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * (∫ x in boxSetND b3 L, ‖vo x‖ ^ 2) := by
        rw [integral_add hi_dv_m hi_v_m, integral_const_mul, integral_const_mul]
    _ ≤ (2 / c_min) * B_dvL2 + (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * B_vL2 :=
        add_le_add (mul_le_mul_of_nonneg_left hdv_L2 (by positivity))
          (mul_le_mul_of_nonneg_left hv_L2 (by positivity))

/-- Private Helper 5: Remainder bound `‖I_cgo - I_main‖ ≤ 8 M (2 √(L³) √((12 L)³) ρ + (12 L)³ ρ²)`
using exact norm-1 cancellation of ALL FOUR reflected plane-wave products. -/
private lemma isakov_odd_rem_diff_le {L M s ρ_rem : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hρ_nn : 0 ≤ ρ_rem) {ζ : R3} (hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hnd₁ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₁ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (hnd₂ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₂ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (hq₁s_le : ∀ y, ‖liouvillePotentialReal (shiftedEven0 L γ₁) y‖ ≤ M)
    (hq₂s_le : ∀ y, ‖liouvillePotentialReal (shiftedEven0 L γ₂) y‖ ≤ M)
    {v₁ ψ₁ v₂ ψ₂ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁) (hψ₁ : ContDiff ℝ 2 ψ₁)
    (hv₂ : ContDiff ℝ 2 v₂) (hψ₂ : ContDiff ℝ 2 ψ₂)
    (hv₁_eq : ∀ y, v₁ y = rotPlaneWave3D (zeta_ne_zero_of_perp hperp) (norm_isakovOmega hperp)
      (inner_isakovOmega_zeta ζ) s (-1) y * (1 + ψ₁ y))
    (hv₂_eq : ∀ y, v₂ y = rotPlaneWave3D (zeta_ne_zero_of_perp hperp) (norm_isakovOmega hperp)
      (inner_isakovOmega_zeta ζ) s 1 y * (1 + ψ₂ y))
    (hrem₁ : ∫ y in boxSetND b3 (3 * L), ‖ψ₁ y‖ ^ 2 ≤ (4 * (3 * L)) ^ 3 * ρ_rem ^ 2)
    (hrem₂ : ∫ y in boxSetND b3 (3 * L), ‖ψ₂ y‖ ^ 2 ≤ (4 * (3 * L)) ^ 3 * ρ_rem ^ 2) :
    let c : R3 := (L / 2) • b3 0
    let W_neg := rotPlaneWave3D (zeta_ne_zero_of_perp hperp) (norm_isakovOmega hperp)
      (inner_isakovOmega_zeta ζ) s (-1)
    let W_pos := rotPlaneWave3D (zeta_ne_zero_of_perp hperp) (norm_isakovOmega hperp)
      (inner_isakovOmega_zeta ζ) s 1
    ‖(∫ x in boxSetND b3 L, (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
        (v₁ (x - c) - v₁ (reflect0Lin (x - c))) * (v₂ (x - c) - v₂ (reflect0Lin (x - c)))) -
      (∫ x in boxSetND b3 L, (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
        (W_neg (x - c) - W_neg (reflect0Lin (x - c))) *
        (W_pos (x - c) - W_pos (reflect0Lin (x - c))))‖ ≤
      8 * M * (2 * Real.sqrt (L ^ 3) * Real.sqrt ((4 * (3 * L)) ^ 3) * ρ_rem +
        (4 * (3 * L)) ^ 3 * ρ_rem ^ 2) := by
  set c : R3 := (L / 2) • b3 0
  set L_ext : ℝ := 3 * L
  have hζ := zeta_ne_zero_of_perp hperp
  have hω := norm_isakovOmega hperp
  have horth := inner_isakovOmega_zeta ζ
  let W_neg : R3 → ℂ := rotPlaneWave3D hζ hω horth s (-1)
  let W_pos : R3 → ℂ := rotPlaneWave3D hζ hω horth s 1
  let v₁o : R3 → ℂ := fun x => v₁ (x - c) - v₁ (reflect0Lin (x - c))
  let v₂o : R3 → ℂ := fun x => v₂ (x - c) - v₂ (reflect0Lin (x - c))
  have hsh_cd : ContDiff ℝ 2 (fun x : R3 => x - c) := contDiff_id.sub contDiff_const
  have hrf_cd : ContDiff ℝ 2 (fun x : R3 => reflect0Lin (x - c)) :=
    reflect0Lin.toContinuousLinearMap.contDiff.comp hsh_cd
  have hq₁_cont := continuous_liouvillePotentialReal hγ₁ hγ₁pos
  have hq₂_cont := continuous_liouvillePotentialReal hγ₂ hγ₂pos
  have hW_c : Continuous W_neg ∧ Continuous W_pos :=
    ⟨(contDiff_cgoPlaneWaveND _).continuous.comp (cgoRotIso hζ hω horth).symm.continuous,
     (contDiff_cgoPlaneWaveND _).continuous.comp (cgoRotIso hζ hω horth).symm.continuous⟩
  have hi_cgo : IntegrableOn
      (fun x => (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁o x * v₂o x)
      (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (((hq₁_cont.sub hq₂_cont).mul ((hv₁.comp hsh_cd).sub (hv₁.comp hrf_cd)).continuous).mul
        ((hv₂.comp hsh_cd).sub (hv₂.comp hrf_cd)).continuous)
  have hi_main : IntegrableOn
      (fun x => (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
        (W_neg (x - c) - W_neg (reflect0Lin (x - c))) *
        (W_pos (x - c) - W_pos (reflect0Lin (x - c)))) (boxSetND b3 L) volume :=
    integrableOn_boxSetND_of_continuous b3 L
      (((hq₁_cont.sub hq₂_cont).mul
        ((hW_c.1.comp (continuous_id.sub continuous_const)).sub
          (hW_c.1.comp (reflect0Lin.continuous.comp (continuous_id.sub continuous_const))))).mul
        ((hW_c.2.comp (continuous_id.sub continuous_const)).sub
          (hW_c.2.comp (reflect0Lin.continuous.comp (continuous_id.sub continuous_const)))))
  change ‖(∫ x in boxSetND b3 L, _) - (∫ x in boxSetND b3 L, _)‖ ≤ _
  rw [← integral_sub hi_cgo hi_main]
  have hW_prod_norm : ∀ y : R3,
      ‖W_neg y * W_pos y‖ = 1 ∧ ‖W_neg (reflect0Lin y) * W_pos (reflect0Lin y)‖ = 1 ∧
      ‖W_neg (reflect0Lin y) * W_pos y‖ = 1 ∧ ‖W_neg y * W_pos (reflect0Lin y)‖ = 1 := fun y => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_comm, rotPlaneWave3D_mul]; exact norm_exp_I_real _
    · rw [mul_comm, rotPlaneWave3D_mul]; exact norm_exp_I_real _
    · rw [mul_comm, rotPlaneWave3D_cross_pos hperp s y]; exact norm_exp_I_real _
    · rw [mul_comm, rotPlaneWave3D_cross_neg hperp s y]; exact norm_exp_I_real _
  let f1 : R3 → ℝ := fun x => ‖ψ₁ (x - c)‖
  let g1r : R3 → ℝ := fun x => ‖ψ₁ (reflect0Lin (x - c))‖
  let f2 : R3 → ℝ := fun x => ‖ψ₂ (x - c)‖
  let g2r : R3 → ℝ := fun x => ‖ψ₂ (reflect0Lin (x - c))‖
  have hpt : ∀ x ∈ boxSetND b3 L,
      ‖(liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁o x * v₂o x -
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (W_neg (x - c) - W_neg (reflect0Lin (x - c))) *
          (W_pos (x - c) - W_pos (reflect0Lin (x - c)))‖ ≤
        2 * M * ((f1 x + g1r x) * 2 + (f2 x + g2r x) * 2 +
          (f1 x + g1r x) * (f2 x + g2r x)) := by
    intro x hx
    have hx0 : x 0 ≤ L / 2 := by
      have h0 := hx 0
      rw [show ⟪b3 0, x⟫ = x 0 by simp [b3, EuclideanSpace.inner_single_left]] at h0
      exact h0.2
    have hq2M : ‖liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x‖ ≤ 2 * M := by
      rw [← liouvillePotentialReal_shiftedEven0_eq hγ₁ hγ₁pos hnd₁ hx0,
        ← liouvillePotentialReal_shiftedEven0_eq hγ₂ hγ₂pos hnd₂ hx0]
      exact (norm_sub_le _ _).trans (by linarith [hq₁s_le (x - c), hq₂s_le (x - c)])
    set y := x - c
    set ry := reflect0Lin y
    set a1 := ψ₁ y; set b1 := ψ₁ ry; set a2 := ψ₂ y; set b2 := ψ₂ ry
    have hfac : v₁o x * v₂o x - (W_neg y - W_neg ry) * (W_pos y - W_pos ry) =
        (W_neg y * W_pos y) * (a1 + a2 + a1 * a2) -
        (W_neg y * W_pos ry) * (a1 + b2 + a1 * b2) -
        (W_neg ry * W_pos y) * (b1 + a2 + b1 * a2) +
        (W_neg ry * W_pos ry) * (b1 + b2 + b1 * b2) := by
      dsimp only [v₁o, v₂o, y, ry, a1, b1, a2, b2, W_neg, W_pos]
      rw [hv₁_eq (x - c), hv₁_eq (reflect0Lin (x - c)),
        hv₂_eq (x - c), hv₂_eq (reflect0Lin (x - c))]
      ring
    have h1t : ∀ (P u w : ℂ), ‖P‖ = 1 → ‖P * (u + w + u * w)‖ ≤ ‖u‖ + ‖w‖ + ‖u‖ * ‖w‖ :=
      fun P u w hP => by
        rw [norm_mul, hP, one_mul]
        calc ‖u + w + u * w‖ ≤ ‖u + w‖ + ‖u * w‖ := norm_add_le _ _
          _ ≤ (‖u‖ + ‖w‖) + ‖u‖ * ‖w‖ := by
              rw [norm_mul]; exact add_le_add (norm_add_le _ _) le_rfl
    have hW4 := hW_prod_norm y
    have hdiff_le : ‖v₁o x * v₂o x - (W_neg y - W_neg ry) * (W_pos y - W_pos ry)‖ ≤
        (‖a1‖ + ‖b1‖) * 2 + (‖a2‖ + ‖b2‖) * 2 + (‖a1‖ + ‖b1‖) * (‖a2‖ + ‖b2‖) := by
      rw [hfac]
      have t1 := h1t _ a1 a2 hW4.1
      have t2 := h1t _ a1 b2 hW4.2.2.2
      have t3 := h1t _ b1 a2 hW4.2.2.1
      have t4 := h1t _ b1 b2 hW4.2.1
      have htri1 := norm_add_le ((W_neg y * W_pos y) * (a1 + a2 + a1 * a2) -
        (W_neg y * W_pos ry) * (a1 + b2 + a1 * b2) -
        (W_neg ry * W_pos y) * (b1 + a2 + b1 * a2)) ((W_neg ry * W_pos ry) * (b1 + b2 + b1 * b2))
      have htri2 := norm_sub_le ((W_neg y * W_pos y) * (a1 + a2 + a1 * a2) -
        (W_neg y * W_pos ry) * (a1 + b2 + a1 * b2)) ((W_neg ry * W_pos y) * (b1 + a2 + b1 * a2))
      have htri3 := norm_sub_le ((W_neg y * W_pos y) * (a1 + a2 + a1 * a2))
        ((W_neg y * W_pos ry) * (a1 + b2 + a1 * b2))
      nlinarith
    have hrew : (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁o x * v₂o x -
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (W_neg y - W_neg ry) * (W_pos y - W_pos ry) =
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (v₁o x * v₂o x - (W_neg y - W_neg ry) * (W_pos y - W_pos ry)) := by ring
    rw [hrew, norm_mul]
    exact mul_le_mul hq2M hdiff_le (norm_nonneg _) (by positivity)
  have hcs : ∀ {f g : R3 → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      ∫ x in boxSetND b3 L, f x * g x ≤
        Real.sqrt (∫ x in boxSetND b3 L, f x ^ 2) * Real.sqrt (∫ x in boxSetND b3 L, g x ^ 2) :=
    fun {f g} hf hg hf0 hg0 => by
      have h1 := sq_integral_mul_le_boxSetND b3 L hf hg
      have hnn : 0 ≤ ∫ x in boxSetND b3 L, f x * g x :=
        setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => mul_nonneg (hf0 x) (hg0 x)
      have hsq := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq hnn, Real.sqrt_mul
        (setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => sq_nonneg _)] at hsq
      exact hsq
  have hvol1 : ∫ _x in boxSetND b3 L, (1 : ℝ) ^ 2 = L ^ 3 := by
    rw [show (fun _x : R3 => (1 : ℝ) ^ 2) = fun _x => (1 : ℝ) by ext; norm_num,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real, volume_boxSetND_b3 hL,
      ENNReal.toReal_ofReal (by positivity)]
  have hL2_sh1 : ∫ x in boxSetND b3 L, f1 x ^ 2 ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2 :=
    (setIntegral_shift_le_3L hL (hψ₁.continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hrem₁
  have hL2_rf1 : ∫ x in boxSetND b3 L, g1r x ^ 2 ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2 :=
    (setIntegral_reflect_shift_le_3L hL (hψ₁.continuous.norm.pow 2)
      (fun _ => sq_nonneg _)).trans hrem₁
  have hL2_sh2 : ∫ x in boxSetND b3 L, f2 x ^ 2 ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2 :=
    (setIntegral_shift_le_3L hL (hψ₂.continuous.norm.pow 2) (fun _ => sq_nonneg _)).trans hrem₂
  have hL2_rf2 : ∫ x in boxSetND b3 L, g2r x ^ 2 ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2 :=
    (setIntegral_reflect_shift_le_3L hL (hψ₂.continuous.norm.pow 2)
      (fun _ => sq_nonneg _)).trans hrem₂
  have hsqrt_rem : Real.sqrt ((4 * L_ext) ^ 3 * ρ_rem ^ 2) =
      Real.sqrt ((4 * L_ext) ^ 3) * ρ_rem := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ_nn]
  have hL1_le : ∀ {f : R3 → ℝ}, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x in boxSetND b3 L, f x ^ 2 ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2) →
      ∫ x in boxSetND b3 L, f x ≤ Real.sqrt (L ^ 3) * Real.sqrt ((4 * L_ext) ^ 3) * ρ_rem := by
    intro f hf hf0 hf2
    have h := hcs continuous_const hf (fun _ => zero_le_one) hf0
    simp only [one_mul] at h; rw [hvol1] at h
    have hs := (Real.sqrt_le_sqrt hf2).trans_eq hsqrt_rem
    exact (h.trans (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _))).trans_eq (by ring)
  have hprod_le : ∀ {f g : R3 → ℝ}, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∫ x in boxSetND b3 L, f x ^ 2 ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2) →
      (∫ x in boxSetND b3 L, g x ^ 2 ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2) →
      ∫ x in boxSetND b3 L, f x * g x ≤ (4 * L_ext) ^ 3 * ρ_rem ^ 2 := by
    intro f g hf hg hf0 hg0 hf2 hg2
    have h := hcs hf hg hf0 hg0
    calc _ ≤ Real.sqrt ((4 * L_ext) ^ 3 * ρ_rem ^ 2) * Real.sqrt ((4 * L_ext) ^ 3 * ρ_rem ^ 2) :=
        h.trans (mul_le_mul (Real.sqrt_le_sqrt hf2) (Real.sqrt_le_sqrt hg2)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (4 * L_ext) ^ 3 * ρ_rem ^ 2 := Real.mul_self_sqrt (by positivity)
  have hf1_c : Continuous f1 := (hψ₁.continuous.comp (continuous_id.sub continuous_const)).norm
  have hg1_c : Continuous g1r :=
    (hψ₁.continuous.comp (reflect0Lin.continuous.comp (continuous_id.sub continuous_const))).norm
  have hf2_c : Continuous f2 := (hψ₂.continuous.comp (continuous_id.sub continuous_const)).norm
  have hg2_c : Continuous g2r :=
    (hψ₂.continuous.comp (reflect0Lin.continuous.comp (continuous_id.sub continuous_const))).norm
  have h1a := hL1_le hf1_c (fun _ => norm_nonneg _) hL2_sh1
  have h1b := hL1_le hg1_c (fun _ => norm_nonneg _) hL2_rf1
  have h2a := hL1_le hf2_c (fun _ => norm_nonneg _) hL2_sh2
  have h2b := hL1_le hg2_c (fun _ => norm_nonneg _) hL2_rf2
  have hp1 := hprod_le hf1_c hf2_c (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hL2_sh1 hL2_sh2
  have hp2 := hprod_le hf1_c hg2_c (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hL2_sh1 hL2_rf2
  have hp3 := hprod_le hg1_c hf2_c (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hL2_rf1 hL2_sh2
  have hp4 := hprod_le hg1_c hg2_c (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hL2_rf1 hL2_rf2
  have hi_rhs : IntegrableOn (fun x => 2 * M * ((f1 x + g1r x) * 2 + (f2 x + g2r x) * 2 +
      (f1 x + g1r x) * (f2 x + g2r x))) (boxSetND b3 L) volume :=
    integrableOn_box3_R (continuous_const.mul ((((hf1_c.add hg1_c).mul continuous_const).add
      ((hf2_c.add hg2_c).mul continuous_const)).add ((hf1_c.add hg1_c).mul (hf2_c.add hg2_c))))
  have hsum_int : ∫ x in boxSetND b3 L,
      ((f1 x + g1r x) * 2 + (f2 x + g2r x) * 2 + (f1 x + g1r x) * (f2 x + g2r x)) =
      2 * (∫ x in boxSetND b3 L, f1 x) + 2 * (∫ x in boxSetND b3 L, g1r x) +
      2 * (∫ x in boxSetND b3 L, f2 x) + 2 * (∫ x in boxSetND b3 L, g2r x) +
      (∫ x in boxSetND b3 L, f1 x * f2 x) + (∫ x in boxSetND b3 L, f1 x * g2r x) +
      (∫ x in boxSetND b3 L, g1r x * f2 x) + (∫ x in boxSetND b3 L, g1r x * g2r x) := by
    have hif1 : IntegrableOn (fun x => 2 * f1 x) (boxSetND b3 L) volume :=
      (integrableOn_box3_R (L := L) hf1_c).const_mul 2
    have hig1 : IntegrableOn (fun x => 2 * g1r x) (boxSetND b3 L) volume :=
      (integrableOn_box3_R (L := L) hg1_c).const_mul 2
    have hif2 : IntegrableOn (fun x => 2 * f2 x) (boxSetND b3 L) volume :=
      (integrableOn_box3_R (L := L) hf2_c).const_mul 2
    have hig2 : IntegrableOn (fun x => 2 * g2r x) (boxSetND b3 L) volume :=
      (integrableOn_box3_R (L := L) hg2_c).const_mul 2
    have hip1 : IntegrableOn (fun x => f1 x * f2 x) (boxSetND b3 L) volume :=
      integrableOn_box3_R (L := L) (hf1_c.mul hf2_c)
    have hip2 : IntegrableOn (fun x => f1 x * g2r x) (boxSetND b3 L) volume :=
      integrableOn_box3_R (L := L) (hf1_c.mul hg2_c)
    have hip3 : IntegrableOn (fun x => g1r x * f2 x) (boxSetND b3 L) volume :=
      integrableOn_box3_R (L := L) (hg1_c.mul hf2_c)
    have hip4 : IntegrableOn (fun x => g1r x * g2r x) (boxSetND b3 L) volume :=
      integrableOn_box3_R (L := L) (hg1_c.mul hg2_c)
    have hs2 : IntegrableOn (fun x => 2 * f1 x + 2 * g1r x) (boxSetND b3 L) volume :=
      hif1.add hig1
    have hs3 : IntegrableOn (fun x => (2 * f1 x + 2 * g1r x) + 2 * f2 x)
        (boxSetND b3 L) volume := hs2.add hif2
    have hs4 : IntegrableOn (fun x => ((2 * f1 x + 2 * g1r x) + 2 * f2 x) + 2 * g2r x)
        (boxSetND b3 L) volume := hs3.add hig2
    have hs5 : IntegrableOn
        (fun x => (((2 * f1 x + 2 * g1r x) + 2 * f2 x) + 2 * g2r x) + f1 x * f2 x)
        (boxSetND b3 L) volume := hs4.add hip1
    have hs6 : IntegrableOn
        (fun x => ((((2 * f1 x + 2 * g1r x) + 2 * f2 x) + 2 * g2r x) + f1 x * f2 x) +
          f1 x * g2r x) (boxSetND b3 L) volume := hs5.add hip2
    have hs7 : IntegrableOn
        (fun x => (((((2 * f1 x + 2 * g1r x) + 2 * f2 x) + 2 * g2r x) + f1 x * f2 x) +
          f1 x * g2r x) + g1r x * f2 x) (boxSetND b3 L) volume := hs6.add hip3
    have heq : (fun x => (f1 x + g1r x) * 2 + (f2 x + g2r x) * 2 +
        (f1 x + g1r x) * (f2 x + g2r x)) =
        fun x => (((((((2 * f1 x + 2 * g1r x) + 2 * f2 x) + 2 * g2r x) +
          f1 x * f2 x) + f1 x * g2r x) + g1r x * f2 x) + g1r x * g2r x) := funext fun x => by ring
    rw [heq, integral_add hs7 hip4, integral_add hs6 hip3, integral_add hs5 hip2,
      integral_add hs4 hip1, integral_add hs3 hig2, integral_add hs2 hif2, integral_add hif1 hig1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  calc ‖∫ x in boxSetND b3 L, _‖
      ≤ ∫ x in boxSetND b3 L, ‖(liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          v₁o x * v₂o x -
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
            (W_neg (x - c) - W_neg (reflect0Lin (x - c))) *
            (W_pos (x - c) - W_pos (reflect0Lin (x - c)))‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in boxSetND b3 L, 2 * M * ((f1 x + g1r x) * 2 + (f2 x + g2r x) * 2 +
          (f1 x + g1r x) * (f2 x + g2r x)) :=
        setIntegral_mono_on (hi_cgo.sub hi_main).norm hi_rhs (measurableSet_boxSetND b3 L) hpt
    _ = 2 * M * ∫ x in boxSetND b3 L, ((f1 x + g1r x) * 2 + (f2 x + g2r x) * 2 +
          (f1 x + g1r x) * (f2 x + g2r x)) := integral_const_mul _ _
    _ ≤ 8 * M * (2 * Real.sqrt (L ^ 3) * Real.sqrt ((4 * L_ext) ^ 3) * ρ_rem +
          (4 * L_ext) ^ 3 * ρ_rem ^ 2) := by
        rw [hsum_int]
        nlinarith [h1a, h1b, h2a, h2b, hp1, hp2, hp3, hp4]

/-- Private Helper 6: Exact assembly of the two diagonal integrals over `Q_L - c` into the full
`ℝ³` Fourier integral of `Δqs`. -/
private lemma isakov_diag_sum_eq_full {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hcol₁ : HasAccessibleFacesCollar L δ γ₁) (hcol₂ : HasAccessibleFacesCollar L δ γ₂)
    (hnd₁ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₁ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (hnd₂ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₂ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (ζ : R3) :
    let c : R3 := (L / 2) • b3 0
    let S_box : Set R3 := (fun x : R3 => x - c) '' boxSetND b3 L
    let Δqs : R3 → ℂ := fun y =>
      liouvillePotentialReal (shiftedEven0 L γ₁) y - liouvillePotentialReal (shiftedEven0 L γ₂) y
    (∫ y in S_box, Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ))) +
      (∫ y in S_box, Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ))) =
      ∫ y : R3, Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ)) := by
  set c : R3 := (L / 2) • b3 0
  set R_ext : ℝ := 5 * L / 4
  let X_ext : Set R3 := Metric.closedBall (0 : R3) R_ext
  have hX_ext : MeasurableSet X_ext := Metric.isClosed_closedBall.measurableSet
  let S_box : Set R3 := (fun x : R3 => x - c) '' boxSetND b3 L
  have hS_box_meas : MeasurableSet S_box :=
    (measurableEmbedding_subRight c).measurableSet_image.mpr (measurableSet_boxSetND b3 L)
  let γ₁s := shiftedEven0 L γ₁
  let γ₂s := shiftedEven0 L γ₂
  let Δqs : R3 → ℂ := fun y => liouvillePotentialReal γ₁s y - liouvillePotentialReal γ₂s y
  have hsupp₁ : tsupport (fun y => γ₁s y - 1) ⊆ X_ext := tsupport_shiftedEven0_subset hL hδ hcol₁
  have hsupp₂ : tsupport (fun y => γ₂s y - 1) ⊆ X_ext := tsupport_shiftedEven0_subset hL hδ hcol₂
  have hΔqs_cont : Continuous Δqs :=
    (continuous_liouvillePotentialReal (contDiff_shiftedEven0 hγ₁ hnd₁)
      (shiftedEven0_pos hγ₁pos)).sub
    (continuous_liouvillePotentialReal (contDiff_shiftedEven0 hγ₂ hnd₂) (shiftedEven0_pos hγ₂pos))
  let F_full : R3 → ℂ := fun y => Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ))
  have hF_cont : Continuous F_full := hΔqs_cont.mul (Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id))))
  have hF_supp : ∀ y : R3, y ∉ X_ext → F_full y = 0 := fun y hy => by
    dsimp only [F_full, Δqs]
    rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hy (hsupp₁ h),
      liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hy (hsupp₂ h), sub_self, zero_mul]
  have hF_int : Integrable F_full volume := by
    have hind : F_full = X_ext.indicator F_full := funext fun y => by
      by_cases hy : y ∈ X_ext
      · simp [hy]
      · simp [hy, hF_supp y hy]
    rw [hind]
    exact (hF_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R3) R_ext)).integrable_indicator hX_ext
  have hΔqs_zero_neg : ∀ y : R3, y 0 < 0 → y ∉ S_box → Δqs y = 0 := by
    intro y hy0 hny
    have hbox_mem : y ∈ S_box ↔ (-L < y 0 ∧ y 0 ≤ 0) ∧
        (-L / 2 < y 1 ∧ y 1 ≤ L / 2) ∧ (-L / 2 < y 2 ∧ y 2 ≤ L / 2) := by
      constructor
      · rintro ⟨x, hx, rfl⟩
        have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
        simp only [show ∀ j : Fin 3, ⟪b3 j, x⟫ = x j from fun j => by
          simp [b3, EuclideanSpace.inner_single_left]] at h0 h1 h2
        have hs0 : (x - c) 0 = x 0 - L / 2 := by
          dsimp only [c]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        have hs1 : (x - c) 1 = x 1 := by
          dsimp only [c]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        have hs2 : (x - c) 2 = x 2 := by
          dsimp only [c]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        rw [hs0, hs1, hs2]
        exact ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, h1, h2⟩
      · rintro ⟨⟨ha0, hb0⟩, ⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩
        refine ⟨y + c, ?_, add_sub_cancel_right y c⟩
        intro j
        rw [show ⟪b3 j, y + c⟫ = (y + c) j by simp [b3, EuclideanSpace.inner_single_left]]
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · have : (y + c) 0 = y 0 + L / 2 := by
            dsimp only [c]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
          rw [this]; exact ⟨by linarith, by linarith⟩
        · have : (y + c) 1 = y 1 := by
            dsimp only [c]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
          rw [this]; exact ⟨ha1, hb1⟩
        · have : (y + c) 2 = y 2 := by
            dsimp only [c]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
          rw [this]; exact ⟨ha2, hb2⟩
    have hor : y 0 ≤ -L ∨ L / 2 ≤ |y 1| ∨ L / 2 ≤ |y 2| := by
      rw [hbox_mem] at hny
      by_cases h0 : y 0 ≤ -L
      · exact Or.inl h0
      · push Not at h0
        by_cases h1 : L / 2 ≤ |y 1|
        · exact Or.inr (Or.inl h1)
        · push Not at h1
          by_cases h2 : L / 2 ≤ |y 2|
          · exact Or.inr (Or.inr h2)
          · push Not at h2
            exfalso; apply hny
            exact ⟨⟨h0, hy0.le⟩, ⟨by linarith [(abs_lt.mp h1).1], (abs_lt.mp h1).2.le⟩,
              ⟨by linarith [(abs_lt.mp h2).1], (abs_lt.mp h2).2.le⟩⟩
    have hopen_van : ∀ {γ : R3 → ℝ}, HasAccessibleFacesCollar L δ γ →
        y ∉ tsupport (fun z => shiftedEven0 L γ z - 1) := fun {γ} hcol => by
      have hc0 : Continuous (fun z : R3 => z 0) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      have hc1 : Continuous (fun z : R3 => |z 1|) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs
      have hc2 : Continuous (fun z : R3 => |z 2|) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs
      let U : Set R3 := {z : R3 | z 0 < 0} ∩
        ({z : R3 | z 0 < -L + δ} ∪ {z : R3 | L / 2 - δ < |z 1|} ∪
          {z : R3 | L / 2 - δ < |z 2|})
      have hU_open : IsOpen U :=
        (isOpen_lt hc0 continuous_const).inter
          (((isOpen_lt hc0 continuous_const).union (isOpen_lt continuous_const hc1)).union
            (isOpen_lt continuous_const hc2))
      have hyU : y ∈ U := by
        refine ⟨hy0, ?_⟩
        rcases hor with h | h | h
        · exact Or.inl (Or.inl (show y 0 < -L + δ by linarith))
        · exact Or.inl (Or.inr (show L / 2 - δ < |y 1| by linarith))
        · exact Or.inr (show L / 2 - δ < |y 2| by linarith)
      rw [notMem_tsupport_iff_eventuallyEq]
      refine Filter.eventually_of_mem (hU_open.mem_nhds hyU) fun z ⟨hz0, hzc⟩ => ?_
      have hz0' : z 0 < 0 := hz0
      have hsh_eq : shiftedEven0 L γ z = 1 := by
        unfold shiftedEven0
        have hz_p0 : (c + z) 0 = L / 2 + z 0 := by
          dsimp only [c]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        have hz_p1 : (c + z) 1 = z 1 := by
          dsimp only [c]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        have hz_p2 : (c + z) 2 = z 2 := by
          dsimp only [c]; rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        rw [evenReflect0_of_le (by rw [hz_p0]; linarith)]
        refine hcol _ (by rw [hz_p0]; linarith) ?_
        rcases hzc with (h | h) | h
        · left; have h' : z 0 < -L + δ := h; rw [hz_p0]; linarith
        · right; left; have h' : L / 2 - δ < |z 1| := h; rw [hz_p1]; linarith
        · right; right; have h' : L / 2 - δ < |z 2| := h; rw [hz_p2]; linarith
      dsimp only; rw [hsh_eq, sub_self]; rfl
    dsimp only [Δqs]
    rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport (hopen_van hcol₁),
      liouvillePotentialReal_eq_zero_of_notMem_tsupport (hopen_van hcol₂), sub_self]
  let S_neg : Set R3 := {y : R3 | y 0 < 0}
  let S_pos : Set R3 := {y : R3 | 0 < y 0}
  have hc0 : Continuous (fun y : R3 => y 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  have hSneg_meas : MeasurableSet S_neg := (isOpen_lt hc0 continuous_const).measurableSet
  have hSpos_meas : MeasurableSet S_pos := (isOpen_lt continuous_const hc0).measurableSet
  have hSbox_sub_le : S_box ⊆ {y : R3 | y 0 ≤ 0} := by
    rintro _ ⟨x, hx, rfl⟩
    have h0 := hx 0
    rw [show ⟪b3 0, x⟫ = x 0 by simp [b3, EuclideanSpace.inner_single_left]] at h0
    change (x - c) 0 ≤ 0
    dsimp only [c]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
    linarith [h0.2]
  have hae_ne : ∀ᵐ y : R3 ∂volume, y 0 ≠ 0 := by
    rw [ae_iff]
    have heq : {y : R3 | ¬ y 0 ≠ 0} = {y : R3 | y 0 = 0} := by ext y; simp
    rw [heq]; exact volume_hyperplane_zero
  have hterm1 : ∫ y in S_box, F_full y = ∫ y in S_neg, F_full y := by
    rw [← integral_indicator hS_box_meas, ← integral_indicator hSneg_meas]
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with y hy0
    by_cases hyb : y ∈ S_box
    · have hyl : y 0 < 0 := lt_of_le_of_ne (hSbox_sub_le hyb) hy0
      simp [hyb, S_neg, hyl]
    · by_cases hyn : y ∈ S_neg
      · simp only [Set.indicator_of_notMem hyb, Set.indicator_of_mem hyn]
        dsimp only [F_full]; rw [hΔqs_zero_neg y hyn hyb, zero_mul]
      · simp [hyb, hyn]
  have hterm2 : ∫ y in S_box, Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ)) =
      ∫ y in S_pos, F_full y := by
    have hcomp_eq : ∀ y : R3, Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ)) =
        F_full (reflect0Lin y) := fun y => by
      dsimp only [F_full, Δqs, γ₁s, γ₂s]
      rw [liouvillePotentialReal_shiftedEven0_even hγ₁ hγ₁pos hnd₁,
        liouvillePotentialReal_shiftedEven0_even hγ₂ hγ₂pos hnd₂]
    have hsame : ∫ y in S_box, Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ)) =
        ∫ y in S_neg, F_full (reflect0Lin y) := by
      simp_rw [hcomp_eq]
      rw [← integral_indicator hS_box_meas, ← integral_indicator hSneg_meas]
      refine integral_congr_ae ?_
      filter_upwards [hae_ne] with y hy0
      by_cases hyb : y ∈ S_box
      · have hyl : y 0 < 0 := lt_of_le_of_ne (hSbox_sub_le hyb) hy0
        simp [hyb, S_neg, hyl]
      · by_cases hyn : y ∈ S_neg
        · simp only [Set.indicator_of_notMem hyb, Set.indicator_of_mem hyn]
          rw [← hcomp_eq y, hΔqs_zero_neg y hyn hyb, zero_mul]
        · simp [hyb, hyn]
    rw [hsame]
    have himg : reflect0Lin '' S_neg = S_pos := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        change 0 < (reflect0Lin y) 0; rw [reflect0Lin_apply_0]; linarith [show y 0 < 0 from hy]
      · intro hz
        refine ⟨reflect0Lin z, ?_, reflect0Lin_involutive z⟩
        change (reflect0Lin z) 0 < 0; rw [reflect0Lin_apply_0]; linarith [show 0 < z 0 from hz]
    rw [← himg, (measurePreserving_iso3D reflect0Lin).setIntegral_image_emb
      reflect0Lin.toHomeomorph.measurableEmbedding F_full S_neg]
  change (∫ y in S_box, F_full y) + _ = _
  rw [hterm1, hterm2]
  have hdisj : Disjoint S_neg S_pos := Set.disjoint_left.mpr fun y h1 h2 => by
    change y 0 < 0 at h1; change 0 < y 0 at h2; linarith
  rw [← setIntegral_union hdisj hSpos_meas hF_int.integrableOn hF_int.integrableOn]
  conv_rhs => rw [← setIntegral_univ (f := F_full)]
  refine setIntegral_congr_set ?_
  rw [ae_eq_set]
  have h1 : (S_neg ∪ S_pos) \ Set.univ = ∅ := Set.sdiff_univ _
  have h2 : Set.univ \ (S_neg ∪ S_pos) = {y : R3 | y 0 = 0} := by
    ext y; simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or, S_neg, S_pos,
      Set.mem_ofPred_eq, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => ⟨h.ge, h.le⟩⟩
  rw [h1, h2, measure_empty, volume_hyperplane_zero]
  exact ⟨rfl, rfl⟩

/-- **Core Isakov Fourier-Slice Theorem:**
From local partial-data DtN equality on `Γ × Γ`, zero normal derivative on `Γ₀`, and accessible-face
collar equality, for every `ζ ∈ ℝ³` with `(ζ 1)² + (ζ 2)² ≠ 0`, the full 3D Fourier transform of
`liouvillePotentialReal (shiftedEven0 L γ₁) - liouvillePotentialReal (shiftedEven0 L γ₂)` vanishes
at `ζ`! -/
theorem isakov_fourier_slice_zero_of_perp {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasAccessibleFacesCollar L δ γ₁) (hcol₂ : HasAccessibleFacesCollar L δ γ₂)
    (hnd₁ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₁ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (hnd₂ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₂ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (hdtn : HasEqualWeakH1IsakovFaceDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂)
    {ζ : R3} (hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0) :
    ∫ y : R3, (liouvillePotentialReal (shiftedEven0 L γ₁) y -
      liouvillePotentialReal (shiftedEven0 L γ₂) y) *
        Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ)) = 0 := by
  have hC_pos : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set c : R3 := (L / 2) • b3 0
  set L_ext : ℝ := 3 * L
  set R_ext : ℝ := 5 * L / 4
  have hR_ext : 0 < R_ext := by positivity
  have hRL_ext : 2 * R_ext < L_ext := by dsimp only [R_ext, L_ext]; linarith
  let X_ext : Set R3 := Metric.closedBall (0 : R3) R_ext
  have hX_ext : MeasurableSet X_ext := Metric.isClosed_closedBall.measurableSet
  let γ₁s : R3 → ℝ := shiftedEven0 L γ₁
  let γ₂s : R3 → ℝ := shiftedEven0 L γ₂
  have hγ₁s_cd := contDiff_shiftedEven0 hγ₁ hnd₁
  have hγ₂s_cd := contDiff_shiftedEven0 hγ₂ hnd₂
  have hγ₁s_pos := shiftedEven0_pos (L := L) hγ₁pos
  have hγ₂s_pos := shiftedEven0_pos (L := L) hγ₂pos
  have hsupp₁ : tsupport (fun y => γ₁s y - 1) ⊆ X_ext := tsupport_shiftedEven0_subset hL hδ hcol₁
  have hsupp₂ : tsupport (fun y => γ₂s y - 1) ⊆ X_ext := tsupport_shiftedEven0_subset hL hδ hcol₂
  have hq₁s_cont := continuous_liouvillePotentialReal hγ₁s_cd hγ₁s_pos
  have hq₂s_cont := continuous_liouvillePotentialReal hγ₂s_cd hγ₂s_pos
  have hq₁_cont := continuous_liouvillePotentialReal hγ₁ hγ₁pos
  have hq₂_cont := continuous_liouvillePotentialReal hγ₂ hγ₂pos
  obtain ⟨Mq1, hMq1⟩ := (isCompact_closedBall (0 : R3) R_ext).exists_bound_of_continuousOn
    hq₁s_cont.continuousOn
  obtain ⟨Mq2, hMq2⟩ := (isCompact_closedBall (0 : R3) R_ext).exists_bound_of_continuousOn
    hq₂s_cont.continuousOn
  set M : ℝ := max (max Mq1 Mq2) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq₁s_le : ∀ y, ‖liouvillePotentialReal γ₁s y‖ ≤ M := fun y => by
    by_cases hy : y ∈ X_ext
    · exact (hMq1 y hy).trans ((le_max_left _ _).trans (le_max_left _ _))
    · rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hy (hsupp₁ h), norm_zero]
      exact hM_pos.le
  have hq₂s_le : ∀ y, ‖liouvillePotentialReal γ₂s y‖ ≤ M := fun y => by
    by_cases hy : y ∈ X_ext
    · exact (hMq2 y hy).trans ((le_max_right _ _).trans (le_max_left _ _))
    · rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hy (hsupp₂ h), norm_zero]
      exact hM_pos.le
  have hgrad_bd : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ →
      ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ x (b3 j)| ≤ M1 := by
    intro γ hγ
    have hcont : Continuous (fun x => ∑ j : Fin 3, |fderiv ℝ γ x (b3 j)|) :=
      continuous_finsetSum_isakov _ fun j _ =>
        ((ContinuousLinearMap.apply ℝ ℝ (b3 j)).continuous.comp
          (hγ.continuous_fderiv (by norm_num))).abs
    obtain ⟨B, hB⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max B 0, le_max_right _ _, fun x hx j => ?_⟩
    have h1 : |fderiv ℝ γ x (b3 j)| ≤ ∑ k : Fin 3, |fderiv ℝ γ x (b3 k)| :=
      Finset.single_le_sum (f := fun k : Fin 3 => |fderiv ℝ γ x (b3 k)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := hB x (boxSetND_subset_closedBox3 L hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)] at h2
    exact h1.trans (h2.trans (le_max_left _ _))
  obtain ⟨M1a, hM1a, hg1_bd⟩ := hgrad_bd hγ₁
  obtain ⟨M1b, _, hg2_bd⟩ := hgrad_bd hγ₂
  set M₁ : ℝ := max M1a M1b
  have hζ : ζ ≠ 0 := zeta_ne_zero_of_perp hperp
  set ω := isakovOmega ζ
  have hω : ‖ω‖ = 1 := norm_isakovOmega hperp
  have horth : ⟪ω, ζ⟫ = 0 := inner_isakovOmega_zeta ζ
  set e10 : ℝ := (rotBasis3D hζ hω horth 1) 0
  have he10_pos : 0 < e10 := by
    dsimp only [e10]; rw [rotBasis3D_isakov_e1_zero hperp]
    exact div_pos (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hperp.symm))
      (norm_pos_iff.mpr hζ)
  let S_box : Set R3 := (fun x : R3 => x - c) '' boxSetND b3 L
  let Δqs : R3 → ℂ := fun y => liouvillePotentialReal γ₁s y - liouvillePotentialReal γ₂s y
  have hΔqs_cont : Continuous Δqs := hq₁s_cont.sub hq₂s_cont
  -- Step A: For every s > 2 * L_ext * M / π, bound I_main(s) by O(ρ_rem(s))!
  have hI_main_bound : ∀ s : ℝ, 0 < s → 2 * L_ext * M / Real.pi < s →
      let ρ_rem := 2 * L_ext * M / (Real.pi * s - 2 * L_ext * M)
      ‖∫ y in S_box, Δqs y *
          (rotPlaneWave3D hζ hω horth s (-1) y -
            rotPlaneWave3D hζ hω horth s (-1) (reflect0Lin y)) *
          (rotPlaneWave3D hζ hω horth s 1 y -
            rotPlaneWave3D hζ hω horth s 1 (reflect0Lin y))‖ ≤
        8 * M * (2 * Real.sqrt (L ^ 3) * Real.sqrt ((4 * L_ext) ^ 3) * ρ_rem +
          (4 * L_ext) ^ 3 * ρ_rem ^ 2) := by
    intro s hs hs_big
    dsimp only
    set ρ_rem := 2 * L_ext * M / (Real.pi * s - 2 * L_ext * M)
    have hden_pos : 0 < Real.pi * s - 2 * L_ext * M := by
      have h1 := (div_lt_iff₀ Real.pi_pos).mp hs_big; linarith
    have hρ_nn : 0 ≤ ρ_rem := by positivity
    set β := cgoBetaND (‖ζ‖ • b3 0) s
    set G_mult := max (6 * L_ext / Real.pi) (1 / β)
    set E_β := Real.exp (2 * L_ext * β)
    set B_ψ := (4 * L_ext) ^ 3 * ρ_rem ^ 2
    set B_dψ := (4 * L_ext) ^ 3 * G_mult ^ 2 * (M * (1 + ρ_rem)) ^ 2
    set B_vL2 := 8 * E_β ^ 2 * (L ^ 3 + B_ψ)
    set B_dvL2 := 16 * E_β ^ 2 * (4 * β ^ 2 * (L ^ 3 + B_ψ) + B_dψ)
    set H1_bd := (2 / c_min) * B_dvL2 + (3 * M₁ ^ 2 / (2 * c_min ^ 3)) * B_vL2
    set κ := L ^ 2 / (12 * c_min ^ 2)
    have hκ_pos : 0 < κ := by positivity
    set K_err := 8 * C_max * Real.sqrt (κ * C_max * H1_bd) + 1
    have hK_err_pos : 0 < K_err := by positivity
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε := (η / K_err) ^ 2
    have hε : 0 < ε := pow_pos (div_pos hη hK_err_pos) 2
    obtain ⟨v₁, ψ₁, hv₁_cd, hψ₁_cd, hv₁_eq, hres₁, hrem₁, hdψ₁⟩ :=
      rotated_cgo_H1_signed_exists_3D hX_ext hR_ext Set.Subset.rfl hRL_ext hM_pos.le
        hγ₁s_cd hγ₁s_pos hsupp₁ hq₁s_le hζ hω horth hs hs_big (-1) (by norm_num) hε
    obtain ⟨v₂, ψ₂, hv₂_cd, hψ₂_cd, hv₂_eq, hres₂, hrem₂, hdψ₂⟩ :=
      rotated_cgo_H1_signed_exists_3D hX_ext hR_ext Set.Subset.rfl hRL_ext hM_pos.le
        hγ₂s_cd hγ₂s_pos hsupp₂ hq₂s_le hζ hω horth hs hs_big 1 (by norm_num) hε
    let v₁o : R3 → ℂ := fun x => v₁ (x - c) - v₁ (reflect0Lin (x - c))
    let v₂o : R3 → ℂ := fun x => v₂ (x - c) - v₂ (reflect0Lin (x - c))
    let u₁o : R3 → ℂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁o x
    let u₂o : R3 → ℂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₂o x
    let w₁o : R3 → ℂ := fun x => (realCondSqrt γ₂ x)⁻¹ * v₁o x
    let w₂o : R3 → ℂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₂o x
    have hsh_cd : ContDiff ℝ 2 (fun x : R3 => x - c) := contDiff_id.sub contDiff_const
    have hrf_cd : ContDiff ℝ 2 (fun x : R3 => reflect0Lin (x - c)) :=
      reflect0Lin.toContinuousLinearMap.contDiff.comp hsh_cd
    have hv₁o_cd : ContDiff ℝ 2 v₁o := (hv₁_cd.comp hsh_cd).sub (hv₁_cd.comp hrf_cd)
    have hv₂o_cd : ContDiff ℝ 2 v₂o := (hv₂_cd.comp hsh_cd).sub (hv₂_cd.comp hrf_cd)
    have hsinv_cd : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
        ContDiff ℝ 2 (fun z => (realCondSqrt γ z)⁻¹) := fun hγ hp => by
      rw [contDiff_iff_contDiffAt]; intro z
      exact (contDiffAt_inv ℝ (realCondSqrt_ne_zero hp z)).comp z
        (contDiff_realCondSqrt hγ hp).contDiffAt
    have hu₁o_cd : ContDiff ℝ 2 u₁o := (hsinv_cd hγ₁ hγ₁pos).mul hv₁o_cd
    have hu₂o_cd : ContDiff ℝ 2 u₂o := (hsinv_cd hγ₂ hγ₂pos).mul hv₂o_cd
    have hw₁o_cd : ContDiff ℝ 2 w₁o := (hsinv_cd hγ₂ hγ₂pos).mul hv₁o_cd
    have hw₂o_cd : ContDiff ℝ 2 w₂o := (hsinv_cd hγ₁ hγ₁pos).mul hv₂o_cd
    have hvo_van0 : ∀ (v : R3 → ℂ) (x : R3), x 0 = L / 2 →
        v (x - c) - v (reflect0Lin (x - c)) = 0 := fun v x hx0 => by
      have h0 : (x - c) 0 = 0 := by
        dsimp only [c]; rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply, hx0]; simp
      rw [reflect0Lin_eq_self_of_zero h0, sub_self]
    have hu₁o_van : ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
        u₁o (boxPoint b3 0 (L / 2) y) = 0 := fun y _ => by
      dsimp only [u₁o, v₁o]; rw [hvo_van0 v₁ _ (boxPoint_0_apply (L / 2) y).1, mul_zero]
    have hu₂o_van : ∀ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
        u₂o (boxPoint b3 0 (L / 2) y) = 0 := fun y _ => by
      dsimp only [u₂o, v₂o]; rw [hvo_van0 v₂ _ (boxPoint_0_apply (L / 2) y).1, mul_zero]
    set g1 := embH1C L hL u₁o (hu₁o_cd.of_le (by norm_num))
    set g2 := embH1C L hL u₂o (hu₂o_cd.of_le (by norm_num))
    set W1 := embH1C L hL w₁o (hw₁o_cd.of_le (by norm_num))
    set W2 := embH1C L hL w₂o (hw₂o_cd.of_le (by norm_num))
    set U1 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) g1
    set U2 := weakAnisoDirichletLiftC hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) g2
    have hdtn_eq := weakIsoDtNPairingC_eq_of_isakovFaceDtN hL hc_min hγ₁.continuous hγ₂.continuous
      hbnd₁ hbnd₂ hdtn hu₁o_cd hu₂o_cd hu₁o_van hu₂o_van
    have hacc1 := isakov_acc_faces_eq_one hL hδ hcol₁
    have hacc2 := isakov_acc_faces_eq_one hL hδ hcol₂
    have hbdry_u2_w2 : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        u₂o (boxPoint b3 j (L / 2) y) = w₂o (boxPoint b3 j (L / 2) y) ∧
        u₂o (boxPoint b3 j (-L / 2) y) = w₂o (boxPoint b3 j (-L / 2) y) := fun j y hy => by
      refine ⟨?_, ?_⟩
      · by_cases hj : j = 0
        · subst hj; dsimp only [u₂o, w₂o, v₂o]
          rw [hvo_van0 v₂ _ (boxPoint_0_apply (L / 2) y).1, mul_zero, mul_zero]
        · dsimp only [u₂o, w₂o, realCondSqrt]; rw [(hacc1 j y hy).1 hj, (hacc2 j y hy).1 hj]
      · dsimp only [u₂o, w₂o, realCondSqrt]; rw [(hacc1 j y hy).2, (hacc2 j y hy).2]
    have hbdry_u1_w1 : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
        u₁o (boxPoint b3 j (L / 2) y) = w₁o (boxPoint b3 j (L / 2) y) ∧
        u₁o (boxPoint b3 j (-L / 2) y) = w₁o (boxPoint b3 j (-L / 2) y) := fun j y hy => by
      refine ⟨?_, ?_⟩
      · by_cases hj : j = 0
        · subst hj; dsimp only [u₁o, w₁o, v₁o]
          rw [hvo_van0 v₁ _ (boxPoint_0_apply (L / 2) y).1, mul_zero, mul_zero]
        · dsimp only [u₁o, w₁o, realCondSqrt]; rw [(hacc1 j y hy).1 hj, (hacc2 j y hy).1 hj]
      · dsimp only [u₁o, w₁o, realCondSqrt]; rw [(hacc1 j y hy).2, (hacc2 j y hy).2]
    have hpair1_eq : weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 =
        h1AnisoBilinC L (isoMat3 γ₁) U1 W2 := by
      have hmem_re : g2.1 - W2.1 ∈ H10Box3 L hL :=
        embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.reCLM.contDiff.comp hu₂o_cd)
          (Complex.reCLM.contDiff.comp hw₂o_cd) fun j y hy =>
          ⟨by simp only [Function.comp_apply, (hbdry_u2_w2 j y hy).1],
           by simp only [Function.comp_apply, (hbdry_u2_w2 j y hy).2]⟩
      have hmem_im : g2.2 - W2.2 ∈ H10Box3 L hL :=
        embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.imCLM.contDiff.comp hu₂o_cd)
          (Complex.imCLM.contDiff.comp hw₂o_cd) fun j y hy =>
          ⟨by simp only [Function.comp_apply, (hbdry_u2_w2 j y hy).1],
           by simp only [Function.comp_apply, (hbdry_u2_w2 j y hy).2]⟩
      have hsub0 : ∀ (a : H1Box3 L), (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ₁) a φ = 0) →
          ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
            h1AnisoBilin L (isoMat3 γ₁) a b₁ = h1AnisoBilin L (isoMat3 γ₁) a b₂ := by
        intro a ha b₁ b₂ hbm
        have h0 := ha (b₁ - b₂) hbm
        rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁)] at h0
        linarith
      have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) g1.1
      have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) g1.2
      unfold weakIsoDtNPairingC h1AnisoBilinC
      rw [hsub0 U1.1 hhar1 g2.1 W2.1 hmem_re, hsub0 U1.2 hhar2 g2.2 W2.2 hmem_im,
        hsub0 U1.1 hhar1 g2.2 W2.2 hmem_im, hsub0 U1.2 hhar2 g2.1 W2.1 hmem_re]
    have hpair2_eq : weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2 =
        h1AnisoBilinC L (isoMat3 γ₂) W1 U2 := by
      rw [weakIsoDtNPairingC_symm hL hc_min hγ₂.continuous hbnd₂ g1 g2]
      have hmem_re : g1.1 - W1.1 ∈ H10Box3 L hL :=
        embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.reCLM.contDiff.comp hu₁o_cd)
          (Complex.reCLM.contDiff.comp hw₁o_cd) fun j y hy =>
          ⟨by simp only [Function.comp_apply, (hbdry_u1_w1 j y hy).1],
           by simp only [Function.comp_apply, (hbdry_u1_w1 j y hy).2]⟩
      have hmem_im : g1.2 - W1.2 ∈ H10Box3 L hL :=
        embH1_sub_mem_H10Box3_of_sameBdryTrace hL (Complex.imCLM.contDiff.comp hu₁o_cd)
          (Complex.imCLM.contDiff.comp hw₁o_cd) fun j y hy =>
          ⟨by simp only [Function.comp_apply, (hbdry_u1_w1 j y hy).1],
           by simp only [Function.comp_apply, (hbdry_u1_w1 j y hy).2]⟩
      have hsub0 : ∀ (a : H1Box3 L), (∀ φ ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ₂) a φ = 0) →
          ∀ b₁ b₂ : H1Box3 L, b₁ - b₂ ∈ H10Box3 L hL →
            h1AnisoBilin L (isoMat3 γ₂) a b₁ = h1AnisoBilin L (isoMat3 γ₂) a b₂ := by
        intro a ha b₁ b₂ hbm
        have h0 := ha (b₁ - b₂) hbm
        rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂)] at h0
        linarith
      have hhar1 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) g2.1
      have hhar2 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) g2.2
      have hsym := fun a b => h1AnisoBilin_symm (L := L) (A := isoMat3 γ₂)
        (fun x => (isAnisoElliptic_isoMat3 hbnd₂ x).1) a b
      unfold weakIsoDtNPairingC h1AnisoBilinC
      rw [hsub0 U2.1 hhar1 g1.1 W1.1 hmem_re, hsub0 U2.2 hhar2 g1.2 W1.2 hmem_im,
        hsub0 U2.1 hhar1 g1.2 W1.2 hmem_im, hsub0 U2.2 hhar2 g1.1 W1.1 hmem_re,
        hsym U2.1 W1.1, hsym U2.2 W1.2, hsym U2.1 W1.2, hsym U2.2 W1.1]
      exact congrArg₂ (fun a b : ℝ => (a : ℂ) + Complex.I * (b : ℂ)) rfl (add_comm _ _)
    have hcl_diff : h1AnisoBilinC L (isoMat3 γ₁) g1 W2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2 =
        ∫ x in boxSetND b3 L,
          (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁o x * v₂o x := by
      rw [h1AnisoBilinC_embH1C hL (continuous_isoMat3 hγ₁.continuous) (hu₁o_cd.of_le (by norm_num))
          (hw₂o_cd.of_le (by norm_num)),
        h1AnisoBilinC_embH1C hL (continuous_isoMat3 hγ₂.continuous) (hw₁o_cd.of_le (by norm_num))
          (hu₂o_cd.of_le (by norm_num)),
        liouville_bilin_identity_C hL hγ₁ hγ₁pos
          (isakov_sqrt_bdry_dirDeriv_zero hL hδ hγ₁ hγ₁pos hcol₁ hnd₁) hv₁o_cd hv₂o_cd,
        liouville_bilin_identity_C hL hγ₂ hγ₂pos
          (isakov_sqrt_bdry_dirDeriv_zero hL hδ hγ₂ hγ₂pos hcol₂ hnd₂) hv₁o_cd hv₂o_cd]
      have hi1 : IntegrableOn (fun x => liouvillePotentialReal γ₁ x * v₁o x * v₂o x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((hq₁_cont.mul hv₁o_cd.continuous).mul hv₂o_cd.continuous)
      have hi2 : IntegrableOn (fun x => liouvillePotentialReal γ₂ x * v₁o x * v₂o x)
          (boxSetND b3 L) volume :=
        integrableOn_boxSetND_of_continuous b3 L
          ((hq₂_cont.mul hv₁o_cd.continuous).mul hv₂o_cd.continuous)
      have hcancel : ((∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDeriv b3 j v₁o x * dirDeriv b3 j v₂o x)
            + ∫ x in boxSetND b3 L, liouvillePotentialReal γ₁ x * v₁o x * v₂o x) -
          ((∫ x in boxSetND b3 L, ∑ j : Fin 3, dirDeriv b3 j v₁o x * dirDeriv b3 j v₂o x) +
            ∫ x in boxSetND b3 L, liouvillePotentialReal γ₂ x * v₁o x * v₂o x) =
          (∫ x in boxSetND b3 L, liouvillePotentialReal γ₁ x * v₁o x * v₂o x) -
            ∫ x in boxSetND b3 L, liouvillePotentialReal γ₂ x * v₁o x * v₂o x := by ring
      rw [hcancel, ← integral_sub hi1 hi2]
      exact setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by ring
    have hap1 : h1GradNormSqC L (U1.1 - g1.1, U1.2 - g1.2) ≤ κ * (4 * C_max * ε) :=
      (aniso_box_H1_apriori_est_weak_C hL hc_min (contDiff_isoMat3 hγ₁)
        (isAnisoElliptic_isoMat3 hbnd₁) hu₁o_cd).trans
          (mul_le_mul_of_nonneg_left
            (isakov_odd_pde_residual_le hL hc_min hγ₁ hγ₁pos hbnd₁ hnd₁ hv₁_cd hres₁) hκ_pos.le)
    have hap2 : h1GradNormSqC L (U2.1 - g2.1, U2.2 - g2.2) ≤ κ * (4 * C_max * ε) :=
      (aniso_box_H1_apriori_est_weak_C hL hc_min (contDiff_isoMat3 hγ₂)
        (isAnisoElliptic_isoMat3 hbnd₂) hu₂o_cd).trans
          (mul_le_mul_of_nonneg_left
            (isakov_odd_pde_residual_le hL hc_min hγ₂ hγ₂pos hbnd₂ hnd₂ hv₂_cd hres₂) hκ_pos.le)
    have hW1_g : h1GradNormSqC L W1 ≤ H1_bd :=
      isakov_odd_w_grad_H1_le hL hc_min hs (by norm_num : (-1 : ℝ) ^ 2 = 1) hζ hω horth
        hγ₂ hγ₂pos hbnd₂ (fun x hx j => (hg2_bd x hx j).trans (le_max_right _ _))
        hv₁_cd hψ₁_cd hv₁_eq hrem₁ hdψ₁ (hw₁o_cd.of_le (by norm_num))
    have hW2_g : h1GradNormSqC L W2 ≤ H1_bd :=
      isakov_odd_w_grad_H1_le hL hc_min hs (by norm_num : (1 : ℝ) ^ 2 = 1) hζ hω horth
        hγ₁ hγ₁pos hbnd₁ (fun x hx j => (hg1_bd x hx j).trans (le_max_left _ _))
        hv₂_cd hψ₂_cd hv₂_eq hrem₂ hdψ₂ (hw₂o_cd.of_le (by norm_num))
    have hsq_err : Real.sqrt (κ * (4 * C_max * ε)) * Real.sqrt H1_bd =
        2 * Real.sqrt (κ * C_max * H1_bd) * (η / K_err) := by
      have hrew : κ * (4 * C_max * ε) = 4 * (κ * C_max) * ε := by ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show Real.sqrt 4 = 2 by norm_num,
        show Real.sqrt ε = η / K_err from Real.sqrt_sq (div_pos hη hK_err_pos).le,
        Real.sqrt_mul (by positivity : 0 ≤ κ * C_max)]
      ring
    have herr1 : ‖h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2‖ ≤
        4 * C_max * Real.sqrt (κ * C_max * H1_bd) * (η / K_err) := by
      have hsub : h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2 =
          h1AnisoBilinC L (isoMat3 γ₁) (U1.1 - g1.1, U1.2 - g1.2) W2 := by
        unfold h1AnisoBilinC
        simp only [h1AnisoBilin_sub_left hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁)]
        push_cast; ring
      rw [hsub]
      have hb := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (U1.1 - g1.1, U1.2 - g1.2) W2
      calc _ ≤ 2 * C_max * Real.sqrt (κ * (4 * C_max * ε)) * Real.sqrt H1_bd :=
            hb.trans (mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hap1) (by positivity))
              (Real.sqrt_le_sqrt hW2_g) (Real.sqrt_nonneg _) (by positivity))
        _ = 4 * C_max * Real.sqrt (κ * C_max * H1_bd) * (η / K_err) := by
            rw [mul_assoc (2 * C_max), hsq_err]; ring
    have herr2 : ‖h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2‖ ≤
        4 * C_max * Real.sqrt (κ * C_max * H1_bd) * (η / K_err) := by
      have hsub : h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2 =
          h1AnisoBilinC L (isoMat3 γ₂) W1 (U2.1 - g2.1, U2.2 - g2.2) := by
        unfold h1AnisoBilinC
        simp only [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂)]
        push_cast; ring
      rw [hsub]
      have hb := norm_h1AnisoBilinC_le hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) W1 (U2.1 - g2.1, U2.2 - g2.2)
      calc _ ≤ 2 * C_max * Real.sqrt H1_bd * Real.sqrt (κ * (4 * C_max * ε)) :=
            hb.trans (mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hW1_g) (by positivity))
              (Real.sqrt_le_sqrt hap2) (Real.sqrt_nonneg _) (by positivity))
        _ = 4 * C_max * Real.sqrt (κ * C_max * H1_bd) * (η / K_err) := by
            rw [mul_assoc (2 * C_max), mul_comm (Real.sqrt H1_bd), hsq_err]; ring
    have herr_sum : ‖h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2‖ +
        ‖h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2‖ ≤ η := by
      have h1 : 8 * C_max * Real.sqrt (κ * C_max * H1_bd) ≤ K_err := by dsimp only [K_err]; linarith
      calc _ ≤ 8 * C_max * Real.sqrt (κ * C_max * H1_bd) * (η / K_err) := by linarith
        _ ≤ K_err * (η / K_err) := mul_le_mul_of_nonneg_right h1 (div_pos hη hK_err_pos).le
        _ = η := mul_div_cancel₀ η hK_err_pos.ne'
    let W_neg : R3 → ℂ := rotPlaneWave3D hζ hω horth s (-1)
    let W_pos : R3 → ℂ := rotPlaneWave3D hζ hω horth s 1
    let I_cgo : ℂ := ∫ x in boxSetND b3 L,
      (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) * v₁o x * v₂o x
    let I_main : ℂ := ∫ y in S_box,
      Δqs y * (W_neg y - W_neg (reflect0Lin y)) * (W_pos y - W_pos (reflect0Lin y))
    have hI_main_eq : I_main = ∫ x in boxSetND b3 L,
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          (W_neg (x - c) - W_neg (reflect0Lin (x - c))) *
          (W_pos (x - c) - W_pos (reflect0Lin (x - c))) := by
      dsimp only [I_main, S_box]
      rw [(measurePreserving_sub_right volume c).setIntegral_image_emb
        (measurableEmbedding_subRight c)]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
      have hx0 : x 0 ≤ L / 2 := by
        have h0 := hx 0
        rw [show ⟪b3 0, x⟫ = x 0 by simp [b3, EuclideanSpace.inner_single_left]] at h0
        exact h0.2
      dsimp only [Δqs, γ₁s, γ₂s]
      rw [liouvillePotentialReal_shiftedEven0_eq hγ₁ hγ₁pos hnd₁ hx0,
        liouvillePotentialReal_shiftedEven0_eq hγ₂ hγ₂pos hnd₂ hx0]
    have hrem_diff : ‖I_cgo - I_main‖ ≤
        8 * M * (2 * Real.sqrt (L ^ 3) * Real.sqrt ((4 * L_ext) ^ 3) * ρ_rem +
          (4 * L_ext) ^ 3 * ρ_rem ^ 2) := by
      rw [hI_main_eq]
      exact isakov_odd_rem_diff_le hL hM_pos.le hρ_nn hperp hγ₁ hγ₂ hγ₁pos hγ₂pos hnd₁ hnd₂
        hq₁s_le hq₂s_le hv₁_cd hψ₁_cd hv₂_cd hψ₂_cd hv₁_eq hv₂_eq hrem₁ hrem₂
    have hdecomp : I_main = -(I_cgo - I_main) -
        (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2) +
        (h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2) := by
      have h0 : weakIsoDtNPairingC hL hc_min hγ₁.continuous hbnd₁ g1 g2 -
          weakIsoDtNPairingC hL hc_min hγ₂.continuous hbnd₂ g1 g2 = 0 := sub_eq_zero.mpr hdtn_eq
      rw [hpair1_eq, hpair2_eq] at h0
      have h1 : I_cgo = h1AnisoBilinC L (isoMat3 γ₁) g1 W2 -
          h1AnisoBilinC L (isoMat3 γ₂) W1 g2 := hcl_diff.symm
      linear_combination h0 + h1
    change ‖I_main‖ ≤ _
    rw [hdecomp]
    have ht1 := norm_add_le (-(I_cgo - I_main) -
      (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2))
      (h1AnisoBilinC L (isoMat3 γ₂) W1 U2 - h1AnisoBilinC L (isoMat3 γ₂) W1 g2)
    have ht2 := norm_sub_le (-(I_cgo - I_main))
      (h1AnisoBilinC L (isoMat3 γ₁) U1 W2 - h1AnisoBilinC L (isoMat3 γ₁) g1 W2)
    rw [norm_neg] at ht2
    linarith [ht1, ht2, hrem_diff, herr_sum]
  -- Step B: Split I_main(s) = I_full - I_cp(s) - I_cm(s) and pass s → +∞!
  have hdiag_eq := isakov_diag_sum_eq_full hL hδ hγ₁ hγ₂ hγ₁pos hγ₂pos hcol₁ hcol₂ hnd₁ hnd₂ ζ
  set I_full : ℂ := ∫ y : R3, Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ))
  let I_cp : ℝ → ℂ := fun s => ∫ y in S_box, Δqs y *
    Complex.exp (Complex.I * ((ζ 1 * y 1 + ζ 2 * y 2 + 2 * e10 * s * y 0 : ℝ) : ℂ))
  let I_cm : ℝ → ℂ := fun s => ∫ y in S_box, Δqs y *
    Complex.exp (Complex.I * ((ζ 1 * y 1 + ζ 2 * y 2 + (-2 * e10) * s * y 0 : ℝ) : ℂ))
  have hI_split : ∀ s : ℝ,
      ∫ y in S_box, Δqs y *
        (rotPlaneWave3D hζ hω horth s (-1) y -
          rotPlaneWave3D hζ hω horth s (-1) (reflect0Lin y)) *
        (rotPlaneWave3D hζ hω horth s 1 y -
          rotPlaneWave3D hζ hω horth s 1 (reflect0Lin y)) =
      I_full - I_cp s - I_cm s := by
    intro s
    have hpt : ∀ y : R3,
        Δqs y *
          (rotPlaneWave3D hζ hω horth s (-1) y -
            rotPlaneWave3D hζ hω horth s (-1) (reflect0Lin y)) *
          (rotPlaneWave3D hζ hω horth s 1 y -
            rotPlaneWave3D hζ hω horth s 1 (reflect0Lin y)) =
        ((Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ)) +
          Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ))) -
          Δqs y * Complex.exp (Complex.I *
            ((ζ 1 * y 1 + ζ 2 * y 2 + 2 * e10 * s * y 0 : ℝ) : ℂ))) -
          Δqs y * Complex.exp (Complex.I *
            ((ζ 1 * y 1 + ζ 2 * y 2 + (-2 * e10) * s * y 0 : ℝ) : ℂ)) := by
      intro y
      have hp1 : rotPlaneWave3D hζ hω horth s (-1) y * rotPlaneWave3D hζ hω horth s 1 y =
          Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ)) := by
        rw [mul_comm]; exact rotPlaneWave3D_mul hζ hω horth s y
      have hp2 : rotPlaneWave3D hζ hω horth s (-1) (reflect0Lin y) *
          rotPlaneWave3D hζ hω horth s 1 (reflect0Lin y) =
          Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ)) := by
        rw [mul_comm]; exact rotPlaneWave3D_mul hζ hω horth s (reflect0Lin y)
      have hp3 : rotPlaneWave3D hζ hω horth s (-1) (reflect0Lin y) *
          rotPlaneWave3D hζ hω horth s 1 y =
          Complex.exp (Complex.I * ((ζ 1 * y 1 + ζ 2 * y 2 + 2 * e10 * s * y 0 : ℝ) : ℂ)) := by
        rw [mul_comm, rotPlaneWave3D_cross_pos hperp s y]
        congr 2; dsimp only [e10]; push_cast; ring
      have hp4 : rotPlaneWave3D hζ hω horth s (-1) y *
          rotPlaneWave3D hζ hω horth s 1 (reflect0Lin y) =
          Complex.exp (Complex.I * ((ζ 1 * y 1 + ζ 2 * y 2 + (-2 * e10) * s * y 0 : ℝ) : ℂ)) := by
        rw [mul_comm, rotPlaneWave3D_cross_neg hperp s y]
        congr 2; dsimp only [e10]; push_cast; ring
      linear_combination Δqs y * (hp1 + hp2 - hp3 - hp4)
    simp_rw [hpt]
    have hS_sub : S_box ⊆ boxSetND b3 L_ext := by
      rintro _ ⟨x, hx, rfl⟩; exact shift_boxSetND_subset_3L hL hx
    have hi_of_cont : ∀ {f : R3 → ℂ}, Continuous f → IntegrableOn f S_box volume := fun hf =>
      (integrableOn_boxSetND_of_continuous b3 L_ext hf).mono_set hS_sub
    have hi1 : IntegrableOn (fun y => Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ)))
        S_box volume := hi_of_cont (hΔqs_cont.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner continuous_id)))))
    have hi2 : IntegrableOn (fun y => Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ)))
        S_box volume := hi_of_cont (hΔqs_cont.mul (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.inner reflect0Lin.continuous)))))
    have hi3 : IntegrableOn (fun y => Δqs y * Complex.exp (Complex.I *
        ((ζ 1 * y 1 + ζ 2 * y 2 + 2 * e10 * s * y 0 : ℝ) : ℂ))) S_box volume :=
      hi_of_cont (hΔqs_cont.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (((continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).add
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).add
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))))
    have hi4 : IntegrableOn (fun y => Δqs y * Complex.exp (Complex.I *
        ((ζ 1 * y 1 + ζ 2 * y 2 + (-2 * e10) * s * y 0 : ℝ) : ℂ))) S_box volume :=
      hi_of_cont (hΔqs_cont.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (((continuous_const.mul
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).add
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).add
          (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))))))
    have hi12 : IntegrableOn (fun y =>
        Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ)) +
          Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ))) S_box volume := hi1.add hi2
    have hi123 : IntegrableOn (fun y =>
        (Δqs y * Complex.exp (Complex.I * (⟪ζ, y⟫ : ℂ)) +
          Δqs y * Complex.exp (Complex.I * (⟪ζ, reflect0Lin y⟫ : ℂ))) -
          Δqs y * Complex.exp (Complex.I *
            ((ζ 1 * y 1 + ζ 2 * y 2 + 2 * e10 * s * y 0 : ℝ) : ℂ))) S_box volume := hi12.sub hi3
    rw [integral_sub hi123 hi4, integral_sub hi12 hi3, integral_add hi1 hi2]
    exact congrArg (fun z => z - I_cp s - I_cm s) hdiag_eq
  have ht_cp : Tendsto I_cp atTop (𝓝 0) :=
    tendsto_cross_integral_zero hL (by linarith : 2 * e10 ≠ 0) ζ
  have ht_cm : Tendsto I_cm atTop (𝓝 0) :=
    tendsto_cross_integral_zero hL (by linarith : -2 * e10 ≠ 0) ζ
  have ht_main : Tendsto (fun s : ℝ => I_full - I_cp s - I_cm s) atTop (𝓝 0) := by
    have hρ_tend : Tendsto (fun s : ℝ => 2 * L_ext * M / (Real.pi * s - 2 * L_ext * M))
        atTop (𝓝 0) := by
      have hden : Tendsto (fun s : ℝ => Real.pi * s - 2 * L_ext * M) atTop atTop :=
        Filter.Tendsto.atTop_add (Filter.Tendsto.const_mul_atTop Real.pi_pos tendsto_id)
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    have hrhs_tend : Tendsto (fun s : ℝ =>
        8 * M * (2 * Real.sqrt (L ^ 3) * Real.sqrt ((4 * L_ext) ^ 3) *
          (2 * L_ext * M / (Real.pi * s - 2 * L_ext * M)) +
          (4 * L_ext) ^ 3 * (2 * L_ext * M / (Real.pi * s - 2 * L_ext * M)) ^ 2)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul hρ_tend).add (tendsto_const_nhds.mul (hρ_tend.pow 2))))
    refine squeeze_zero_norm' ?_ hrhs_tend
    filter_upwards [eventually_gt_atTop (max 0 (2 * L_ext * M / Real.pi))] with s hs
    rw [← hI_split s]
    exact hI_main_bound s (lt_of_le_of_lt (le_max_left _ _) hs)
      (lt_of_le_of_lt (le_max_right _ _) hs)
  have ht_const : Tendsto (fun s : ℝ => I_full - I_cp s - I_cm s) atTop (𝓝 I_full) := by
    simpa using ((tendsto_const_nhds (x := I_full)).sub ht_cp).sub ht_cm
  exact tendsto_nhds_unique ht_const ht_main

/-- **Isakov (2007) Partial-Data 3D Calderón Uniqueness WITHOUT Known Collar on the Inaccessible
Flat Face `Γ₀ = {x 0 = L/2}` (Non-Vacuous Weak `H¹(Q_L)` Formulation):**
Let `γ₁, γ₂ : ℝ³ → ℝ` be `C²` conductivities bounded in `[c_min, C_max]` (`0 < c_min`) satisfying:
1. Accessible-5-face collar equality `HasAccessibleFacesCollar L δ γ_k` (`δ > 0`) — **ZERO collar
   restriction near or ON the inaccessible face `Γ₀ = {x 0 = L/2}`**;
2. Zero normal derivative `∂₀ γ_k = 0` on `Γ₀ = {x 0 = L/2}` (allowing arbitrary unknown values
   `γ_k(L/2, x₁, x₂) ≠ 1` and arbitrary tangential variation right on `Γ₀`!);
3. Local partial-data weak `H¹(Q_L)` DtN equality `HasEqualWeakH1IsakovFaceDtN` on `Γ × Γ`
   (zero Dirichlet input and zero Neumann measurement on `Γ₀`).
Then **`γ₁ x = γ₂ x` for EVERY `x ∈ closedBox3 L` — including right on the inaccessible face `Γ₀`!**
-/
theorem isakov_partial_data_calderon_uniqueness_3D_H1 {L δ c_min C_max : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hγ₁pos : ∀ x, 0 < γ₁ x) (hγ₂pos : ∀ x, 0 < γ₂ x)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasAccessibleFacesCollar L δ γ₁) (hcol₂ : HasAccessibleFacesCollar L δ γ₂)
    (hnd₁ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₁ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (hnd₂ : ∀ y : Fin 2 → ℝ, fderiv ℝ γ₂ (boxPoint b3 0 (L / 2) y) (b3 0) = 0)
    (hdtn : HasEqualWeakH1IsakovFaceDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x := by
  have hc_le : c_min ≤ C_max := (hbnd₁ 0).1.trans (hbnd₁ 0).2
  set L_ext : ℝ := 3 * L
  have hL_ext : 0 < L_ext := by positivity
  set R_ext : ℝ := 5 * L / 4
  have hRL_ext : 2 * R_ext < L_ext := by dsimp only [R_ext, L_ext]; linarith
  let X_ext : Set R3 := Metric.closedBall (0 : R3) R_ext
  let γ₁s : R3 → ℝ := shiftedEven0 L γ₁
  let γ₂s : R3 → ℝ := shiftedEven0 L γ₂
  have hγ₁s_cd : ContDiff ℝ 2 γ₁s := contDiff_shiftedEven0 hγ₁ hnd₁
  have hγ₂s_cd : ContDiff ℝ 2 γ₂s := contDiff_shiftedEven0 hγ₂ hnd₂
  have hγ₁s_pos : ∀ y, 0 < γ₁s y := shiftedEven0_pos hγ₁pos
  have hγ₂s_pos : ∀ y, 0 < γ₂s y := shiftedEven0_pos hγ₂pos
  have hsupp₁ : tsupport (fun y => γ₁s y - 1) ⊆ X_ext := tsupport_shiftedEven0_subset hL hδ hcol₁
  have hsupp₂ : tsupport (fun y => γ₂s y - 1) ⊆ X_ext := tsupport_shiftedEven0_subset hL hδ hcol₂
  let Δqs : R3 → ℂ := fun y => liouvillePotentialReal γ₁s y - liouvillePotentialReal γ₂s y
  have hΔqs_cont : Continuous Δqs :=
    (continuous_liouvillePotentialReal hγ₁s_cd hγ₁s_pos).sub
      (continuous_liouvillePotentialReal hγ₂s_cd hγ₂s_pos)
  have hΔqs_supp : ∀ y, y ∉ X_ext → Δqs y = 0 := fun y hy => by
    dsimp only [Δqs]
    rw [liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hy (hsupp₁ h),
      liouvillePotentialReal_eq_zero_of_notMem_tsupport fun h => hy (hsupp₂ h), sub_self]
  have hΔqs_ind : Δqs = X_ext.indicator Δqs := funext fun y => by
    by_cases hy : y ∈ X_ext
    · simp [hy]
    · simp [hy, hΔqs_supp y hy]
  have hΔqs_int : Integrable Δqs volume := by
    rw [hΔqs_ind]
    exact (hΔqs_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : R3) R_ext)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
  have hΔqs_memLp : MemLp Δqs 2 volume := by
    have hsub : X_ext ⊆ boxSetND b3 L_ext := closedBall_subset_boxSetND hRL_ext b3
    have hind2 : Δqs = (boxSetND b3 L_ext).indicator Δqs := funext fun y => by
      by_cases hy : y ∈ boxSetND b3 L_ext
      · simp [hy]
      · simp [hy, hΔqs_supp y fun hx => hy (hsub hx)]
    rw [hind2]
    exact (memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L_ext).nullMeasurableSet).mpr
      (memLp_two_μBox3_of_continuous L_ext hΔqs_cont)
  have hfour_perp : ∀ ζ : R3, ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0 → 𝓕 Δqs ζ = 0 := by
    intro ζ hperp
    rw [Real.fourier_eq']
    have hperp' : ((-2 * Real.pi) • ζ) 1 ^ 2 + ((-2 * Real.pi) • ζ) 2 ^ 2 ≠ 0 := by
      simp only [PiLp.smul_apply, smul_eq_mul]
      have hne : (-2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Real.pi_pos])
      have hfac : (-2 * Real.pi * ζ 1) ^ 2 + (-2 * Real.pi * ζ 2) ^ 2 =
          (-2 * Real.pi) ^ 2 * (ζ 1 ^ 2 + ζ 2 ^ 2) := by ring
      rw [hfac]; exact mul_ne_zero hne hperp
    have hslice := isakov_fourier_slice_zero_of_perp hL hδ hc_min hγ₁ hγ₂ hγ₁pos hγ₂pos
      hbnd₁ hbnd₂ hcol₁ hcol₂ hnd₁ hnd₂ hdtn hperp'
    convert hslice using 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only [Δqs, γ₁s, γ₂s]
    rw [smul_eq_mul, mul_comm, real_inner_smul_left, real_inner_comm ζ y]
    congr 2; push_cast; ring
  have hfour_all : ∀ ζ : R3, 𝓕 Δqs ζ = 0 := by
    intro ζ
    by_cases hperp : ζ 1 ^ 2 + ζ 2 ^ 2 ≠ 0
    · exact hfour_perp ζ hperp
    · push Not at hperp
      let seq : ℕ → R3 := fun n => ζ + (((n : ℝ) + 1)⁻¹) • b3 1
      have hseq : Tendsto seq atTop (𝓝 ζ) := by
        have h0 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa [seq] using tendsto_const_nhds.add (h0.smul_const (b3 1))
      have hcont_F : Continuous (𝓕 Δqs) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
          hΔqs_int
      have ht1 := (hcont_F.tendsto ζ).comp hseq
      have hzero_n : ∀ n : ℕ, 𝓕 Δqs (seq n) = 0 := fun n => by
        refine hfour_perp (seq n) ?_
        have h10 : ζ 1 = 0 := by nlinarith [sq_nonneg (ζ 1), sq_nonneg (ζ 2)]
        have hs1 : (seq n) 1 = ((n : ℝ) + 1)⁻¹ := by
          dsimp only [seq]
          rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h10, zero_add]
          simp [b3, EuclideanSpace.basisFun_apply]
        rw [hs1]
        have hp : 0 < (((n : ℝ) + 1)⁻¹) ^ 2 := by positivity
        linarith [sq_nonneg ((seq n) 2)]
      exact tendsto_nhds_unique ht1 (tendsto_const_nhds.congr fun n => (hzero_n n).symm)
  have hLp_fourier_eq : (𝓕 (hΔqs_memLp.toLp Δqs) : Lp ℂ 2 (volume : Measure R3)) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd hΔqs_int hΔqs_memLp, Lp.coeFn_zero ℂ 2 volume]
      with ζ h1 h0
    rw [← h1, hfour_all ζ, h0]; rfl
  have hLp_eq : hΔqs_memLp.toLp Δqs = 0 := by
    apply (Lp.fourierTransformₗᵢ R3 ℂ).injective
    rw [map_zero]; exact hLp_fourier_eq
  have hq_ae : Δqs =ᵐ[volume] 0 := by
    filter_upwards [hΔqs_memLp.coeFn_toLp, Lp.ext_iff.mp hLp_eq, Lp.coeFn_zero ℂ 2 volume]
      with y hy1 hy2 hy0
    rw [← hy1, hy2, hy0]
  have hq_pt : ∀ y : R3, liouvillePotentialReal γ₁s y = liouvillePotentialReal γ₂s y := fun y => by
    have h0 : Δqs = 0 := (hΔqs_cont.ae_eq_iff_eq volume continuous_const).mp hq_ae
    exact sub_eq_zero.mp (congrFun h0 y)
  have hbox_eq : ∀ y ∈ boxSetND b3 L_ext, γ₁s y = γ₂s y :=
    liouville_potential_to_cond_uniqueness_ND b3 hL_ext hc_min hc_le hγ₁s_cd hγ₂s_cd
      hγ₁s_pos hγ₂s_pos
      (fun y _ => ⟨(shiftedEven0_bounds hbnd₁ y).1, (shiftedEven0_bounds hbnd₁ y).2,
        (shiftedEven0_bounds hbnd₂ y).1, (shiftedEven0_bounds hbnd₂ y).2⟩)
      (fun j y _ => by
        have hnot : ∀ t : ℝ, |t| = L_ext / 2 → boxPoint b3 j t y ∉ X_ext := fun t ht hxX => by
          rw [Metric.mem_closedBall, dist_zero_right] at hxX
          have hcs : |⟪b3 j, boxPoint b3 j t y⟫| ≤ R_ext := by
            calc |⟪b3 j, boxPoint b3 j t y⟫| ≤ ‖b3 j‖ * ‖boxPoint b3 j t y‖ :=
                  abs_real_inner_le_norm _ _
              _ = ‖boxPoint b3 j t y‖ := by rw [b3.orthonormal.1 j, one_mul]
              _ ≤ R_ext := hxX
          rw [boxPoint_inner_same, ht] at hcs; linarith
        have heq : ∀ t : ℝ, |t| = L_ext / 2 → γ₁s (boxPoint b3 j t y) = γ₂s (boxPoint b3 j t y) :=
          fun t ht => by
            have e1 : γ₁s (boxPoint b3 j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z => γ₁s z - 1)
                fun h => hnot t ht (hsupp₁ h)
            have e2 : γ₂s (boxPoint b3 j t y) - 1 = 0 :=
              image_eq_zero_of_notMem_tsupport (f := fun z => γ₂s z - 1)
                fun h => hnot t ht (hsupp₂ h)
            linarith
        exact ⟨heq (L_ext / 2) (abs_of_pos (by linarith)),
          heq (-L_ext / 2) (by rw [neg_div, abs_neg, abs_of_pos (by linarith)])⟩)
      (fun y _ => hq_pt y)
  intro x hx
  have hx' := mem_closedBox3_iff.mp hx
  have hx0_le : x 0 ≤ L / 2 := (hx' 0).2
  have hmem_ext : x - (L / 2) • b3 0 ∈ boxSetND b3 L_ext := by
    intro j
    rw [show ⟪b3 j, x - (L / 2) • b3 0⟫ = (x - (L / 2) • b3 0) j by
      simp [b3, EuclideanSpace.inner_single_left]]
    have hj := hx' j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · have : (x - (L / 2) • b3 0) 0 = x 0 - L / 2 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
      rw [this]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · have : (x - (L / 2) • b3 0) 1 = x 1 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
      rw [this]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    · have : (x - (L / 2) • b3 0) 2 = x 2 := by
        rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
      rw [this]; exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
  have hsh := hbox_eq (x - (L / 2) • b3 0) hmem_ext
  dsimp only [γ₁s, γ₂s, shiftedEven0] at hsh
  rwa [add_sub_cancel, evenReflect0_of_le hx0_le, evenReflect0_of_le hx0_le] at hsh

end IsakovPartialDataUniqueness3D

/-! ## Section 4: Face-Peaked Witness (`γ ≠ 1` on `Γ₀`), Measurable `L∞` Local-Data Monotone
Uniqueness (Zero `∂₀ A = 0`), & Capstone -/

section WitnessMeasurableMonotoneAndCapstone

/-- Elementary 1D `C²` polynomial bump supported on `(-r, r)` with `bump1D r 0 = 1` and
`(bump1D r)' 0 = 0`: `t ↦ (1 - (t / r)²)³` for `|t| < r` and `0` otherwise. -/
def isakovBump1D (r t : ℝ) : ℝ :=
  if |t| < r then (1 - (t / r) ^ 2) ^ 3 else 0

lemma isakovBump1D_zero {r : ℝ} (hr : 0 < r) : isakovBump1D r 0 = 1 := by
  unfold isakovBump1D; simp [hr]

lemma isakovBump1D_eq_zero_of_ge {r t : ℝ} (h : r ≤ |t|) : isakovBump1D r t = 0 := by
  unfold isakovBump1D; exact ite_eq_right_iff.mpr fun hlt => absurd hlt (not_lt.mpr h)

lemma isakovBump1D_bounds {r t : ℝ} (hr : 0 < r) :
    0 ≤ isakovBump1D r t ∧ isakovBump1D r t ≤ 1 := by
  unfold isakovBump1D
  split_ifs with h
  · have h1 : (t / r) ^ 2 ≤ 1 := by
      have hab : |t / r| ≤ 1 := by
        rw [abs_div, abs_of_pos hr]; exact (div_le_one hr).mpr h.le
      rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans_eq (one_pow 2)
    have h0 : 0 ≤ 1 - (t / r) ^ 2 := by linarith
    have hle : 1 - (t / r) ^ 2 ≤ 1 := by linarith [sq_nonneg (t / r)]
    exact ⟨pow_nonneg h0 3, (pow_le_pow_left₀ h0 hle 3).trans_eq (one_pow 3)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private lemma hasDerivAt_piecewise_abs {r : ℝ} (_hr : 0 < r) {F f : ℝ → ℝ}
    (hF : ∀ t, F t = if |t| < r then f t else 0)
    (hf : Differentiable ℝ f)
    (hfr : f r = 0) (hfmr : f (-r) = 0)
    (hdf_r : deriv f r = 0) (hdf_mr : deriv f (-r) = 0) :
    ∀ t : ℝ, HasDerivAt F (if |t| < r then deriv f t else 0) t := by
  intro t
  by_cases hlt : |t| < r
  · simp only [hlt, ↓reduceIte]
    have hev : F =ᶠ[𝓝 t] f :=
      Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
        fun s hs => by change |s| < r at hs; simp only [hF s, hs, ↓reduceIte]
    exact (hf t).hasDerivAt.congr_of_eventuallyEq hev
  · by_cases hgt : r < |t|
    · simp only [not_lt.mpr hgt.le, ↓reduceIte]
      have hev : F =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
          fun s hs => by change r < |s| at hs; simp only [hF s, not_lt.mpr hs.le, ↓reduceIte]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
    · have hab : |t| = r := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      have hnot : ¬ |t| < r := by rw [hab]; exact lt_irrefl r
      simp only [hnot, ↓reduceIte]
      have hft0 : f t = 0 ∧ deriv f t = 0 := by
        rcases eq_or_eq_neg_of_abs_eq hab with rfl | rfl
        · exact ⟨hfr, hdf_r⟩
        · exact ⟨hfmr, hdf_mr⟩
      have hfd := (hf t).hasDerivAt
      rw [hft0.2] at hfd
      rw [hasDerivAt_iff_isLittleO_nhds_zero] at hfd ⊢
      rw [Asymptotics.isLittleO_iff] at hfd ⊢
      intro c hc
      filter_upwards [hfd hc] with h hh
      have hFt : F t = 0 := by simp only [hF t, hnot, ↓reduceIte]
      rw [hF (t + h), hFt]
      split_ifs
      · simpa [hft0.1] using hh
      · simp only [sub_self, smul_eq_mul, mul_zero, norm_zero, Real.norm_eq_abs]
        exact mul_nonneg hc.le (abs_nonneg h)

lemma contDiff_isakovBump1D {r : ℝ} (hr : 0 < r) : ContDiff ℝ 2 (isakovBump1D r) := by
  let p : ℝ → ℝ := fun t => (1 - (t / r) ^ 2) ^ 3
  let dp : ℝ → ℝ := fun t => -(6 / r ^ 2) * t * (1 - (t / r) ^ 2) ^ 2
  let d2p : ℝ → ℝ := fun t => -(6 / r ^ 2) * (1 - (t / r) ^ 2) * (1 - 5 * (t / r) ^ 2)
  have hp_d : ∀ t, HasDerivAt p (dp t) t := fun t => by
    have h1 : HasDerivAt (fun s => 1 - (s / r) ^ 2) (-(2 / r ^ 2) * t) t := by
      have ha : HasDerivAt (fun s => s / r) (1 / r) t := (hasDerivAt_id t).div_const r
      have hc : HasDerivAt (fun s => 1 - (s / r) ^ 2)
          (0 - (2 : ℕ) * (t / r) ^ (2 - 1) * (1 / r)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (ha.pow 2)
      refine hc.congr_deriv ?_; push_cast; field_simp [hr.ne']; ring
    have h2 : HasDerivAt p ((3 : ℕ) * (1 - (t / r) ^ 2) ^ (3 - 1) * (-(2 / r ^ 2) * t)) t :=
      h1.pow 3
    refine h2.congr_deriv ?_; dsimp only [dp]; push_cast; field_simp [hr.ne']; ring
  have hdp_d : ∀ t, HasDerivAt dp (d2p t) t := fun t => by
    have h1 : HasDerivAt (fun s => 1 - (s / r) ^ 2) (-(2 / r ^ 2) * t) t := by
      have ha : HasDerivAt (fun s => s / r) (1 / r) t := (hasDerivAt_id t).div_const r
      have hc : HasDerivAt (fun s => 1 - (s / r) ^ 2)
          (0 - (2 : ℕ) * (t / r) ^ (2 - 1) * (1 / r)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (ha.pow 2)
      refine hc.congr_deriv ?_; push_cast; field_simp [hr.ne']; ring
    have h2 : HasDerivAt (fun s => -(6 / r ^ 2) * s) (-(6 / r ^ 2)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(6 / r ^ 2))
    have h3 : HasDerivAt dp
        (-(6 / r ^ 2) * (1 - (t / r) ^ 2) ^ 2 +
          (-(6 / r ^ 2) * t) * ((2 : ℕ) * (1 - (t / r) ^ 2) ^ (2 - 1) * (-(2 / r ^ 2) * t))) t :=
      h2.mul (h1.pow 2)
    refine h3.congr_deriv ?_; dsimp only [d2p]; push_cast; field_simp [hr.ne']; ring
  have hderiv_p : deriv p = dp := funext fun t => (hp_d t).deriv
  have hderiv_dp : deriv dp = d2p := funext fun t => (hdp_d t).deriv
  let D1 : ℝ → ℝ := fun t => if |t| < r then dp t else 0
  let D2 : ℝ → ℝ := fun t => if |t| < r then d2p t else 0
  have hD1 : ∀ t, HasDerivAt (isakovBump1D r) (D1 t) t := by
    have h := hasDerivAt_piecewise_abs hr (F := isakovBump1D r) (f := p) (fun _ => rfl)
      (fun t => (hp_d t).differentiableAt)
      (by dsimp only [p]; field_simp [hr.ne']; ring)
      (by dsimp only [p]; field_simp [hr.ne']; ring)
      (by rw [hderiv_p]; dsimp only [dp]; field_simp [hr.ne']; ring)
      (by rw [hderiv_p]; dsimp only [dp]; field_simp [hr.ne']; ring)
    simpa [hderiv_p, D1] using h
  have hD2 : ∀ t, HasDerivAt D1 (D2 t) t := by
    have h := hasDerivAt_piecewise_abs hr (F := D1) (f := dp) (fun _ => rfl)
      (fun t => (hdp_d t).differentiableAt)
      (by dsimp only [dp]; field_simp [hr.ne']; ring)
      (by dsimp only [dp]; field_simp [hr.ne']; ring)
      (by rw [hderiv_dp]; dsimp only [d2p]; field_simp [hr.ne']; ring)
      (by rw [hderiv_dp]; dsimp only [d2p]; field_simp [hr.ne']; ring)
    simpa [hderiv_dp, D2] using h
  have hD2_cont : Continuous D2 := by
    have hd2_cont : Continuous d2p := by dsimp only [d2p]; fun_prop
    have hd2_eq : ∀ t : ℝ, |t| = r → d2p t = 0 := fun t hab => by
      rcases eq_or_eq_neg_of_abs_eq hab with rfl | rfl <;>
        (dsimp only [d2p]; field_simp [hr.ne']; ring)
    have hfun : D2 = fun t => if |t| ≤ r then d2p t else 0 := funext fun t => by
      dsimp only [D2]
      by_cases hlt : |t| < r
      · simp [hlt, hlt.le]
      · by_cases hle : |t| ≤ r
        · have hab : |t| = r := le_antisymm hle (le_of_not_gt hlt)
          simp [hlt, hle, hd2_eq t hab]
        · simp [hlt, hle]
    rw [hfun]
    exact hd2_cont.if_le continuous_const continuous_abs continuous_const hd2_eq
  have hD1_cd : ContDiff ℝ 1 D1 := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hD2 t).differentiableAt, ?_⟩
    rw [show deriv D1 = D2 from funext fun t => (hD2 t).deriv]
    exact hD2_cont
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hD1 t).differentiableAt, by simp, ?_⟩
  rw [show deriv (isakovBump1D r) = D1 from funext fun t => (hD1 t).deriv]
  exact hD1_cd

lemma deriv_isakovBump1D_zero {r : ℝ} (hr : 0 < r) : deriv (isakovBump1D r) 0 = 0 := by
  have hev : isakovBump1D r =ᶠ[𝓝 (0 : ℝ)] fun t => (1 - (t / r) ^ 2) ^ 3 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa))
      fun t ht => by unfold isakovBump1D; exact ite_eq_left_iff.mpr fun h => absurd ht h
  rw [hev.deriv_eq]
  have h1 : HasDerivAt (fun s => 1 - (s / r) ^ 2) 0 0 := by
    have ha : HasDerivAt (fun s => s / r) (1 / r) 0 := (hasDerivAt_id 0).div_const r
    have hc : HasDerivAt (fun s => 1 - (s / r) ^ 2)
        (0 - (2 : ℕ) * ((0 : ℝ) / r) ^ (2 - 1) * (1 / r)) 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (ha.pow 2)
    refine hc.congr_deriv ?_; simp
  have h2 : HasDerivAt (fun t : ℝ => (1 - (t / r) ^ 2) ^ 3)
      ((3 : ℕ) * (1 - ((0 : ℝ) / r) ^ 2) ^ (3 - 1) * 0) 0 := h1.pow 3
  simpa using h2.deriv

/-- **Explicit Face-Peaked `C²` Conductivity Witness (`γ ≠ 1` RIGHT ON the Inaccessible Face
`Γ₀`!):**
`γ(x) = 1 + c * bump(L/2 - x 0, L/4) * bump(x 1, L/4) * bump(x 2, L/4)`.
- Peaked at `(L/2, 0, 0) ∈ Γ₀` with `γ(L/2, 0, 0) = 1 + c ≠ 1` (strictly violating any known
  collar on `Γ₀`!);
- Satisfies `∂₀ γ = 0` identically on `Γ₀` and `γ = 1` within `L/4` of all 5 accessible faces! -/
def isakovFacePeakedCond (L c : ℝ) (x : R3) : ℝ :=
  1 + c * isakovBump1D (L / 4) (L / 2 - x 0) * isakovBump1D (L / 4) (x 1) *
    isakovBump1D (L / 4) (x 2)

/-- **Non-Vacuous Face-Peaked Witness Theorem:**
For any `L > 0` and `c > 0`, `γ := isakovFacePeakedCond L c` satisfies:
1. `ContDiff ℝ 2 γ` and `1 ≤ γ x ≤ 1 + c` everywhere;
2. `γ(L/2, 0, 0) = 1 + c ≠ 1` (perturbation is non-trivial RIGHT ON the inaccessible face `Γ₀`,
   strictly outside every known-collar partial-data theorem!);
3. `HasAccessibleFacesCollar L (L / 4) γ` and `∂₀ γ = 0` on `Γ₀`;
4. `¬ HasEqualWeakH1IsakovFaceDtN γ (fun _ => 1)` (the local DtN map on `Γ × Γ` strictly
   distinguishes `γ` from `1` without touching `Γ₀`!);
5. `∃! u ∈ H1Box3 L` solving `div(γ ∇u) = 0` on the non-`C²` corner trace `cornerSqTrace L`. -/
theorem isakov_face_peaked_witness {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    let γ := isakovFacePeakedCond L c
    ContDiff ℝ 2 γ ∧
    (∀ x, 1 ≤ γ x ∧ γ x ≤ 1 + c) ∧
    γ (boxPoint b3 0 (L / 2) ![0, 0]) = 1 + c ∧
    HasAccessibleFacesCollar L (L / 4) γ ∧
    (∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0) ∧
    (∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x, 1 ≤ γ x ∧ γ x ≤ 1 + c),
      ¬ HasEqualWeakH1IsakovFaceDtN hL zero_lt_one hγ.continuous continuous_const hbnd
          (fun _ => ⟨le_rfl, by linarith⟩)) ∧
    (∃! u : H1Box3 L,
      u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)) ∈
        H10Box3 L hL ∧
      ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (isoMat3 γ) u e = 0) := by
  intro γ
  have hL4 : 0 < L / 4 := by positivity
  have hbp := contDiff_isakovBump1D hL4
  have hp0 : ContDiff ℝ 2 (fun x : R3 => L / 2 - x 0) :=
    contDiff_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ 2 (fun x : R3 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hp2 : ContDiff ℝ 2 (fun x : R3 => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hγ_cd : ContDiff ℝ 2 γ :=
    contDiff_const.add (((contDiff_const.mul (hbp.comp hp0)).mul (hbp.comp hp1)).mul (hbp.comp hp2))
  have hbnd : ∀ x, 1 ≤ γ x ∧ γ x ≤ 1 + c := fun x => by
    have b0 := isakovBump1D_bounds hL4 (t := L / 2 - x 0)
    have b1 := isakovBump1D_bounds hL4 (t := x 1)
    have b2 := isakovBump1D_bounds hL4 (t := x 2)
    have hprod_nn : 0 ≤ isakovBump1D (L / 4) (L / 2 - x 0) * isakovBump1D (L / 4) (x 1) *
        isakovBump1D (L / 4) (x 2) := mul_nonneg (mul_nonneg b0.1 b1.1) b2.1
    have hprod_le : isakovBump1D (L / 4) (L / 2 - x 0) * isakovBump1D (L / 4) (x 1) *
        isakovBump1D (L / 4) (x 2) ≤ 1 := by
      have h01 : isakovBump1D (L / 4) (L / 2 - x 0) * isakovBump1D (L / 4) (x 1) ≤ 1 := by
        nlinarith
      nlinarith
    dsimp only [γ, isakovFacePeakedCond]
    constructor <;> nlinarith
  have hpeak : γ (boxPoint b3 0 (L / 2) ![0, 0]) = 1 + c := by
    have hbp0 := boxPoint_0_apply (L / 2) ![0, 0]
    dsimp only [γ, isakovFacePeakedCond]
    rw [hbp0.1, hbp0.2.1, hbp0.2.2]
    simp [isakovBump1D_zero hL4]
  have hcol : HasAccessibleFacesCollar L (L / 4) γ := by
    intro x hx0 hcond
    dsimp only [γ, isakovFacePeakedCond]
    rcases hcond with h | h | h
    · rw [isakovBump1D_eq_zero_of_ge (by rw [abs_of_nonneg (by linarith)]; linarith)]
      ring
    · rw [isakovBump1D_eq_zero_of_ge (by linarith : L / 4 ≤ |x 1|)]
      ring
    · rw [isakovBump1D_eq_zero_of_ge (by linarith : L / 4 ≤ |x 2|)]
      ring
  have hnd : ∀ y : Fin 2 → ℝ, fderiv ℝ γ (boxPoint b3 0 (L / 2) y) (b3 0) = 0 := by
    intro y
    set x := boxPoint b3 0 (L / 2) y
    have hcurve : ∀ t : ℝ, γ (x + t • b3 0) =
        1 + (c * isakovBump1D (L / 4) (y 0) * isakovBump1D (L / 4) (y 1)) *
          isakovBump1D (L / 4) (-t) := fun t => by
      have hbp0 := boxPoint_0_apply (L / 2) y
      have hc0 : (x + t • b3 0) 0 = L / 2 + t := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbp0.1, b3_0_apply]; simp
      have hc1 : (x + t • b3 0) 1 = y 0 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbp0.2.1, b3_0_apply]; simp
      have hc2 : (x + t • b3 0) 2 = y 1 := by
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hbp0.2.2, b3_0_apply]; simp
      dsimp only [γ, isakovFacePeakedCond]
      rw [hc0, hc1, hc2, show L / 2 - (L / 2 + t) = -t by ring]; ring
    have hd_rhs : HasDerivAt (fun t : ℝ => γ (x + t • b3 0)) 0 (0 : ℝ) := by
      simp_rw [hcurve]
      have hb0 : HasDerivAt (fun t : ℝ => isakovBump1D (L / 4) (-t)) 0 (0 : ℝ) := by
        have h1 : HasDerivAt (isakovBump1D (L / 4)) 0 (-(0 : ℝ)) := by
          have hd := (hbp.differentiable (by norm_num) (0 : ℝ)).hasDerivAt
          rw [deriv_isakovBump1D_zero hL4] at hd
          simpa using hd
        have h2 : HasDerivAt (fun t : ℝ => isakovBump1D (L / 4) (-t)) (0 * (-1)) (0 : ℝ) :=
          h1.comp (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg
        simpa using h2
      have h3 : HasDerivAt
          (fun t : ℝ => 1 + (c * isakovBump1D (L / 4) (y 0) * isakovBump1D (L / 4) (y 1)) *
            isakovBump1D (L / 4) (-t))
          (0 + (c * isakovBump1D (L / 4) (y 0) * isakovBump1D (L / 4) (y 1)) * 0) (0 : ℝ) :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add
          (hb0.const_mul (c * isakovBump1D (L / 4) (y 0) * isakovBump1D (L / 4) (y 1)))
      simpa using h3
    have hd_lhs : HasDerivAt (fun t : ℝ => γ (x + t • b3 0)) (fderiv ℝ γ x (b3 0)) (0 : ℝ) := by
      have hlin : HasDerivAt (fun t : ℝ => x + t • b3 0) (b3 0) (0 : ℝ) := by
        have h1 := (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id (0 : ℝ)).smul_const (b3 0))
        rw [zero_add, one_smul] at h1; exact h1
      have hfd : HasFDerivAt γ (fderiv ℝ γ x) (x + (0 : ℝ) • b3 0) := by
        simpa using (hγ_cd.differentiable (by norm_num) x).hasFDerivAt
      convert hfd.comp_hasDerivAt (0 : ℝ) hlin; rfl
    exact hd_lhs.unique hd_rhs
  refine ⟨hγ_cd, hbnd, hpeak, hcol, hnd, ⟨hγ_cd, hbnd, ?_⟩, ?_⟩
  · intro hdtn
    have heq := isakov_partial_data_calderon_uniqueness_3D_H1 hL hL4 zero_lt_one hγ_cd
      contDiff_const (fun x => lt_of_lt_of_le zero_lt_one (hbnd x).1) (fun _ => zero_lt_one)
      hbnd (fun _ => ⟨le_rfl, by linarith⟩) hcol (fun _ _ _ => rfl)
      hnd (fun y => by rw [fderiv_const_apply]; simp) hdtn
    have hmem : boxPoint b3 0 (L / 2) ![0, 0] ∈ closedBox3 L := by
      rw [mem_closedBox3_iff]
      intro j
      have hbp0 := boxPoint_0_apply (L / 2) ![0, 0]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · rw [hbp0.1]; exact ⟨by linarith, le_rfl⟩
      · rw [hbp0.2.1]; simp only [Matrix.cons_val_zero]; exact ⟨by linarith, by linarith⟩
      · rw [hbp0.2.2]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
        exact ⟨by linarith, by linarith⟩
    have h1 := heq _ hmem
    rw [hpeak] at h1
    linarith
  · exact exists_unique_weakAnisoDirichletLift hL zero_lt_one (continuous_isoMat3 hγ_cd.continuous)
      (isAnisoElliptic_isoMat3 hbnd)
      (embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by simp)))

/-- Helper: a `C²` function `p` with `div(M₀ ∇p) = 0` everywhere is its own weak `H¹(Q_L)`
`M₀`-harmonic Dirichlet lift (proved in 6 lines via `h1AnisoBilin_embH1_eq_neg_div`!). -/
private lemma weakAnisoDirichletLiftMeas_of_const_harmonic {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    {p : R3 → ℝ} (hp : ContDiff ℝ 2 p)
    (hdiv0 : ∀ x : R3, divAnisoOpR (fun _ => M₀) p x = 0) :
    weakAnisoDirichletLiftMeas hL hc_min (isMeasurableAnisoElliptic_const hM_sym hM_ell)
        (embH1 L hL p (hp.of_le (by norm_num))) =
      embH1 L hL p (hp.of_le (by norm_num)) := by
  symm
  refine weakAnisoDirichletLiftMeas_unique hL hc_min
    (isMeasurableAnisoElliptic_const hM_sym hM_ell)
    (by rw [sub_self]; exact (H10Box3 L hL).zero_mem) fun e he => ?_
  have h := h1AnisoBilin_embH1_eq_neg_div hL hc_min (A := fun _ => M₀)
    (fun _ _ => contDiff_const) (fun _ => ⟨hM_sym, hM_ell⟩) hp he
  rw [h]
  simp [hdiv0]

/-- Helper: a symmetric PSD `3 × 3` matrix vanishing on three linearly independent vectors
is `0`. -/
private lemma eq_zero_of_isSymm_psd_three_basis {D : Matrix (Fin 3) (Fin 3) ℝ}
    (hS : D.IsSymm) (hpsd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (D.mulVec v))
    {v0 v1 v2 : Fin 3 → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hv0 : v0 = ![1, 0, 0])
    (hv1 : ∃ a : ℝ, v1 = ![a, t, 0])
    (hv2 : ∃ b : ℝ, v2 = ![b, 0, t])
    (h0 : dotProduct v0 (D.mulVec v0) = 0)
    (h1 : dotProduct v1 (D.mulVec v1) = 0)
    (h2 : dotProduct v2 (D.mulVec v2) = 0) : D = 0 := by
  have hker : ∀ u : Fin 3 → ℝ, dotProduct u (D.mulVec u) = 0 →
      ∀ w : Fin 3 → ℝ, dotProduct w (D.mulVec u) = 0 := by
    intro u hu w
    have hquad : ∀ s : ℝ,
        0 ≤ 2 * s * dotProduct w (D.mulVec u) + s ^ 2 * dotProduct w (D.mulVec w) := fun s => by
      have hv := hpsd (u + s • w)
      have hsym_uw : dotProduct u (D.mulVec w) = dotProduct w (D.mulVec u) := by
        rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hS.eq]
      have hexp : dotProduct (u + s • w) (D.mulVec (u + s • w)) =
          dotProduct u (D.mulVec u) + 2 * s * dotProduct w (D.mulVec u) +
            s ^ 2 * dotProduct w (D.mulVec w) := by
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
          dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hsym_uw]
        ring
      rw [hexp, hu, zero_add] at hv
      exact hv
    by_contra hne
    set α := dotProduct w (D.mulVec u)
    set β := dotProduct w (D.mulVec w)
    have hβ : 0 ≤ β := hpsd w
    have hchoice := hquad (-α / (β + 1))
    have hbp : 0 < β + 1 := by linarith
    have halg : 2 * (-α / (β + 1)) * α + (-α / (β + 1)) ^ 2 * β =
        -(α ^ 2 * (β + 2) / (β + 1) ^ 2) := by field_simp [hbp.ne']; ring
    rw [halg] at hchoice
    have hpos : 0 < α ^ 2 * (β + 2) / (β + 1) ^ 2 :=
      div_pos (mul_pos (sq_pos_of_ne_zero hne) (by linarith)) (sq_pos_of_pos hbp)
    linarith
  have hD0 : ∀ i : Fin 3, D i 0 = 0 := fun i => by
    have hk := hker v0 h0 (Pi.single i 1)
    rw [hv0] at hk
    fin_cases i <;> simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hk
  obtain ⟨a, rfl⟩ := hv1
  obtain ⟨b, rfl⟩ := hv2
  have hD1 : ∀ i : Fin 3, D i 1 = 0 := fun i => by
    have hk := hker ![a, t, 0] h1 (Pi.single i 1)
    fin_cases i <;> (
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hD0] at hk
      exact hk.resolve_right ht)
  have hD2 : ∀ i : Fin 3, D i 2 = 0 := fun i => by
    have hk := hker ![b, 0, t] h2 (Pi.single i 1)
    fin_cases i <;> (
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hD0] at hk
      exact hk.resolve_right ht)
  ext i j
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact hD0 i
  · exact hD1 i
  · exact hD2 i

/-- **Unconditional 3D Measurable `L∞` Anisotropic Local-Data Monotone Uniqueness on `Γ × Γ`
(ZERO Regularity, ZERO Known Collar on `Γ₀`, ZERO Normal-Derivative Condition on `Γ₀`!):**
For ANY constant symmetric positive-definite `3×3` matrix `M₀` and ANY merely measurable `L∞`
uniformly elliptic symmetric matrix field `A₂ ⪰ M₀` a.e. on `Q_L` (discontinuous right up to `Γ₀`!),
local partial-data weak `H¹(Q_L)` DtN equality `HasEqualWeakH1MeasIsakovFaceDtN` on `Γ × Γ` forces
**`A₂ =ᵐ[μBox3 L] fun _ => M₀`**! -/
theorem isakov_face_measurable_aniso_monotone_ge_const_bg_3D_H1 {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
    (hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
      dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v (M₀.mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    (hdtn : HasEqualWeakH1MeasIsakovFaceDtN hL hc_min
      (isMeasurableAnisoElliptic_const hM_sym hM_ell) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => M₀ := by
  have hE0 := isMeasurableAnisoElliptic_const (L := L) hM_sym hM_ell
  have hM00_pos : 0 < M₀ 0 0 := by
    have h := (hM_ell ![1, 0, 0]).1
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three] at h
    linarith
  let p0 : R3 → ℝ := fun x => x 0 - L / 2
  let p1 : R3 → ℝ := fun x => (x 0 - L / 2) * x 1 - (M₀ 0 1 / M₀ 0 0) * (x 0 - L / 2) ^ 2
  let p2 : R3 → ℝ := fun x => (x 0 - L / 2) * x 2 - (M₀ 0 2 / M₀ 0 0) * (x 0 - L / 2) ^ 2
  have hc0 : ContDiff ℝ 2 (fun x : R3 => x 0 - L / 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.sub contDiff_const
  have hc1 : ContDiff ℝ 2 (fun x : R3 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have hc2 : ContDiff ℝ 2 (fun x : R3 => x 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  have hp0_cd : ContDiff ℝ 2 p0 := hc0
  have hp1_cd : ContDiff ℝ 2 p1 := (hc0.mul hc1).sub (contDiff_const.mul (hc0.pow 2))
  have hp2_cd : ContDiff ℝ 2 p2 := (hc0.mul hc2).sub (contDiff_const.mul (hc0.pow 2))
  have hvan0 : VanishesPosFace0 L p0 := fun y _ => by
    dsimp only [p0]; rw [(boxPoint_0_apply (L / 2) y).1, sub_self]
  have hvan1 : VanishesPosFace0 L p1 := fun y _ => by
    dsimp only [p1]; rw [(boxPoint_0_apply (L / 2) y).1, sub_self]; ring
  have hvan2 : VanishesPosFace0 L p2 := fun y _ => by
    dsimp only [p2]; rw [(boxPoint_0_apply (L / 2) y).1, sub_self]; ring
  have hgrad_p0 : ∀ x : R3, gradVec p0 x = ![1, 0, 0] := fun x => by
    have hfd : HasFDerivAt p0 (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.sub_const (L / 2)
    ext k; unfold gradVec; rw [hfd.fderiv]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp
  have hgrad_p1 : ∀ x : R3,
      gradVec p1 x = ![x 1 - 2 * (M₀ 0 1 / M₀ 0 0) * (x 0 - L / 2), x 0 - L / 2, 0] := fun x => by
    let e0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let e1 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    have h0 : HasFDerivAt (fun z : R3 => z 0 - L / 2) e0 x := e0.hasFDerivAt.sub_const (L / 2)
    have hsq : HasFDerivAt (fun z : R3 => (z 0 - L / 2) ^ 2) ((2 * (x 0 - L / 2)) • e0) x := by
      have h := (hasDerivAt_pow 2 (x 0 - L / 2)).hasFDerivAt.comp x h0
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul]; ring)
    have hfd : HasFDerivAt p1
        (((x 0 - L / 2) • e1 + x 1 • e0) - (M₀ 0 1 / M₀ 0 0) • ((2 * (x 0 - L / 2)) • e0)) x :=
      (h0.mul e1.hasFDerivAt).sub (hsq.const_mul (M₀ 0 1 / M₀ 0 0))
    ext k; unfold gradVec; rw [hfd.fderiv]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [e0, e1, smul_eq_mul]; ring
  have hgrad_p2 : ∀ x : R3,
      gradVec p2 x = ![x 2 - 2 * (M₀ 0 2 / M₀ 0 0) * (x 0 - L / 2), 0, x 0 - L / 2] := fun x => by
    let e0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let e2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have h0 : HasFDerivAt (fun z : R3 => z 0 - L / 2) e0 x := e0.hasFDerivAt.sub_const (L / 2)
    have hsq : HasFDerivAt (fun z : R3 => (z 0 - L / 2) ^ 2) ((2 * (x 0 - L / 2)) • e0) x := by
      have h := (hasDerivAt_pow 2 (x 0 - L / 2)).hasFDerivAt.comp x h0
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [smul_eq_mul]; ring)
    have hfd : HasFDerivAt p2
        (((x 0 - L / 2) • e2 + x 2 • e0) - (M₀ 0 2 / M₀ 0 0) • ((2 * (x 0 - L / 2)) • e0)) x :=
      (h0.mul e2.hasFDerivAt).sub (hsq.const_mul (M₀ 0 2 / M₀ 0 0))
    ext k; unfold gradVec; rw [hfd.fderiv]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [e0, e2, smul_eq_mul]; ring
  have hdiv_p0 : ∀ x : R3, divAnisoOpR (fun _ => M₀) p0 x = 0 := fun x => by
    unfold divAnisoOpR
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    have hconst : (fun z : R3 => M₀ i j * gradVec p0 z j) =
        fun _ => M₀ i j * (![1, 0, 0] : Fin 3 → ℝ) j := funext fun z => by rw [hgrad_p0 z]
    change fderiv ℝ (fun z : R3 => M₀ i j * gradVec p0 z j) x (EuclideanSpace.single i 1) = 0
    rw [hconst, fderiv_const_apply]; simp
  have hdiv_p1 : ∀ x : R3, divAnisoOpR (fun _ => M₀) p1 x = 0 := fun x => by
    unfold divAnisoOpR
    let e0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let e1 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
    have hterm : ∀ (i j : Fin 3),
        fderiv ℝ (fun z : R3 => M₀ i j * gradVec p1 z j) x (EuclideanSpace.single i 1) =
          if j = 0 then
            (if i = 1 then M₀ 1 0
             else if i = 0 then -2 * M₀ 0 0 * (M₀ 0 1 / M₀ 0 0) else 0)
          else if j = 1 then (if i = 0 then M₀ 0 1 else 0)
          else 0 := fun i j => by
      simp_rw [hgrad_p1]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · have hfd : HasFDerivAt
            (fun z : R3 => M₀ i 0 * (z 1 - 2 * (M₀ 0 1 / M₀ 0 0) * (z 0 - L / 2)))
            (M₀ i 0 • (e1 - (2 * (M₀ 0 1 / M₀ 0 0)) • e0)) x :=
          (e1.hasFDerivAt.sub
            ((e0.hasFDerivAt.sub_const (L / 2)).const_mul (2 * (M₀ 0 1 / M₀ 0 0)))).const_mul _
        change fderiv ℝ (fun z : R3 => M₀ i 0 * (z 1 - 2 * (M₀ 0 1 / M₀ 0 0) * (z 0 - L / 2))) x
          (EuclideanSpace.single i 1) = _
        rw [hfd.fderiv]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          simp [e0, e1, smul_eq_mul]; ring
      · have hfd : HasFDerivAt (fun z : R3 => M₀ i 1 * (z 0 - L / 2)) (M₀ i 1 • e0) x :=
          (e0.hasFDerivAt.sub_const (L / 2)).const_mul _
        change fderiv ℝ (fun z : R3 => M₀ i 1 * (z 0 - L / 2)) x
          (EuclideanSpace.single i 1) = _
        rw [hfd.fderiv]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [e0]
      · change fderiv ℝ (fun _ : R3 => M₀ i 2 * 0) x (EuclideanSpace.single i 1) = _
        rw [fderiv_const_apply]; simp
    have hsym01 : M₀ 1 0 = M₀ 0 1 := by
      have := congrFun (congrFun hM_sym 0) 1; simpa [Matrix.transpose_apply] using this
    change ∑ i : Fin 3, ∑ j : Fin 3,
        fderiv ℝ (fun z : R3 => M₀ i j * gradVec p1 z j) x (EuclideanSpace.single i 1) = 0
    simp_rw [hterm]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide, hsym01]
    field_simp [hM00_pos.ne']; ring
  have hdiv_p2 : ∀ x : R3, divAnisoOpR (fun _ => M₀) p2 x = 0 := fun x => by
    unfold divAnisoOpR
    let e0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
    let e2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
    have hterm : ∀ (i j : Fin 3),
        fderiv ℝ (fun z : R3 => M₀ i j * gradVec p2 z j) x (EuclideanSpace.single i 1) =
          if j = 0 then
            (if i = 2 then M₀ 2 0
             else if i = 0 then -2 * M₀ 0 0 * (M₀ 0 2 / M₀ 0 0) else 0)
          else if j = 2 then (if i = 0 then M₀ 0 2 else 0)
          else 0 := fun i j => by
      simp_rw [hgrad_p2]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · have hfd : HasFDerivAt
            (fun z : R3 => M₀ i 0 * (z 2 - 2 * (M₀ 0 2 / M₀ 0 0) * (z 0 - L / 2)))
            (M₀ i 0 • (e2 - (2 * (M₀ 0 2 / M₀ 0 0)) • e0)) x :=
          (e2.hasFDerivAt.sub
            ((e0.hasFDerivAt.sub_const (L / 2)).const_mul (2 * (M₀ 0 2 / M₀ 0 0)))).const_mul _
        change fderiv ℝ (fun z : R3 => M₀ i 0 * (z 2 - 2 * (M₀ 0 2 / M₀ 0 0) * (z 0 - L / 2))) x
          (EuclideanSpace.single i 1) = _
        rw [hfd.fderiv]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;>
          simp [e0, e2, smul_eq_mul]; ring
      · change fderiv ℝ (fun _ : R3 => M₀ i 1 * 0) x (EuclideanSpace.single i 1) = _
        rw [fderiv_const_apply]; simp
      · have hfd : HasFDerivAt (fun z : R3 => M₀ i 2 * (z 0 - L / 2)) (M₀ i 2 • e0) x :=
          (e0.hasFDerivAt.sub_const (L / 2)).const_mul _
        change fderiv ℝ (fun z : R3 => M₀ i 2 * (z 0 - L / 2)) x
          (EuclideanSpace.single i 1) = _
        rw [hfd.fderiv]
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp [e0]
    have hsym02 : M₀ 2 0 = M₀ 0 2 := by
      have := congrFun (congrFun hM_sym 0) 2; simpa [Matrix.transpose_apply] using this
    change ∑ i : Fin 3, ∑ j : Fin 3,
        fderiv ℝ (fun z : R3 => M₀ i j * gradVec p2 z j) x (EuclideanSpace.single i 1) = 0
    simp_rw [hterm]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [↓reduceIte, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide, hsym02]
    field_simp [hM00_pos.ne']; ring
  have hzero_ae : ∀ (p : R3 → ℝ) (hp : ContDiff ℝ 2 p), VanishesPosFace0 L p →
      (∀ x, divAnisoOpR (fun _ => M₀) p x = 0) →
      ∀ᵐ x ∂(μBox3 L), dotProduct (gradVec p x) ((A₂ x - M₀).mulVec (gradVec p x)) = 0 := by
    intro p hp hvan hdiv0
    have hp1 : ContDiff ℝ 1 p := hp.of_le (by norm_num)
    have hlift0 := weakAnisoDirichletLiftMeas_of_const_harmonic hL hc_min hM_sym hM_ell hp hdiv0
    have hB0 := (weakAnisoDirichletLiftMeas_eq_and_diff_zero_of_mono hL hc_min hE0 hE₂ hmono
      (hdtn p p hp hp hvan hvan)).2
    rw [hlift0, h1AnisoBilin_embH1 hL (fun x => A₂ x - M₀) hp1 hp1] at hB0
    unfold anisoWeakBilin anisoWeakEnergy at hB0
    have hint : Integrable (fun x => dotProduct (gradVec p x) ((A₂ x - M₀).mulVec (gradVec p x)))
        (μBox3 L) := by
      have hi1 := integrable_h1AnisoBilin_integrand_meas hL hc_min hE₂
        (embH1 L hL p hp1) (embH1 L hL p hp1)
      have hi2 := integrable_h1AnisoBilin_integrand_meas hL hc_min hE0
        (embH1 L hL p hp1) (embH1 L hL p hp1)
      refine (hi1.sub hi2).congr ?_
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hp1)).coeFn_toLp] with x hx
      change dotProduct (fun i : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hp1)).toLp (jet4 p) x) i.succ)
          ((A₂ x).mulVec (fun j : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hp1)).toLp (jet4 p) x) j.succ)) -
        dotProduct (fun i : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hp1)).toLp (jet4 p) x) i.succ)
          (M₀.mulVec (fun j : Fin 3 =>
            ((memLp_two_μBox3_of_continuous L (continuous_jet4 hp1)).toLp (jet4 p) x) j.succ)) =
        dotProduct (gradVec p x) ((A₂ x - M₀).mulVec (gradVec p x))
      rw [hx]
      dsimp only [jet4, WithLp.ofLp_toLp, Fin.cases_succ]
      rw [Matrix.sub_mulVec, dotProduct_sub]
    have hnn : 0 ≤ᵐ[μBox3 L]
        fun x => dotProduct (gradVec p x) ((A₂ x - M₀).mulVec (gradVec p x)) := by
      filter_upwards [hmono] with x hx
      dsimp only [Pi.zero_apply]
      rw [Matrix.sub_mulVec, dotProduct_sub]
      linarith [hx (gradVec p x)]
    exact (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp hB0
  have hae0 := hzero_ae p0 hp0_cd hvan0 hdiv_p0
  have hae1 := hzero_ae p1 hp1_cd hvan1 hdiv_p1
  have hae2 := hzero_ae p2 hp2_cd hvan2 hdiv_p2
  have hae_ne : ∀ᵐ x ∂(μBox3 L), x 0 - L / 2 ≠ 0 := by
    have hnull : volume {x : R3 | x 0 - L / 2 = 0} = 0 := by
      have hpre : {x : R3 | x 0 - L / 2 = 0} =
          (fun x : R3 => x - (L / 2) • b3 0) ⁻¹' {y : R3 | y 0 = 0} := by
        ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        have : (x - (L / 2) • b3 0) 0 = x 0 - L / 2 := by
          rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, b3_0_apply]; simp
        rw [this]
      have hmeas0 : MeasurableSet {y : R3 | y 0 = 0} :=
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          continuous_const).measurableSet
      rw [hpre, (measurePreserving_sub_right volume ((L / 2) • b3 0)).measure_preimage
        hmeas0.nullMeasurableSet]
      exact volume_hyperplane_zero
    rw [ae_iff]
    refine le_antisymm ?_ bot_le
    calc μBox3 L {x : R3 | ¬ x 0 - L / 2 ≠ 0}
        ≤ volume {x : R3 | ¬ x 0 - L / 2 ≠ 0} := Measure.restrict_le_self _
      _ = volume {x : R3 | x 0 - L / 2 = 0} := by congr 1; ext x; simp
      _ = 0 := hnull
  filter_upwards [hE₂.2, hmono, hae0, hae1, hae2, hae_ne] with x hx hmx h0 h1 h2 hne
  have hD_sym : (A₂ x - M₀).IsSymm := hx.1.sub hM_sym
  have hD_psd : ∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v ((A₂ x - M₀).mulVec v) := fun v => by
    rw [Matrix.sub_mulVec, dotProduct_sub]; linarith [hmx v]
  exact sub_eq_zero.mp (eq_zero_of_isSymm_psd_three_basis hD_sym hD_psd hne
    (hgrad_p0 x) ⟨_, hgrad_p1 x⟩ ⟨_, hgrad_p2 x⟩ h0 h1 h2)

/-- **Grand Capstone (AH67): Isakov (2007) Flat-Face Reflection Partial-Data 3D Calderón
Uniqueness Without Known Collar on `Γ₀`:**
bundles all three pillars in one self-contained theorem:
1. Unconditional `C²` partial-data uniqueness on `Q_L` (including right on `Γ₀`) from local weak
   `H¹(Q_L)` DtN equality on `Γ × Γ` with **ZERO known collar on `Γ₀`**, **ZERO monotonicity**,
   **ZERO smallness**, and **ZERO `C²` solver assumption**;
2. Explicit non-vacuous face-peaked `C²` witness `isakovFacePeakedCond` with
   `γ(L/2, 0, 0) = 1 + c ≠ 1` strictly distinguished from `1` by its local DtN map on `Γ × Γ`
   and uniquely solvable on `cornerSqTrace L`;
3. Unconditional measurable `L∞` anisotropic local-data monotone uniqueness at any constant SPD
   background `M₀` with **ZERO regularity, ZERO collar, and ZERO normal-derivative condition on
   `Γ₀`**. -/
theorem isakov_partial_data_calderon_3D_capstone :
    (∀ {L δ c_min C_max : ℝ} (hL : 0 < L), 0 < δ → (hc_min : 0 < c_min) →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂),
        (∀ x, 0 < γ₁ x) → (∀ x, 0 < γ₂ x) →
        ∀ (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
          (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
          HasAccessibleFacesCollar L δ γ₁ → HasAccessibleFacesCollar L δ γ₂ →
          (∀ y : Fin 2 → ℝ, fderiv ℝ γ₁ (boxPoint b3 0 (L / 2) y) (b3 0) = 0) →
          (∀ y : Fin 2 → ℝ, fderiv ℝ γ₂ (boxPoint b3 0 (L / 2) y) (b3 0) = 0) →
          HasEqualWeakH1IsakovFaceDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ →
          ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x) ∧
    (∀ {L c : ℝ} (hL : 0 < L) (hc : 0 < c),
      let γ := isakovFacePeakedCond L c
      γ (boxPoint b3 0 (L / 2) ![0, 0]) = 1 + c ∧
      (∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x, 1 ≤ γ x ∧ γ x ≤ 1 + c),
        ¬ HasEqualWeakH1IsakovFaceDtN hL zero_lt_one hγ.continuous continuous_const hbnd
            (fun _ => ⟨le_rfl, by linarith⟩))) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
      {M₀ : Matrix (Fin 3) (Fin 3) ℝ} (hM_sym : M₀.IsSymm)
      (hM_ell : ∀ v : Fin 3 → ℝ,
        c_min * (∑ i : Fin 3, v i ^ 2) ≤ dotProduct v (M₀.mulVec v) ∧
        dotProduct v (M₀.mulVec v) ≤ C_max * (∑ i : Fin 3, v i ^ 2))
      {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
      (∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
        dotProduct v (M₀.mulVec v) ≤ dotProduct v ((A₂ x).mulVec v)) →
      HasEqualWeakH1MeasIsakovFaceDtN hL hc_min
        (isMeasurableAnisoElliptic_const hM_sym hM_ell) hE₂ →
      A₂ =ᵐ[μBox3 L] fun _ => M₀) :=
  ⟨fun {_L _δ _c_min _C_max} hL hδ hc_min {_γ₁ _γ₂} hγ₁ hγ₂ hp₁ hp₂ hb₁ hb₂
        hcol₁ hcol₂ hnd₁ hnd₂ hdtn =>
      isakov_partial_data_calderon_uniqueness_3D_H1 hL hδ hc_min hγ₁ hγ₂ hp₁ hp₂ hb₁ hb₂
        hcol₁ hcol₂ hnd₁ hnd₂ hdtn,
   fun {_L _c} hL hc => ⟨(isakov_face_peaked_witness hL hc).2.2.1,
      (isakov_face_peaked_witness hL hc).2.2.2.2.2.1⟩,
   fun {_L _c_min _C_max} hL hc_min {_M₀} hMs hMe {_A₂} hE₂ hmono hdtn =>
      isakov_face_measurable_aniso_monotone_ge_const_bg_3D_H1 hL hc_min hMs hMe hE₂ hmono hdtn⟩

end WitnessMeasurableMonotoneAndCapstone

end MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D
