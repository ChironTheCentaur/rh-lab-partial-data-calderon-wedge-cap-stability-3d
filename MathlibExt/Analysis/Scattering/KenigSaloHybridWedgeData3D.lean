/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

/-!
# AH77 Uniqueness From Wedge-Class Single-Face Data (`AH95` copy of `AH77`)

**This file is a copy of `KenigSaloHybridSingleFaceNoCollar3D.lean` (`AH77`, atlas-lean PR #1044,
head `1ed4ecf891`) with ONE change:** the data hypothesis `HasEqualWeakH1SingleFaceDtN` (all `C²`
Dirichlet data `g`) is replaced throughout by the weaker `HasEqualWeakH1SingleFaceWedgeDtN`
(only `g` vanishing on the planes `{x 1 = -L/2}`, `{x 2 = -L/2}`), and the one place that uses
the data (`hweak_gen` in `wedge_forward_lift_approx_L2_3D`) now carries those two vanishing facts,
which its callers already had (`hgre_f1`, `hgre_f2`, `hgim_f1`, `hgim_f2`). It is a copy rather than
an import because `AH77`'s proof chain runs through `private` lemmas. `diff` against the `AH77`
file shows the whole change; the remaining text below is `AH77`'s own description, and the
names in it now live in namespace `KenigSaloHybridWedgeData3D`.

Scope carried over from `AH77`: `C²` isotropic conductivities with `∂₁ γ = 0` on `{x 1 = -L/2}`
and `∂₂ γ = 0` on `{x 2 = -L/2}` (needed for the `C²` even reflection) and `γ = 1` near the four
other faces (`HasWedgeCollar`).

## Original `AH77` header: Kenig–Salo (2013) Hybrid Single-Face No-Collar 3D Calderón Uniqueness

Formalizes **100% unconditional, zero-hypothesis Kenig–Salo (2013, *Anal. PDE* 6)** hybrid
single-face (`1/6`-boundary, 83.3% unmeasured!) 3D Calderón global uniqueness in the non-vacuous
weak Hilbert Sobolev space `H¹(Q_L)` with **ZERO known collar** on two adjacent flat unmeasured
faces `{x 1 = -L/2}` and `{x 2 = -L/2}` (and their intersection edge `{x 1 = -L/2, x 2 = -L/2}`!).

## Architecture

1. **Section 1 — Shifted-Pole 3-Opposite-Face KSU Carleman Estimate on `Q_L`:**
   - Places the logarithmic pole at `wedgePole a L = (a, -L/2, -L/2)` (`AH75`), where
     `(x - x_*) · ν = 0` identically on both reflected faces `{x 1 = -L/2}` and `{x 2 = -L/2}`,
     `(x - x_*) · ν ≥ L > 0` on all three opposite unmeasured faces `{x 0 = -L/2}`, `{x 1 = +L/2}`,
     `{x 2 = +L/2}`, and `(x - x_*) · ν = -(a - L/2) < 0` ONLY on the single measured front face
     `{x 0 = +L/2}`.
   - Proves `wedge_carleman_identity_3D_real` and `wedge_carleman_estimate_3D_complex` with full
     `L * τ` coercivity on the three opposite faces and ZERO boundary terms on the two reflected
     no-collar faces.
2. **Section 2 — Non-Stationary-Phase Cross-Term Cancellation (`ℤ/2 × ℤ/2` Reflections):**
   - For the 3 nontrivial group elements `S₁, S₂, S₁₂` acting on `y = x + wedgeShift L`, proves
     `0 < ∑ j, (dR3 j (ksuPsi - ksuPsi ∘ S_g) y)²` EVERYWHERE on `closedBox3 (2 L)` for every
     unit direction `(c, s) ∈ S¹` with `c ≠ 0` and `s ≠ 0` (`wedge_phase_grad_pos_S1`, `_S2`,
     `_S12`).
   - Proves `oscillatory_integral_tendsto_zero_of_nonstat_phase` (via `mollify3D` approximation +
     1-step integration by parts, requiring ONLY `Continuous f`), eliminating ALL three reflected
     CGO cross terms as `τ → ∞` with zero extra regularity beyond `ContDiff ℝ 2 γ`.
3. **Section 3 — Shifted-Pole Dual CGO Face Traces & Wedge-Collar Weak `H¹` Liouville Lift:**
   - Proves the general 3D slice trace inequality `slice_trace_L2_le_3D`, controls all 3 opposite
     faces uniformly via `ksu_caccioppoli_grad_bound_3D`, and proves the no-collar weak `H¹`
     Liouville pairing `weak_liouville_pairing_H1_wedge_collar` for tests vanishing on the 5
     unmeasured faces.
4. **Section 4 — Unconditional Hybrid Single-Face No-Collar 3D Calderón Uniqueness:**
   - Combines Sections 1–3 with `ℤ/2 × ℤ/2` antisymmetrized forward & dual KSU CGOs on `Q_{4L}`,
     density of `{(c, s) ∈ S¹ : c ≠ 0 ∧ s ≠ 0}`, and `AH70`'s gnomonic-log-radial moment-Fourier
     inversion to prove `kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1`: equal single-face
     weak `H¹(Q_L)` DtN maps imply `γ₁ = γ₂` everywhere on `closedBox3 L`, including right on both
     unmeasured no-collar faces `{x 1 = -L/2}` and `{x 2 = -L/2}` and their intersection edge!
5. **Section 5 — Concrete Non-Vacuous Wedge-Peaked Witness & Grand Capstone:**
   - Constructs `wedgePeakedCond L c` (`C^∞`, `1 ≤ γ ≤ 1 + c`, `HasWedgeCollar L (L / 4)`,
     `∂₁ γ = 0` on `{x 1 = -L/2}`, `∂₂ γ = 0` on `{x 2 = -L/2}`), proving
     `γ(0, -L/2, -L/2) = 1 + c ≠ 1`
     (strictly outside `AH70`'s interior-ball collar!) and bundling
     `kenig_salo_hybrid_single_face_no_collar_3D_capstone`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.KenigSaloHybridWedgeData3D

open MeasureTheory Filter Topology Real Laplacian ContinuousLinearMap
open scoped BigOperators RealInnerProductSpace ENNReal ComplexConjugate FourierTransform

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
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.RoughCalderon3D
open MathlibExt.Analysis.Scattering.RoughContrastBoxDuality
open MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

/-! ## Section 0: the wedge-class single-face data predicate (`AH95`)

`HasEqualWeakH1SingleFaceWedgeDtN` is `KSUSingleFaceCalderon3D.HasEqualWeakH1SingleFaceDtN`
restricted to Dirichlet data `g` that vanish on the two wedge planes `{x 1 = -L/2}` and
`{x 2 = -L/2}`. It is the only form in which the `AH77` proof uses the data (in
`wedge_forward_lift_approx_L2_3D`, whose sources `Re u₁, Im u₁` vanish there), and it is the form
`AH88W` (`WedgeFreeCollarPatchCalderon3D`) delivers from tiny front-face patches. Everything
below is `AH77`'s file (`KenigSaloHybridSingleFaceNoCollar3D`, atlas-lean PR #1044) with the
data predicate replaced by this weaker one; the proofs are unchanged except where that one
call is made. -/

/-- **Wedge-class single-face weak `H¹(Q_L)` DtN equality:** the conormal DtN pairings agree for
every `C²` Dirichlet datum `g` vanishing on both wedge planes and every `C²` test `φ` vanishing on
the five unmeasured faces. -/
def HasEqualWeakH1SingleFaceWedgeDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    (∀ x : R3, x 1 = -L / 2 → g x = 0) → (∀ x : R3, x 2 = -L / 2 → g x = 0) →
    VanishesFiveUnmeasuredFaces3D L φ →
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num)))

/-- The original (all-`g`) single-face data imply the wedge-class data. -/
theorem hasEqualWeakH1SingleFaceWedgeDtN_of_singleFace {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    {hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max} {hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max}
    (h : HasEqualWeakH1SingleFaceDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂) :
    HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ :=
  fun g φ hg hφ _ _ hφ5 => h g φ hg hφ hφ5

/-! ## Section 1: Shifted-Pole 3-Opposite-Face KSU Carleman Estimate on `Q_L` -/

section WedgeCarlemanOnCube

private lemma e3_apply (j k : Fin 3) : (e3 j) k = if k = j then 1 else 0 := by
  simp [e3, EuclideanSpace.basisFun_apply]

private lemma inner_e3_apply (j : Fin 3) (x : R3) : ⟪e3 j, x⟫ = x j := by
  simp [e3, EuclideanSpace.inner_single_left]

private lemma mem_closedBox3_iff {L : ℝ} {x : R3} :
    x ∈ closedBox3 L ↔ ∀ j : Fin 3, |x j| ≤ L / 2 := by
  unfold closedBox3
  constructor
  · rintro ⟨c, hc, rfl⟩ j
    have h1 := hc j (Set.mem_univ j)
    have h2 : boxCoordEquiv e3 c j = c j := by
      have hi := boxCoordEquiv_inner e3 c j
      rwa [inner_e3_apply] at hi
    rw [h2]; exact abs_le.mpr ⟨by linarith [h1.1], h1.2⟩
  · intro hx
    refine ⟨fun j => x j, fun j _ => ?_, ?_⟩
    · have hj := abs_le.mp (hx j)
      exact ⟨by linarith [hj.1], hj.2⟩
    · ext j
      have hi := boxCoordEquiv_inner e3 (fun i => x i) j
      rwa [inner_e3_apply] at hi

private lemma boxPoint_e3_apply_same (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) :
    boxPoint e3 j s y j = s := by
  rw [← inner_e3_apply, boxPoint_inner_same]

private lemma boxPoint_e3_apply_succAbove (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) (k : Fin 2) :
    boxPoint e3 j s y (j.succAbove k) = y k := by
  rw [← inner_e3_apply, boxPoint_inner_succAbove]

private lemma dR3_const (c : ℝ) (j : Fin 3) (x : R3) : dR3 j (fun _ => c) x = 0 := by
  unfold dR3; rw [fderiv_const_apply]; simp

private lemma dR3_add {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z + g z) x = dR3 j f x + dR3 j g x := by
  unfold dR3
  have h := hf.hasFDerivAt.add hg.hasFDerivAt
  change fderiv ℝ (f + g) x (e3 j) = _
  rw [h.fderiv]; simp

private lemma dR3_sub {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z - g z) x = dR3 j f x - dR3 j g x := by
  unfold dR3
  have h := hf.hasFDerivAt.sub hg.hasFDerivAt
  change fderiv ℝ (f - g) x (e3 j) = _
  rw [h.fderiv]; simp

private lemma dR3_const_mul (c : ℝ) {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (j : Fin 3) : dR3 j (fun z => c * f z) x = c * dR3 j f x := by
  unfold dR3
  have h := hf.hasFDerivAt.const_mul c
  rw [h.fderiv]; simp

private lemma dR3_mul {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    dR3 j (fun z => f z * g z) x = dR3 j f x * g x + f x * dR3 j g x := by
  unfold dR3
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change fderiv ℝ (f * g) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul, add_comm, mul_comm]

private lemma dR3_pow {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (n : ℕ) (j : Fin 3) :
    dR3 j (fun z => f z ^ n) x = (n : ℝ) * f x ^ (n - 1) * dR3 j f x := by
  unfold dR3
  have h := (hasDerivAt_pow n (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ ((fun t : ℝ => t ^ n) ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_inv {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0)
    (j : Fin 3) : dR3 j (fun z => (f z)⁻¹) x = -((f x) ^ 2)⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (hasDerivAt_inv h0).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Inv.inv ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_sqrt {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0)
    (j : Fin 3) :
    dR3 j (fun z => Real.sqrt (f z)) x = (2 * Real.sqrt (f x))⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (Real.hasDerivAt_sqrt h0).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Real.sqrt ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_log {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (h0 : f x ≠ 0)
    (j : Fin 3) : dR3 j (fun z => Real.log (f z)) x = (f x)⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (Real.hasDerivAt_log h0).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Real.log ∘ f) x (e3 j) = _
  rw [h.fderiv]; simp [smul_eq_mul]

private lemma dR3_coord (k j : Fin 3) (x : R3) :
    dR3 j (fun z : R3 => z k) x = if j = k then 1 else 0 := by
  unfold dR3
  have h : HasFDerivAt (fun z : R3 => z k) (EuclideanSpace.proj (𝕜 := ℝ) k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  rw [h.fderiv]
  change (e3 j) k = _
  rw [e3_apply]; by_cases hjk : j = k <;> simp [hjk, Ne.symm]

private lemma dR3_dR3 {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : R3) :
    dR3 j (dR3 k f) x = dR3_2 j k f x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd : HasFDerivAt (dR3 k f)
      ((ContinuousLinearMap.apply ℝ ℝ (e3 k)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ (e3 k)).hasFDerivAt.comp x
      (hf1.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (dR3 k f) x (e3 j) = dR3_2 j k f x
  rw [hd.fderiv]
  unfold dR3_2
  rw [iteratedFDeriv_two_apply]
  simp

private lemma dR3_2_symm {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) (j k : Fin 3) (x : R3) :
    dR3_2 j k f x = dR3_2 k j f x := by
  unfold dR3_2
  have hsym := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] using hsym (e3 j) (e3 k)

private lemma continuous_dR3_ksu (j : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (dR3 j f) :=
  (ContinuousLinearMap.apply ℝ ℝ (e3 j)).continuous.comp (hf.continuous_fderiv one_ne_zero)

private lemma continuous_dR3_2_ksu (j k : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (dR3_2 j k f) := by
  unfold dR3_2
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R3) ℝ ![e3 j, e3 k]).continuous.comp
    (hf.continuous_iteratedFDeriv le_rfl)

private lemma contDiff_dR3_ksu (j : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dR3 j f) :=
  (ContinuousLinearMap.apply ℝ ℝ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hf).2.2

private lemma contDiff_dirDeriv_ksu (j : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (dirDeriv e3 j f) :=
  (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hf).2.2

private lemma dirDeriv_dirDeriv_ksu (j : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 2 f) (x : R3) :
    dirDeriv e3 j (dirDeriv e3 j f) x = dirDeriv2 e3 j f x := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hd : HasFDerivAt (dirDeriv e3 j f)
      ((ContinuousLinearMap.apply ℝ ℂ (e3 j)).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).hasFDerivAt.comp x
      (hf1.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (dirDeriv e3 j f) x (e3 j) = dirDeriv2 e3 j f x
  rw [hd.fderiv]
  unfold dirDeriv2
  rw [iteratedFDeriv_two_apply]
  simp

private lemma dirDeriv_add_ksu (j : Fin 3) {f g : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv e3 j (fun z => f z + g z) x = dirDeriv e3 j f x + dirDeriv e3 j g x := by
  unfold dirDeriv
  have h := hf.hasFDerivAt.add hg.hasFDerivAt
  change fderiv ℝ (f + g) x (e3 j) = _
  rw [h.fderiv]; simp

private lemma dirDeriv_mul_ksu (j : Fin 3) {f g : R3 → ℂ} {x : R3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dirDeriv e3 j (fun z => f z * g z) x =
      dirDeriv e3 j f x * g x + f x * dirDeriv e3 j g x := by
  unfold dirDeriv
  have h := hf.hasFDerivAt.mul hg.hasFDerivAt
  change fderiv ℝ (f * g) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul, add_comm, mul_comm]

private lemma continuous_finsetSum_ksu {α ι E : Type*} [TopologicalSpace α] [AddCommMonoid E]
    [TopologicalSpace E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrableOn_box3_R_ksu {L : ℝ} {g : R3 → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxSetND e3 L) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_subset_closedBox3 L)

private lemma integrableOn_boxCubeR_ksu (L : ℝ) {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) :
    IntegrableOn g (boxCube 2 L) volume := by
  have hsub : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
    fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
  exact (hg.continuousOn.integrableOn_compact
    (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub

private lemma integral_boxSet3DR_dR3_eq_face_sub_ksu {L : ℝ} (hL : 0 < L) (j : Fin 3)
    {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ x in boxSetND e3 L, dR3 j f x =
      ∫ y in boxCube 2 L, (f (boxPoint e3 j (L / 2) y) - f (boxPoint e3 j (-L / 2) y)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  have hcont : Continuous (fun x : R3 => ((dR3 j f x : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_dR3_ksu j hf)
  rw [integral_boxSetND_eq_iterated e3 hL j hcont]
  refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
  have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun s : ℝ => (f (boxPoint e3 j s y) : ℂ))
        ((dR3 j f (boxPoint e3 j t y) : ℝ) : ℂ) t := fun t _ => by
    have hr : HasDerivAt (fun s : ℝ => f (boxPoint e3 j s y))
        (dR3 j f (boxPoint e3 j t y)) t :=
      (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_boxPoint e3 j y t)
    exact hr.ofReal_comp
  have hcont_line : Continuous (fun s : ℝ => boxPoint e3 j s y) :=
    continuous_iff_continuousAt.mpr fun s => (hasDerivAt_boxPoint e3 j y s).continuousAt
  have hint : IntervalIntegrable (fun t => ((dR3 j f (boxPoint e3 j t y) : ℝ) : ℂ))
      volume (-L / 2) (L / 2) :=
    (hcont.comp hcont_line).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  push_cast; rfl

private lemma tangential_dR3_eq_zero_on_face_ksu {L : ℝ} (hL : 0 < L) {v : R3 → ℝ}
    (hv : ContDiff ℝ 1 v) (hbdry : VanishesOnBoxBdry3DR L v)
    (j k : Fin 3) (hkj : k ≠ j) (s : ℝ) (hs : s = L / 2 ∨ s = -L / 2)
    (y : Fin 2 → ℝ) (hy : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) :
    dR3 k v (boxPoint e3 j s y) = 0 := by
  obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hkj
  have hline : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
      v (boxPoint e3 j s (Function.update y r t)) = 0 := fun t ht => by
    have hu : ∀ i : Fin 2, Function.update y r t i ∈ Set.Icc (-L / 2) (L / 2) := fun i => by
      by_cases hir : i = r
      · subst hir; simp [ht]
      · simp [hir, hy i]
    rcases hs with rfl | rfl
    · exact (hbdry j _ hu).1
    · exact (hbdry j _ hu).2
  have hbp : ∀ t : ℝ, boxPoint e3 j s (Function.update y r t) =
      boxPoint e3 j s y + (t - y r) • e3 (j.succAbove r) := fun t => by
    ext i
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e3_apply]
    by_cases hij : i = j
    · rcases hij with rfl
      rw [boxPoint_e3_apply_same, boxPoint_e3_apply_same]
      have hne : i ≠ i.succAbove r := (Fin.succAbove_ne i r).symm
      simp [hne]
    · obtain ⟨r', rfl⟩ := Fin.exists_succAbove_eq hij
      rw [boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
      by_cases hrr' : r' = r
      · subst hrr'; simp
      · have hne : j.succAbove r' ≠ j.succAbove r := fun h => hrr' (Fin.succAbove_right_injective h)
        simp [hrr', hne]
  have hfd_line : ∀ t : ℝ, HasDerivAt (fun τ => v (boxPoint e3 j s (Function.update y r τ)))
      (dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t))) t := fun t => by
    have hlin : HasDerivAt (fun τ : ℝ => boxPoint e3 j s y + (τ - y r) • e3 (j.succAbove r))
        (e3 (j.succAbove r)) t := by
      have h1 := ((hasDerivAt_id t).sub_const (y r)).smul_const (e3 (j.succAbove r))
      simpa using h1.const_add (boxPoint e3 j s y)
    have hfd := (hv.differentiable one_ne_zero
      (boxPoint e3 j s (Function.update y r t))).hasFDerivAt
    rw [hbp t] at hfd
    have hcomp := hfd.comp_hasDerivAt t hlin
    have hfun : (v ∘ fun τ => boxPoint e3 j s y + (τ - y r) • e3 (j.succAbove r)) =
        fun τ => v (boxPoint e3 j s (Function.update y r τ)) := funext fun τ => by
      simp [Function.comp, hbp τ]
    rw [hfun] at hcomp
    unfold dR3; rw [hbp t]; convert hcomp using 1
  have hzero_open : ∀ t ∈ Set.Ioo (-L / 2) (L / 2),
      dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t)) = 0 := fun t ht => by
    have hev : (fun τ => v (boxPoint e3 j s (Function.update y r τ))) =ᶠ[𝓝 t] fun _ => 0 :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) fun τ hτ => hline τ ⟨hτ.1.le, hτ.2.le⟩
    exact (hfd_line t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
  have hcont : Continuous (fun t : ℝ =>
      dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t))) := by
    have hmap : Continuous (fun t : ℝ => boxPoint e3 j s (Function.update y r t)) := by
      simp_rw [hbp]
      exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    exact (continuous_dR3_ksu (j.succAbove r) hv).comp hmap
  have hmem_cl : y r ∈ closure (Set.Ioo (-L / 2) (L / 2)) := by
    rw [closure_Ioo (by linarith : (-L / 2 : ℝ) ≠ L / 2)]; exact hy r
  have hsub_cl : closure (Set.Ioo (-L / 2) (L / 2)) ⊆
      {t : ℝ | dR3 (j.succAbove r) v (boxPoint e3 j s (Function.update y r t)) = 0} :=
    (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hzero_open
  have hval := hsub_cl hmem_cl
  simpa using hval


private lemma dR3_comp_add_const (s₀ : R3) (j : Fin 3) {f : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f (x + s₀)) :
    dR3 j (fun z => f (z + s₀)) x = dR3 j f (x + s₀) := by
  unfold dR3
  have htr : HasFDerivAt (fun z : R3 => z + s₀) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).add_const s₀
  have hcomp := hf.hasFDerivAt.comp x htr
  change fderiv ℝ (f ∘ fun z => z + s₀) x (e3 j) = _
  rw [hcomp.fderiv]; simp

private lemma dR3_comp_sub_const (s₀ : R3) (j : Fin 3) {f : R3 → ℝ} {x : R3}
    (hf : DifferentiableAt ℝ f (x - s₀)) :
    dR3 j (fun z => f (z - s₀)) x = dR3 j f (x - s₀) := by
  have heq : (fun z : R3 => f (z - s₀)) = fun z => f (z + (-s₀)) :=
    funext fun z => by rw [sub_eq_add_neg]
  rw [heq]
  have hf' : DifferentiableAt ℝ f (x + (-s₀)) := by rwa [← sub_eq_add_neg]
  rw [dR3_comp_add_const (-s₀) j hf', ← sub_eq_add_neg]

private lemma dR3_2_comp_sub_const (s₀ : R3) (j k : Fin 3) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (x : R3) :
    dR3_2 j k (fun z => f (z - s₀)) x = dR3_2 j k f (x - s₀) := by
  have hf1 : ContDiff ℝ 1 (fun z => f (z - s₀)) :=
    (hf.of_le (by norm_num)).comp (contDiff_id.sub contDiff_const)
  have hf2 : ContDiff ℝ 2 (fun z => f (z - s₀)) := hf.comp (contDiff_id.sub contDiff_const)
  rw [← dR3_dR3 hf2 j k x, ← dR3_dR3 hf j k (x - s₀)]
  have heq : dR3 k (fun z => f (z - s₀)) = fun z => dR3 k f (z - s₀) :=
    funext fun z => dR3_comp_sub_const s₀ k ((hf.of_le (by norm_num)).differentiable one_ne_zero _)
  rw [heq]
  exact dR3_comp_sub_const s₀ j ((contDiff_dR3_ksu k hf).differentiable one_ne_zero _)

/-- Pointwise KSU Carleman flux field `F_j` on `ℝ³` (for `w_tr : R3 → ℝ`). -/
private def ksuFluxField {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ) (w : R3 → ℝ)
    (j : Fin 3) (x : R3) : ℝ :=
  let r := ksuR hm hma
  let φ' := ksuPhiDeriv hm hma σ α
  let Dw := ∑ k : Fin 3, ksuDisp a x k * dR3 k w x
  let Gsq := ∑ k : Fin 3, dR3 k w x ^ 2
  (-4) * τ * φ' x * Dw * dR3 j w x * (r x)⁻¹ +
    2 * τ * φ' x * Gsq * ksuDisp a x j * (r x)⁻¹ -
    2 * τ * α * w x * dR3 j w x * (r x)⁻¹ +
    2 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 * ksuDisp a x j * (r x ^ 3)⁻¹

private lemma ksu_carleman_pointwise_div_id {a m : ℝ} (hm : 0 < m) (hma : m < a)
    (σ α τ : ℝ) {w : R3 → ℝ} (hw : ContDiff ℝ 2 w) {x : R3} (hx : |x 0| < m) :
    2 * ksuSymOpR hm hma σ α τ w x * ksuAntiOpR hm hma σ α τ w x / ksuR hm hma x ^ 3 =
      (∑ j : Fin 3, dR3 j (ksuFluxField hm hma σ α τ w j) x) +
      4 * α * τ * (∑ k : Fin 3, ksuDisp a x k * dR3 k w x) ^ 2 / ksuR hm hma x ^ 3 +
      4 * α * τ ^ 3 * ksuPhiDeriv hm hma σ α x ^ 2 * w x ^ 2 / ksuR hm hma x ^ 3 := by
  set r := ksuR hm hma
  set φ' := ksuPhiDeriv hm hma σ α
  let Dw : R3 → ℝ := fun x => ∑ k : Fin 3, ksuDisp a x k * dR3 k w x
  let Gsq : R3 → ℝ := fun x => ∑ k : Fin 3, dR3 k w x ^ 2
  let F : Fin 3 → R3 → ℝ := fun j x =>
    -4 * τ * φ' x * Dw x * dR3 j w x * (r x)⁻¹ +
    2 * τ * φ' x * Gsq x * ksuDisp a x j * (r x)⁻¹ -
    2 * τ * α * w x * dR3 j w x * (r x)⁻¹ +
    2 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 * ksuDisp a x j * (r x ^ 3)⁻¹
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hd_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (dR3 k w) := fun k => contDiff_dR3_ksu k hw
  have hD_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun z => ksuDisp a z k) := fun k => by
    have heq : (fun z => ksuDisp a z k) = fun z => z k - (if k = 0 then a else 0) :=
      funext fun z => by rw [ksuDisp_apply]; split_ifs with hk <;> simp [hk]
    rw [heq]; exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).sub contDiff_const
  have hφ'_c1 : ContDiff ℝ 1 φ' := contDiff_ksuPhiDeriv hm hma σ α
  have hr_c1 : ContDiff ℝ 1 r := contDiff_ksuR hm hma
  have hri_c1 : ContDiff ℝ 1 (fun z => (r z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (ksuR_pos hm hma z).ne').comp z hr_c1.contDiffAt
  have hr3i_c1 : ContDiff ℝ 1 (fun z => (r z ^ 3)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (pow_ne_zero 3 (ksuR_pos hm hma z).ne')).comp z
      (hr_c1.pow 3).contDiffAt
  have hDw_c1 : ContDiff ℝ 1 Dw := ContDiff.sum fun k _ => (hD_c1 k).mul (hd_c1 k)
  have hGsq_c1 : ContDiff ℝ 1 Gsq := ContDiff.sum fun k _ => (hd_c1 k).pow 2
  have hF_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (F j) := fun j =>
    ((((((contDiff_const.mul hφ'_c1).mul hDw_c1).mul (hd_c1 j)).mul hri_c1).add
      (((((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul (hD_c1 j)).mul hri_c1))).sub
      ((((contDiff_const.mul hw1).mul (hd_c1 j)).mul hri_c1))).add
      ((((((contDiff_const.mul ((contDiff_const.mul hφ'_c1).sub
        (contDiff_const.mul (hφ'_c1.pow 3)))).mul (hw1.pow 2)).mul (hD_c1 j)).mul hr3i_c1)))
  -- Exact pointwise divergence identity on {|x 0| < m}:
  -- 2 (S w)(A w) r⁻³ = ∑_j ∂_j F_j + 4 α τ (Dw)² r⁻³ + 4 α τ³ (φ')² w² r⁻³
  have hdiv_pt : ∀ x : R3, |x 0| < m →
      2 * ksuSymOpR hm hma σ α τ w x * ksuAntiOpR hm hma σ α τ w x / r x ^ 3 =
        (∑ j : Fin 3, dR3 j (F j) x) +
        4 * α * τ * Dw x ^ 2 / r x ^ 3 +
        4 * α * τ ^ 3 * φ' x ^ 2 * w x ^ 2 / r x ^ 3 := fun x hx => by
    have hrx : 0 < r x := ksuR_pos hm hma x
    have hsum_y : (ksuDisp a x 0) ^ 2 + (ksuDisp a x 1) ^ 2 + (ksuDisp a x 2) ^ 2 = r x ^ 2 :=
      sum_sq_ksuDisp hm hma (le_of_lt hx)
    have hdDw : ∀ j : Fin 3, dR3 j Dw x =
        dR3 j w x + ∑ k : Fin 3, ksuDisp a x k * dR3_2 j k w x := fun j => by
      dsimp only [Dw]
      simp_rw [Fin.sum_univ_three]
      have hd0 : DifferentiableAt ℝ (fun z => ksuDisp a z 0 * dR3 0 w z) x :=
        ((hD_c1 0).mul (hd_c1 0)).differentiable one_ne_zero x
      have hd1 : DifferentiableAt ℝ (fun z => ksuDisp a z 1 * dR3 1 w z) x :=
        ((hD_c1 1).mul (hd_c1 1)).differentiable one_ne_zero x
      have hd2 : DifferentiableAt ℝ (fun z => ksuDisp a z 2 * dR3 2 w z) x :=
        ((hD_c1 2).mul (hd_c1 2)).differentiable one_ne_zero x
      have hD0 := (hD_c1 0).differentiable one_ne_zero x
      have hD1 := (hD_c1 1).differentiable one_ne_zero x
      have hD2 := (hD_c1 2).differentiable one_ne_zero x
      have hw0' := (hd_c1 0).differentiable one_ne_zero x
      have hw1' := (hd_c1 1).differentiable one_ne_zero x
      have hw2' := (hd_c1 2).differentiable one_ne_zero x
      rw [dR3_add (hd0.fun_add hd1) hd2 j, dR3_add hd0 hd1 j,
          dR3_mul hD0 hw0' j, dR3_mul hD1 hw1' j, dR3_mul hD2 hw2' j,
          dR3_ksuDisp a 0 j x, dR3_ksuDisp a 1 j x, dR3_ksuDisp a 2 j x,
          dR3_dR3 hw j 0 x, dR3_dR3 hw j 1 x, dR3_dR3 hw j 2 x]
      fin_cases j <;> simp <;> ring
    have hdGsq : ∀ j : Fin 3, dR3 j Gsq x =
        ∑ k : Fin 3, 2 * dR3 k w x * dR3_2 j k w x := fun j => by
      dsimp only [Gsq]
      simp_rw [Fin.sum_univ_three]
      have h0 : DifferentiableAt ℝ (fun z => dR3 0 w z ^ 2) x :=
        ((hd_c1 0).pow 2).differentiable one_ne_zero x
      have h1 : DifferentiableAt ℝ (fun z => dR3 1 w z ^ 2) x :=
        ((hd_c1 1).pow 2).differentiable one_ne_zero x
      have h2 : DifferentiableAt ℝ (fun z => dR3 2 w z ^ 2) x :=
        ((hd_c1 2).pow 2).differentiable one_ne_zero x
      rw [dR3_add (h0.fun_add h1) h2 j, dR3_add h0 h1 j,
          dR3_pow ((hd_c1 0).differentiable one_ne_zero x) 2 j,
          dR3_pow ((hd_c1 1).differentiable one_ne_zero x) 2 j,
          dR3_pow ((hd_c1 2).differentiable one_ne_zero x) 2 j,
          dR3_dR3 hw j 0 x, dR3_dR3 hw j 1 x, dR3_dR3 hw j 2 x]
      simp only [Nat.cast_ofNat]; ring
    have hd_ri : ∀ j : Fin 3, dR3 j (fun z => (r z)⁻¹) x = -ksuDisp a x j / r x ^ 3 := fun j => by
      rw [dR3_inv (hr_c1.differentiable one_ne_zero x) hrx.ne' j, dR3_ksuR hm hma hx j]
      dsimp only [r]
      field_simp [(ksuR_pos hm hma x).ne']
    have hd_r3i : ∀ j : Fin 3, dR3 j (fun z => (r z ^ 3)⁻¹) x =
        -3 * ksuDisp a x j / r x ^ 5 := fun j => by
      rw [dR3_inv ((hr_c1.pow 3).differentiable one_ne_zero x) (pow_ne_zero 3 hrx.ne') j,
          dR3_pow (hr_c1.differentiable one_ne_zero x) 3 j, dR3_ksuR hm hma hx j]
      simp only [Nat.cast_ofNat, Nat.reduceSub]
      dsimp only [r]
      field_simp [(ksuR_pos hm hma x).ne']
    have hdF : ∀ j : Fin 3, dR3 j (F j) x =
        (-4 * τ * (α * ksuDisp a x j / r x ^ 2) * Dw x * dR3 j w x / r x -
         4 * τ * φ' x * (dR3 j w x + ∑ k : Fin 3, ksuDisp a x k * dR3_2 j k w x) *
           dR3 j w x / r x -
         4 * τ * φ' x * Dw x * dR3_2 j j w x / r x +
         4 * τ * φ' x * Dw x * dR3 j w x * ksuDisp a x j / r x ^ 3) +
        (2 * τ * (α * ksuDisp a x j / r x ^ 2) * Gsq x * ksuDisp a x j / r x +
         2 * τ * φ' x * (∑ k : Fin 3, 2 * dR3 k w x * dR3_2 j k w x) * ksuDisp a x j / r x +
         2 * τ * φ' x * Gsq x / r x -
         2 * τ * φ' x * Gsq x * ksuDisp a x j ^ 2 / r x ^ 3) -
        (2 * τ * α * dR3 j w x ^ 2 / r x + 2 * τ * α * w x * dR3_2 j j w x / r x -
         2 * τ * α * w x * dR3 j w x * ksuDisp a x j / r x ^ 3) +
        (2 * τ * ((1 / 4 : ℝ) - 3 * τ ^ 2 * φ' x ^ 2) * (α * ksuDisp a x j / r x ^ 2) *
           w x ^ 2 * ksuDisp a x j / r x ^ 3 +
         4 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x * dR3 j w x *
           ksuDisp a x j / r x ^ 3 +
         2 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 / r x ^ 3 -
         6 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 *
           ksuDisp a x j ^ 2 / r x ^ 5) := fun j => by
      dsimp only [F]
      have hT1 : ContDiff ℝ 1 (fun z => -4 * τ * φ' z * Dw z * dR3 j w z * (r z)⁻¹) :=
        ((((contDiff_const.mul hφ'_c1).mul hDw_c1).mul (hd_c1 j)).mul hri_c1)
      have hT2 : ContDiff ℝ 1 (fun z => 2 * τ * φ' z * Gsq z * ksuDisp a z j * (r z)⁻¹) :=
        ((((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul (hD_c1 j)).mul hri_c1)
      have hT3 : ContDiff ℝ 1 (fun z => 2 * τ * α * w z * dR3 j w z * (r z)⁻¹) :=
        (((contDiff_const.mul hw1).mul (hd_c1 j)).mul hri_c1)
      have hT4 : ContDiff ℝ 1 (fun z =>
          2 * τ * ((1 / 4 : ℝ) * φ' z - τ ^ 2 * φ' z ^ 3) * w z ^ 2 *
            ksuDisp a z j * (r z ^ 3)⁻¹) :=
        (((((contDiff_const.mul ((contDiff_const.mul hφ'_c1).sub
          (contDiff_const.mul (hφ'_c1.pow 3)))).mul (hw1.pow 2)).mul (hD_c1 j)).mul hr3i_c1))
      rw [dR3_add (((hT1.add hT2).sub hT3).differentiable one_ne_zero x)
            (hT4.differentiable one_ne_zero x) j,
          dR3_sub ((hT1.add hT2).differentiable one_ne_zero x)
            (hT3.differentiable one_ne_zero x) j,
          dR3_add (hT1.differentiable one_ne_zero x) (hT2.differentiable one_ne_zero x) j]
      have hd1 : dR3 j (fun z => -4 * τ * φ' z * Dw z * dR3 j w z * (r z)⁻¹) x =
          -4 * τ * (α * ksuDisp a x j / r x ^ 2) * Dw x * dR3 j w x / r x -
          4 * τ * φ' x * (dR3 j w x + ∑ k : Fin 3, ksuDisp a x k * dR3_2 j k w x) *
            dR3 j w x / r x -
          4 * τ * φ' x * Dw x * dR3_2 j j w x / r x +
          4 * τ * φ' x * Dw x * dR3 j w x * ksuDisp a x j / r x ^ 3 := by
        rw [dR3_mul ((((contDiff_const.mul hφ'_c1).mul hDw_c1).mul (hd_c1 j)).differentiable
              one_ne_zero x) (hri_c1.differentiable one_ne_zero x) j,
            dR3_mul (((contDiff_const.mul hφ'_c1).mul hDw_c1).differentiable one_ne_zero x)
              ((hd_c1 j).differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hφ'_c1).differentiable one_ne_zero x)
              (hDw_c1.differentiable one_ne_zero x) j,
            dR3_const_mul (-4 * τ) (hφ'_c1.differentiable one_ne_zero x) j,
            dR3_ksuPhiDeriv hm hma σ α hx j, hdDw j, dR3_dR3 hw j j x, hd_ri j]
        dsimp only [r, φ']
        field_simp [(ksuR_pos hm hma x).ne']; ring
      have hd2 : dR3 j (fun z => 2 * τ * φ' z * Gsq z * ksuDisp a z j * (r z)⁻¹) x =
          2 * τ * (α * ksuDisp a x j / r x ^ 2) * Gsq x * ksuDisp a x j / r x +
          2 * τ * φ' x * (∑ k : Fin 3, 2 * dR3 k w x * dR3_2 j k w x) * ksuDisp a x j / r x +
          2 * τ * φ' x * Gsq x / r x -
          2 * τ * φ' x * Gsq x * ksuDisp a x j ^ 2 / r x ^ 3 := by
        rw [dR3_mul ((((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul (hD_c1 j)).differentiable
              one_ne_zero x) (hri_c1.differentiable one_ne_zero x) j,
            dR3_mul (((contDiff_const.mul hφ'_c1).mul hGsq_c1).differentiable one_ne_zero x)
              ((hD_c1 j).differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hφ'_c1).differentiable one_ne_zero x)
              (hGsq_c1.differentiable one_ne_zero x) j,
            dR3_const_mul (2 * τ) (hφ'_c1.differentiable one_ne_zero x) j,
            dR3_ksuPhiDeriv hm hma σ α hx j, hdGsq j, dR3_ksuDisp a j j x, hd_ri j]
        simp only [↓reduceIte]; dsimp only [r, φ']; field_simp [(ksuR_pos hm hma x).ne']; ring
      have hd3 : dR3 j (fun z => 2 * τ * α * w z * dR3 j w z * (r z)⁻¹) x =
          2 * τ * α * dR3 j w x ^ 2 / r x + 2 * τ * α * w x * dR3_2 j j w x / r x -
          2 * τ * α * w x * dR3 j w x * ksuDisp a x j / r x ^ 3 := by
        rw [dR3_mul (((contDiff_const.mul hw1).mul (hd_c1 j)).differentiable one_ne_zero x)
              (hri_c1.differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hw1).differentiable one_ne_zero x)
              ((hd_c1 j).differentiable one_ne_zero x) j,
            dR3_const_mul (2 * τ * α) (hw1.differentiable one_ne_zero x) j,
            dR3_dR3 hw j j x, hd_ri j]
        dsimp only [r]; field_simp [(ksuR_pos hm hma x).ne']; ring
      have hd4 : dR3 j (fun z => 2 * τ * ((1 / 4 : ℝ) * φ' z - τ ^ 2 * φ' z ^ 3) * w z ^ 2 *
            ksuDisp a z j * (r z ^ 3)⁻¹) x =
          2 * τ * ((1 / 4 : ℝ) - 3 * τ ^ 2 * φ' x ^ 2) * (α * ksuDisp a x j / r x ^ 2) *
            w x ^ 2 * ksuDisp a x j / r x ^ 3 +
          4 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x * dR3 j w x *
            ksuDisp a x j / r x ^ 3 +
          2 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 / r x ^ 3 -
          6 * τ * ((1 / 4 : ℝ) * φ' x - τ ^ 2 * φ' x ^ 3) * w x ^ 2 *
            ksuDisp a x j ^ 2 / r x ^ 5 := by
        have hP : ContDiff ℝ 1 (fun z => (1 / 4 : ℝ) * φ' z - τ ^ 2 * φ' z ^ 3) :=
          (contDiff_const.mul hφ'_c1).sub (contDiff_const.mul (hφ'_c1.pow 3))
        rw [dR3_mul ((((contDiff_const.mul hP).mul (hw1.pow 2)).mul (hD_c1 j)).differentiable
              one_ne_zero x) (hr3i_c1.differentiable one_ne_zero x) j,
            dR3_mul (((contDiff_const.mul hP).mul (hw1.pow 2)).differentiable one_ne_zero x)
              ((hD_c1 j).differentiable one_ne_zero x) j,
            dR3_mul ((contDiff_const.mul hP).differentiable one_ne_zero x)
              ((hw1.pow 2).differentiable one_ne_zero x) j,
            dR3_const_mul (2 * τ) (hP.differentiable one_ne_zero x) j,
            dR3_sub ((contDiff_const.mul hφ'_c1).differentiable one_ne_zero x)
              ((contDiff_const.mul (hφ'_c1.pow 3)).differentiable one_ne_zero x) j,
            dR3_const_mul (1 / 4) (hφ'_c1.differentiable one_ne_zero x) j,
            dR3_const_mul (τ ^ 2) ((hφ'_c1.pow 3).differentiable one_ne_zero x) j,
            dR3_pow (hφ'_c1.differentiable one_ne_zero x) 3 j,
            dR3_ksuPhiDeriv hm hma σ α hx j,
            dR3_pow (hw1.differentiable one_ne_zero x) 2 j,
            dR3_ksuDisp a j j x, hd_r3i j]
        simp only [↓reduceIte, Nat.cast_ofNat, Nat.reduceSub, pow_one]
        dsimp only [r, φ']; field_simp [(ksuR_pos hm hma x).ne']; ring
      rw [hd1, hd2, hd3, hd4]
    have hs01 := dR3_2_symm hw 0 1 x
    have hs02 := dR3_2_symm hw 0 2 x
    have hs12 := dR3_2_symm hw 1 2 x
    have hY : ksuDisp a x 0 ^ 2 =
        ksuR hm hma x ^ 2 - ksuDisp a x 1 ^ 2 - ksuDisp a x 2 ^ 2 := by
      linarith [hsum_y]
    unfold ksuSymOpR ksuAntiOpR lapR3
    simp only [Fin.sum_univ_three, hdF]
    dsimp only [Dw, Gsq, r, φ']
    simp only [Fin.sum_univ_three]
    rw [hs01, hs02, hs12]
    field_simp [(ksuR_pos hm hma x).ne']
    ring_nf
    rw [hY]
    ring
  -- Boundary flux on each face x_j = ±L/2 simplifies to 2 τ (-φ') r⁻¹ y_j (∂_j w)²
  exact hdiv_pt x hx

private lemma contDiff_ksuFluxField {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α τ : ℝ)
    {w : R3 → ℝ} (hw : ContDiff ℝ 2 w) (j : Fin 3) :
    ContDiff ℝ 1 (ksuFluxField hm hma σ α τ w j) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hd_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (dR3 k w) := fun k => contDiff_dR3_ksu k hw
  have hD_c1 : ∀ k : Fin 3, ContDiff ℝ 1 (fun z => ksuDisp a z k) := fun k => by
    have heq : (fun z => ksuDisp a z k) = fun z => z k - (if k = 0 then a else 0) :=
      funext fun z => by rw [ksuDisp_apply]; split_ifs with hk <;> simp [hk]
    rw [heq]; exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).sub contDiff_const
  have hφ'_c1 : ContDiff ℝ 1 (ksuPhiDeriv hm hma σ α) := contDiff_ksuPhiDeriv hm hma σ α
  have hr_c1 : ContDiff ℝ 1 (ksuR hm hma) := contDiff_ksuR hm hma
  have hri_c1 : ContDiff ℝ 1 (fun z => (ksuR hm hma z)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (ksuR_pos hm hma z).ne').comp z hr_c1.contDiffAt
  have hr3i_c1 : ContDiff ℝ 1 (fun z => (ksuR hm hma z ^ 3)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (pow_ne_zero 3 (ksuR_pos hm hma z).ne')).comp z
      (hr_c1.pow 3).contDiffAt
  have hDw_c1 : ContDiff ℝ 1 (fun z => ∑ k : Fin 3, ksuDisp a z k * dR3 k w z) :=
    ContDiff.sum fun k _ => (hD_c1 k).mul (hd_c1 k)
  have hGsq_c1 : ContDiff ℝ 1 (fun z => ∑ k : Fin 3, dR3 k w z ^ 2) :=
    ContDiff.sum fun k _ => (hd_c1 k).pow 2
  unfold ksuFluxField
  exact ((((((contDiff_const.mul hφ'_c1).mul hDw_c1).mul (hd_c1 j)).mul hri_c1).add
    (((((contDiff_const.mul hφ'_c1).mul hGsq_c1).mul (hD_c1 j)).mul hri_c1))).sub
    ((((contDiff_const.mul hw1).mul (hd_c1 j)).mul hri_c1))).add
    ((((((contDiff_const.mul ((contDiff_const.mul hφ'_c1).sub
      (contDiff_const.mul (hφ'_c1.pow 3)))).mul (hw1.pow 2)).mul (hD_c1 j)).mul hr3i_c1)))

/-- **Shifted-Pole Exact 3D KSU Carleman Identity on `Q_L` (Zero Terms on `{x 1 = -L/2}` and
`{x 2 = -L/2}`):**
With pole `wedgePole a L = (a, -L/2, -L/2)` (via `y = x + wedgeShift L`), the two reflected
faces `{x 1 = -L/2}` and `{x 2 = -L/2}` satisfy `ksuDisp a (x + wedgeShift L) j = 0`, so their
boundary flux integrals vanish IDENTICALLY! -/
theorem wedge_carleman_identity_3D_real {L a m : ℝ} (hL : 0 < L) (hm : 0 < m) (hmL : L / 2 < m)
    (hma : m < a) (σ α τ : ℝ) {w : R3 → ℝ} (hw : ContDiff ℝ 2 w)
    (hbdry : VanishesOnBoxBdry3DR L w) :
    let sL := wedgeShift L
    let w_tr : R3 → ℝ := fun y => w (y - sL)
    ∫ x in boxSetND e3 L, ksuConjOpR hm hma σ α τ w_tr (x + sL) ^ 2 / ksuR hm hma (x + sL) ^ 3 =
      (∫ x in boxSetND e3 L, ksuSymOpR hm hma σ α τ w_tr (x + sL) ^ 2 / ksuR hm hma (x + sL) ^ 3) +
      (∫ x in boxSetND e3 L, ksuAntiOpR hm hma σ α τ w_tr (x + sL) ^ 2 / ksuR hm hma (x + sL) ^ 3) +
      4 * α * τ * (∫ x in boxSetND e3 L,
        (∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w x) ^ 2 / ksuR hm hma (x + sL) ^ 3) +
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L,
        ksuPhiDeriv hm hma σ α (x + sL) ^ 2 * w x ^ 2 / ksuR hm hma (x + sL) ^ 3) +
      ∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L,
            (-ksuPhiDeriv hm hma σ α (boxPoint e3 j (L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
            dR3 j w (boxPoint e3 j (L / 2) y) ^ 2 / ksuR hm hma (boxPoint e3 j (L / 2) y + sL)) -
         (∫ y in boxCube 2 L,
            (-ksuPhiDeriv hm hma σ α (boxPoint e3 j (-L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
            dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2 /
              ksuR hm hma (boxPoint e3 j (-L / 2) y + sL))) := by
  intro sL w_tr
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hw_tr_cd : ContDiff ℝ 2 w_tr := hw.comp (contDiff_id.sub contDiff_const)
  have hw_tr_val : ∀ x : R3, w_tr (x + sL) = w x := fun x => by
    dsimp only [w_tr]; rw [add_sub_cancel_right]
  have hw_tr_d1 : ∀ (k : Fin 3) (x : R3), dR3 k w_tr (x + sL) = dR3 k w x := fun k x => by
    dsimp only [w_tr]
    rw [dR3_comp_sub_const sL k (hw1.differentiable one_ne_zero _), add_sub_cancel_right]
  have hshift_c : Continuous (fun x : R3 => x + sL) := continuous_id.add continuous_const
  set r := ksuR hm hma
  set φ' := ksuPhiDeriv hm hma σ α
  have hF_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun x => ksuFluxField hm hma σ α τ w_tr j (x + sL)) :=
    fun j => (contDiff_ksuFluxField hm hma σ α τ hw_tr_cd j).comp (contDiff_id.add contDiff_const)
  have hflux : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L, dR3 j (fun z => ksuFluxField hm hma σ α τ w_tr j (z + sL)) x =
        2 * τ *
          ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y + sL)) *
              ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
              dR3 j w (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y + sL)) -
           (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y + sL)) *
              ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
              dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y + sL))) :=
    fun j => by
      rw [integral_boxSet3DR_dR3_eq_face_sub_ksu hL j (hF_c1 j)]
      have hface : ∀ (s : ℝ), (s = L / 2 ∨ s = -L / 2) → ∀ y ∈ boxCube 2 L,
          ksuFluxField hm hma σ α τ w_tr j (boxPoint e3 j s y + sL) =
            (2 * τ) * ((-φ' (boxPoint e3 j s y + sL)) *
              ksuDisp a (boxPoint e3 j s y + sL) j *
              dR3 j w (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y + sL)) := fun s hs y hy => by
        have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
          fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
        have hw0 : w (boxPoint e3 j s y) = 0 := by
          rcases hs with rfl | rfl
          · exact (hbdry j y hy_icc).1
          · exact (hbdry j y hy_icc).2
        have hDw_val : ∑ k : Fin 3, ksuDisp a (boxPoint e3 j s y + sL) k *
              dR3 k w_tr (boxPoint e3 j s y + sL) =
            ksuDisp a (boxPoint e3 j s y + sL) j * dR3 j w (boxPoint e3 j s y) := by
          rw [Finset.sum_eq_single j
            (fun k _ hkj => by
              rw [hw_tr_d1 k,
                tangential_dR3_eq_zero_on_face_ksu hL hw1 hbdry j k hkj s hs y hy_icc, mul_zero])
            (fun h => absurd (Finset.mem_univ j) h), hw_tr_d1 j]
        have hGsq_val : ∑ k : Fin 3, dR3 k w_tr (boxPoint e3 j s y + sL) ^ 2 =
            dR3 j w (boxPoint e3 j s y) ^ 2 := by
          rw [Finset.sum_eq_single j
            (fun k _ hkj => by
              rw [hw_tr_d1 k,
                tangential_dR3_eq_zero_on_face_ksu hL hw1 hbdry j k hkj s hs y hy_icc]
              norm_num)
            (fun h => absurd (Finset.mem_univ j) h), hw_tr_d1 j]
        unfold ksuFluxField
        rw [hDw_val, hGsq_val, hw_tr_val, hw0, hw_tr_d1 j]; ring
      have hcongr : ∫ y in boxCube 2 L,
            (ksuFluxField hm hma σ α τ w_tr j (boxPoint e3 j (L / 2) y + sL) -
             ksuFluxField hm hma σ α τ w_tr j (boxPoint e3 j (-L / 2) y + sL)) =
          ∫ y in boxCube 2 L, (2 * τ) *
            ((-φ' (boxPoint e3 j (L / 2) y + sL)) * ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
                dR3 j w (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y + sL) -
             (-φ' (boxPoint e3 j (-L / 2) y + sL)) * ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
                dR3 j w (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y + sL)) :=
        setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => by
          rw [hface (L / 2) (Or.inl rfl) y hy, hface (-L / 2) (Or.inr rfl) y hy]; ring
      have hD_c : Continuous (fun z : R3 => ksuDisp a z j) := by
        have heq : (fun z => ksuDisp a z j) = fun z => z j - (if j = 0 then a else 0) :=
          funext fun z => by rw [ksuDisp_apply]; split_ifs with hj <;> simp [hj]
        rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const
      have hφ'_c : Continuous φ' := (contDiff_ksuPhiDeriv hm hma σ α (n := 1)).continuous
      have hr_c : Continuous r := (contDiff_ksuR hm hma (n := 1)).continuous
      rw [hcongr, integral_const_mul, integral_sub]
      · refine integrableOn_boxCubeR_ksu L ?_
        have hc_bp : Continuous (fun y => boxPoint e3 j (L / 2) y + sL) :=
          (continuous_boxPoint e3 j (L / 2)).add continuous_const
        exact (((((hφ'_c.comp hc_bp).neg).mul (hD_c.comp hc_bp)).mul
          (((continuous_dR3_ksu j hw1).comp (continuous_boxPoint e3 j (L / 2))).pow 2)).div
            (hr_c.comp hc_bp) fun y => (ksuR_pos hm hma _).ne')
      · refine integrableOn_boxCubeR_ksu L ?_
        have hc_bp : Continuous (fun y => boxPoint e3 j (-L / 2) y + sL) :=
          (continuous_boxPoint e3 j (-L / 2)).add continuous_const
        exact (((((hφ'_c.comp hc_bp).neg).mul (hD_c.comp hc_bp)).mul
          (((continuous_dR3_ksu j hw1).comp (continuous_boxPoint e3 j (-L / 2))).pow 2)).div
            (hr_c.comp hc_bp) fun y => (ksuR_pos hm hma _).ne')
  have hD_c1 : ∀ k : Fin 3, Continuous (fun z : R3 => ksuDisp a z k) := fun k => by
    have heq : (fun z => ksuDisp a z k) = fun z => z k - (if k = 0 then a else 0) :=
      funext fun z => by rw [ksuDisp_apply]; split_ifs with hk <;> simp [hk]
    rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const
  have hr_c : Continuous r := (contDiff_ksuR hm hma (n := 1)).continuous
  have hφ'_c : Continuous φ' := (contDiff_ksuPhiDeriv hm hma σ α (n := 1)).continuous
  have hc_Dw : Continuous (fun x => ∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w x) :=
    continuous_finsetSum_ksu _ fun k _ => ((hD_c1 k).comp hshift_c).mul (continuous_dR3_ksu k hw1)
  have hc_S : Continuous (fun x => ksuSymOpR hm hma σ α τ w_tr (x + sL)) := by
    have hS : Continuous (ksuSymOpR hm hma σ α τ w_tr) := by
      unfold ksuSymOpR lapR3
      exact (((hr_c.pow 2).neg.mul
        (continuous_finsetSum_ksu _ fun j _ => continuous_dR3_2_ksu j j hw_tr_cd)).add
          (continuous_finsetSum_ksu _ fun k _ =>
            (hD_c1 k).mul (continuous_dR3_ksu k (hw_tr_cd.of_le (by norm_num))))).add
        ((continuous_const.sub (continuous_const.mul (hφ'_c.pow 2))).mul hw_tr_cd.continuous)
    exact hS.comp hshift_c
  have hc_A : Continuous (fun x => ksuAntiOpR hm hma σ α τ w_tr (x + sL)) := by
    have hA : Continuous (ksuAntiOpR hm hma σ α τ w_tr) :=
      ((continuous_const.mul hφ'_c).mul (continuous_finsetSum_ksu _ fun k _ =>
        (hD_c1 k).mul (continuous_dR3_ksu k (hw_tr_cd.of_le (by norm_num))))).add
        (continuous_const.mul hw_tr_cd.continuous)
    exact hA.comp hshift_c
  have hc_r3 : ∀ x : R3, r (x + sL) ^ 3 ≠ 0 := fun x => pow_ne_zero 3 (ksuR_pos hm hma _).ne'
  have hi_S : IntegrableOn (fun x => ksuSymOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3)
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu ((hc_S.pow 2).div ((hr_c.comp hshift_c).pow 3) hc_r3)
  have hi_A : IntegrableOn (fun x => ksuAntiOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3)
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu ((hc_A.pow 2).div ((hr_c.comp hshift_c).pow 3) hc_r3)
  have hi_div : ∀ j : Fin 3, IntegrableOn
      (dR3 j (fun z => ksuFluxField hm hma σ α τ w_tr j (z + sL))) (boxSetND e3 L) volume :=
    fun j => integrableOn_box3_R_ksu (continuous_dR3_ksu j (hF_c1 j))
  have hi_divS : IntegrableOn (fun x =>
      ∑ j : Fin 3, dR3 j (fun z => ksuFluxField hm hma σ α τ w_tr j (z + sL)) x)
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu (continuous_finsetSum_ksu _ fun j _ => continuous_dR3_ksu j (hF_c1 j))
  have hi_Dw : IntegrableOn (fun x =>
      4 * α * τ * ((∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w x) ^ 2 / r (x + sL) ^ 3))
      (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu (continuous_const.mul
      ((hc_Dw.pow 2).div ((hr_c.comp hshift_c).pow 3) hc_r3))
  have hi_v2 : IntegrableOn (fun x =>
      4 * α * τ ^ 3 * (φ' (x + sL) ^ 2 * w x ^ 2 / r (x + sL) ^ 3)) (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu (continuous_const.mul
      ((((hφ'_c.comp hshift_c).pow 2).mul (hw.continuous.pow 2)).div
        ((hr_c.comp hshift_c).pow 3) hc_r3))
  have hi_SA : IntegrableOn (fun x =>
      ksuSymOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 +
      ksuAntiOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3) (boxSetND e3 L) volume :=
    hi_S.add hi_A
  have hi_SAD : IntegrableOn (fun x =>
      (ksuSymOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 +
        ksuAntiOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3) +
      ∑ j : Fin 3, dR3 j (fun z => ksuFluxField hm hma σ α τ w_tr j (z + sL)) x)
      (boxSetND e3 L) volume := hi_SA.add hi_divS
  have hi_SADD : IntegrableOn (fun x =>
      ((ksuSymOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 +
        ksuAntiOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3) +
       ∑ j : Fin 3, dR3 j (fun z => ksuFluxField hm hma σ α τ w_tr j (z + sL)) x) +
      4 * α * τ * ((∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w x) ^ 2 / r (x + sL) ^ 3))
      (boxSetND e3 L) volume := hi_SAD.add hi_Dw
  have hexp_pt : ∀ x ∈ boxSetND e3 L,
      ksuConjOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 =
        (((ksuSymOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 +
          ksuAntiOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3) +
         (∑ j : Fin 3, dR3 j (fun z => ksuFluxField hm hma σ α τ w_tr j (z + sL)) x)) +
        4 * α * τ * ((∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w x) ^ 2 / r (x + sL) ^ 3)) +
        4 * α * τ ^ 3 * (φ' (x + sL) ^ 2 * w x ^ 2 / r (x + sL) ^ 3) := fun x hx => by
    have hx0 : |(x + sL) 0| < m := by
      have h0 := hx 0
      rw [inner_e3_apply] at h0
      have hs0 : (x + sL) 0 = x 0 := by simp [sL, wedgeShift]
      rw [hs0]
      exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hd := ksu_carleman_pointwise_div_id hm hma σ α τ hw_tr_cd hx0
    have hd_shift : ∀ j : Fin 3,
        dR3 j (ksuFluxField hm hma σ α τ w_tr j) (x + sL) =
        dR3 j (fun z => ksuFluxField hm hma σ α τ w_tr j (z + sL)) x := fun j =>
      (dR3_comp_add_const sL j ((contDiff_ksuFluxField hm hma σ α τ hw_tr_cd j).differentiable
        one_ne_zero _)).symm
    simp_rw [hd_shift, hw_tr_d1, hw_tr_val] at hd
    have hsq : ksuConjOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 =
        ksuSymOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 +
        ksuAntiOpR hm hma σ α τ w_tr (x + sL) ^ 2 / r (x + sL) ^ 3 +
        2 * ksuSymOpR hm hma σ α τ w_tr (x + sL) * ksuAntiOpR hm hma σ α τ w_tr (x + sL) /
          r (x + sL) ^ 3 := by unfold ksuConjOpR; ring
    rw [hsq, hd]; ring
  rw [setIntegral_congr_fun (measurableSet_boxSetND e3 L) hexp_pt,
      integral_add hi_SADD hi_v2,
      integral_add hi_SAD hi_Dw,
      integral_add hi_SA hi_divS,
      integral_add hi_S hi_A,
      integral_finsetSum _ fun j _ => hi_div j,
      integral_const_mul, integral_const_mul]
  simp_rw [hflux]
  ring

/-- Weighted `L²` normal-derivative energy on ONLY the three opposite unmeasured faces
`{x 0 = -L/2}`, `{x 1 = +L/2}`, `{x 2 = +L/2}` (with shifted pole `wedgePole a L`). -/
def threeOppositeFacesWeightedSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (L σ α τ : ℝ)
    (u : R3 → ℂ) : ℝ :=
  (∫ y in boxCube 2 L,
    Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 0 (-L / 2) y + wedgeShift L)) *
      ‖dirDeriv e3 0 u (boxPoint e3 0 (-L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 1 (L / 2) y + wedgeShift L)) *
      ‖dirDeriv e3 1 u (boxPoint e3 1 (L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 2 (L / 2) y + wedgeShift L)) *
      ‖dirDeriv e3 2 u (boxPoint e3 2 (L / 2) y)‖ ^ 2)

/-- Weighted `L²` normal-derivative energy on ONLY the single measured front face `{x 0 = +L/2}`
(with shifted pole `wedgePole a L`). -/
def wedgeMeasuredFrontFaceWeightedSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (L σ α τ : ℝ)
    (u : R3 → ℂ) : ℝ :=
  ∫ y in boxCube 2 L,
    Real.exp (2 * τ * ksuPhi hm hma σ α (boxPoint e3 0 (L / 2) y + wedgeShift L)) *
      ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2

/-- Face-flux lower bound for `wedge_carleman_estimate_3D_complex`, extracted as a standalone
helper to keep elaboration fast. -/
private lemma wedge_carleman_face_bd_3D {L a m α τ : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hmL : L / 2 < m) (hma : m < a) (hτ : 0 < τ)
    (hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) α (x + wedgeShift L) ∧
      -ksuPhiDeriv hm hma (-1) α (x + wedgeShift L) ≤ 3 / 2)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hbdry : VanishesOnBoxBdry3D L u) :
    let sL := wedgeShift L
    let r := ksuR hm hma
    let φ := ksuPhi hm hma (-1) α
    let φ' := ksuPhiDeriv hm hma (-1) α
    let W : R3 → ℝ := fun y => Real.sqrt (r y) * Real.exp (τ * φ y)
    let w_re : R3 → ℝ := fun x => W (x + sL) * (u x).re
    let w_im : R3 → ℝ := fun x => W (x + sL) * (u x).im
    L * τ * threeOppositeFacesWeightedSq hm hma L (-1) α τ u -
      3 * (a - L / 2) * τ * wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) α τ u ≤
      (∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
            dR3 j w_re (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y + sL)) -
         (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
            dR3 j w_re (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y + sL)))) +
      (∑ j : Fin 3, 2 * τ *
        ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
            dR3 j w_im (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y + sL)) -
         (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
            dR3 j w_im (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y + sL)))) := by
  intro sL r φ φ' W w_re w_im
  have hW_cd : ContDiff ℝ 2 W := by
    have hr_s : ContDiff ℝ 2 (fun y => Real.sqrt (r y)) := by
      rw [contDiff_iff_contDiffAt]; intro y
      exact ContDiffAt.sqrt (contDiff_ksuR hm hma).contDiffAt (ksuR_pos hm hma y).ne'
    exact hr_s.mul (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_ksuPhi hm hma (-1) α)))
  have hwre_cd : ContDiff ℝ 2 w_re :=
    (hW_cd.comp (contDiff_id.add contDiff_const)).mul (Complex.reCLM.contDiff.comp hu)
  have hwim_cd : ContDiff ℝ 2 w_im :=
    (hW_cd.comp (contDiff_id.add contDiff_const)).mul (Complex.imCLM.contDiff.comp hu)
  have hface_sum : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) →
      (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y + sL)) * ksuDisp a (boxPoint e3 j s y + sL) j *
          dR3 j w_re (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y + sL)) +
      (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y + sL)) * ksuDisp a (boxPoint e3 j s y + sL) j *
          dR3 j w_im (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y + sL)) =
      ∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y + sL)) * ksuDisp a (boxPoint e3 j s y + sL) j *
        (Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) := fun j s hs => by
    have hc_bp := continuous_boxPoint e3 j s
    have hc_bps : Continuous (fun y => boxPoint e3 j s y + sL) := hc_bp.add continuous_const
    have hD_c : Continuous (fun z => ksuDisp a z j) := by
      have heq : (fun z => ksuDisp a z j) = fun z => z j - (if j = 0 then a else 0) :=
        funext fun z => by rw [ksuDisp_apply]; split_ifs with hj <;> simp [hj]
      rw [heq]; exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.sub continuous_const
    have hr_c : Continuous r := (contDiff_ksuR hm hma (n := 1)).continuous
    have hφ'_c : Continuous φ' := (contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous
    have h1 : IntegrableOn (fun y => (-φ' (boxPoint e3 j s y + sL)) *
        ksuDisp a (boxPoint e3 j s y + sL) j *
        dR3 j w_re (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y + sL)) (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L (((((hφ'_c.comp hc_bps).neg).mul (hD_c.comp hc_bps)).mul
        (((continuous_dR3_ksu j (hwre_cd.of_le (by norm_num))).comp hc_bp).pow 2)).div
          (hr_c.comp hc_bps) fun y => (ksuR_pos hm hma _).ne')
    have h2 : IntegrableOn (fun y => (-φ' (boxPoint e3 j s y + sL)) *
        ksuDisp a (boxPoint e3 j s y + sL) j *
        dR3 j w_im (boxPoint e3 j s y) ^ 2 / r (boxPoint e3 j s y + sL)) (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L (((((hφ'_c.comp hc_bps).neg).mul (hD_c.comp hc_bps)).mul
        (((continuous_dR3_ksu j (hwim_cd.of_le (by norm_num))).comp hc_bp).pow 2)).div
          (hr_c.comp hc_bps) fun y => (ksuR_pos hm hma _).ne')
    rw [← integral_add h1 h2]
    refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
    have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
      fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hu0 : u (boxPoint e3 j s y) = 0 := by
      rcases hs with rfl | rfl
      · exact (hbdry j y hy_icc).1
      · exact (hbdry j y hy_icc).2
    have hW_d : DifferentiableAt ℝ (fun z => W (z + sL)) (boxPoint e3 j s y) :=
      ((hW_cd.of_le (by norm_num)).comp (contDiff_id.add contDiff_const)).differentiable
        one_ne_zero _
    have hure_d : DifferentiableAt ℝ (fun z => (u z).re) (boxPoint e3 j s y) :=
      (Complex.reCLM.contDiff.comp (hu.of_le (by norm_num))).differentiable one_ne_zero _
    have huim_d : DifferentiableAt ℝ (fun z => (u z).im) (boxPoint e3 j s y) :=
      (Complex.imCLM.contDiff.comp (hu.of_le (by norm_num))).differentiable one_ne_zero _
    have hd_re : dR3 j w_re (boxPoint e3 j s y) =
        W (boxPoint e3 j s y + sL) * (dirDeriv e3 j u (boxPoint e3 j s y)).re := by
      change dR3 j (fun z => W (z + sL) * (u z).re) (boxPoint e3 j s y) = _
      rw [dR3_mul hW_d hure_d j, hu0]; simp only [Complex.zero_re, mul_zero, zero_add]
      congr 1; unfold dR3 dirDeriv
      have hfd := ((hu.of_le (by norm_num)).differentiable one_ne_zero
        (boxPoint e3 j s y)).hasFDerivAt
      have hcomp := (Complex.reCLM.hasFDerivAt).comp (boxPoint e3 j s y) hfd
      change fderiv ℝ (Complex.reCLM ∘ u) (boxPoint e3 j s y) (e3 j) = _
      rw [hcomp.fderiv]; rfl
    have hd_im : dR3 j w_im (boxPoint e3 j s y) =
        W (boxPoint e3 j s y + sL) * (dirDeriv e3 j u (boxPoint e3 j s y)).im := by
      change dR3 j (fun z => W (z + sL) * (u z).im) (boxPoint e3 j s y) = _
      rw [dR3_mul hW_d huim_d j, hu0]; simp only [Complex.zero_im, mul_zero, zero_add]
      congr 1; unfold dR3 dirDeriv
      have hfd := ((hu.of_le (by norm_num)).differentiable one_ne_zero
        (boxPoint e3 j s y)).hasFDerivAt
      have hcomp := (Complex.imCLM.hasFDerivAt).comp (boxPoint e3 j s y) hfd
      change fderiv ℝ (Complex.imCLM ∘ u) (boxPoint e3 j s y) (e3 j) = _
      rw [hcomp.fderiv]; rfl
    rw [hd_re, hd_im]
    have hns : (dirDeriv e3 j u (boxPoint e3 j s y)).re ^ 2 +
        (dirDeriv e3 j u (boxPoint e3 j s y)).im ^ 2 =
        ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hW2 : W (boxPoint e3 j s y + sL) ^ 2 / r (boxPoint e3 j s y + sL) =
        Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) := by
      dsimp only [W]
      rw [mul_pow, Real.sq_sqrt (ksuR_pos hm hma _).le, ← Real.exp_nat_mul]
      have hex : (2 : ℕ) * (τ * φ (boxPoint e3 j s y + sL)) =
          2 * τ * φ (boxPoint e3 j s y + sL) := by push_cast; ring
      have hrne : ksuR hm hma (boxPoint e3 j s y + sL) ≠ 0 := (ksuR_pos hm hma _).ne'
      dsimp only [r]; rw [hex]; field_simp [hrne]
    have hrne : r (boxPoint e3 j s y + sL) ≠ 0 := (ksuR_pos hm hma _).ne'
    calc (-φ' (boxPoint e3 j s y + sL)) * ksuDisp a (boxPoint e3 j s y + sL) j *
            (W (boxPoint e3 j s y + sL) * (dirDeriv e3 j u (boxPoint e3 j s y)).re) ^ 2 /
              r (boxPoint e3 j s y + sL) +
          (-φ' (boxPoint e3 j s y + sL)) * ksuDisp a (boxPoint e3 j s y + sL) j *
            (W (boxPoint e3 j s y + sL) * (dirDeriv e3 j u (boxPoint e3 j s y)).im) ^ 2 /
              r (boxPoint e3 j s y + sL)
        = (-φ' (boxPoint e3 j s y + sL)) * ksuDisp a (boxPoint e3 j s y + sL) j *
            ((W (boxPoint e3 j s y + sL) ^ 2 / r (boxPoint e3 j s y + sL)) *
              ((dirDeriv e3 j u (boxPoint e3 j s y)).re ^ 2 +
                (dirDeriv e3 j u (boxPoint e3 j s y)).im ^ 2)) := by field_simp [hrne]; ring
      _ = _ := by rw [hW2, hns]
  have hbp_mem : ∀ (j : Fin 3) (s : ℝ), (s = L / 2 ∨ s = -L / 2) →
      ∀ y ∈ boxCube 2 L, boxPoint e3 j s y ∈ closedBox3 L := fun j s hs y hy => by
    rw [mem_closedBox3_iff]; intro k
    by_cases hkj : k = j
    · subst hkj; rw [boxPoint_e3_apply_same]
      rcases hs with rfl | rfl
      · exact (abs_of_pos (by linarith)).le
      · rw [neg_div, abs_neg, abs_of_pos (by linarith)]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
      rw [boxPoint_e3_apply_succAbove]
      have hi := hy i (Set.mem_univ i)
      exact abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
  have hface_int : ∀ (j : Fin 3) (s : ℝ),
      IntegrableOn (fun y => Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
        ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) (boxCube 2 L) volume := fun j s =>
    integrableOn_boxCubeR_ksu L
      ((Real.continuous_exp.comp (continuous_const.mul
        ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp
          ((continuous_boxPoint e3 j s).add continuous_const)))).mul
        (((continuous_dirDeriv e3 j (hu.of_le (by norm_num))).comp
          (continuous_boxPoint e3 j s)).norm.pow 2))
  have hface_int_w : ∀ (j : Fin 3) (s c : ℝ),
      IntegrableOn (fun y => c * (-φ' (boxPoint e3 j s y + sL)) *
        (Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2)) (boxCube 2 L) volume := fun j s c =>
    integrableOn_boxCubeR_ksu L
      ((continuous_const.mul (((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.comp
        ((continuous_boxPoint e3 j s).add continuous_const)).neg)).mul
        ((Real.continuous_exp.comp (continuous_const.mul
          ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp
            ((continuous_boxPoint e3 j s).add continuous_const)))).mul
          (((continuous_dirDeriv e3 j (hu.of_le (by norm_num))).comp
            (continuous_boxPoint e3 j s)).norm.pow 2)))
  have hdisp_bp : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ),
      ksuDisp a (boxPoint e3 j s y + sL) j =
        s + (if j = 0 then -a else L / 2) := fun j s y => by
    fin_cases j <;> simp [ksuDisp_apply, boxPoint_e3_apply_same, sL, wedgeShift, sub_eq_add_neg]
  rw [← Finset.sum_add_distrib]
  have hcomb : ∀ j : Fin 3,
      2 * τ * ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
            dR3 j w_re (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y + sL)) -
          (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
            dR3 j w_re (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y + sL))) +
      2 * τ * ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
            dR3 j w_im (boxPoint e3 j (L / 2) y) ^ 2 / r (boxPoint e3 j (L / 2) y + sL)) -
          (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y + sL)) *
            ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
            dR3 j w_im (boxPoint e3 j (-L / 2) y) ^ 2 / r (boxPoint e3 j (-L / 2) y + sL))) =
      2 * τ * ((∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (L / 2) y + sL)) *
          ksuDisp a (boxPoint e3 j (L / 2) y + sL) j *
          (Real.exp (2 * τ * φ (boxPoint e3 j (L / 2) y + sL)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (L / 2) y)‖ ^ 2)) -
        (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j (-L / 2) y + sL)) *
          ksuDisp a (boxPoint e3 j (-L / 2) y + sL) j *
          (Real.exp (2 * τ * φ (boxPoint e3 j (-L / 2) y + sL)) *
            ‖dirDeriv e3 j u (boxPoint e3 j (-L / 2) y)‖ ^ 2))) := fun j => by
    have hp := hface_sum j (L / 2) (Or.inl rfl)
    have hm' := hface_sum j (-L / 2) (Or.inr rfl)
    linear_combination (2 * τ) * hp - (2 * τ) * hm'
  simp_rw [hcomb, Fin.sum_univ_three]
  have h0p : -((3 / 2 : ℝ) * (a - L / 2)) * wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) α τ u ≤
      ∫ y in boxCube 2 L, (-φ' (boxPoint e3 0 (L / 2) y + sL)) *
        ksuDisp a (boxPoint e3 0 (L / 2) y + sL) 0 *
        (Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y + sL)) *
          ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2) := by
    unfold wedgeMeasuredFrontFaceWeightedSq
    rw [← integral_const_mul]
    have hcongr : (fun y => (-φ' (boxPoint e3 0 (L / 2) y + sL)) *
          ksuDisp a (boxPoint e3 0 (L / 2) y + sL) 0 *
          (Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y + sL)) *
            ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2)) =
        fun y => (L / 2 - a) * (-φ' (boxPoint e3 0 (L / 2) y + sL)) *
          (Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y + sL)) *
            ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2) := funext fun y => by
      rw [hdisp_bp]; simp only [↓reduceIte]; ring
    rw [hcongr]
    refine setIntegral_mono_on ((hface_int 0 (L / 2)).const_mul _)
      (hface_int_w 0 (L / 2) (L / 2 - a)) (measurableSet_boxCube 2 L) fun y hy => ?_
    have hhi := (hφ_bd _ (hbp_mem 0 (L / 2) (Or.inl rfl) y hy)).2
    have hnn : 0 ≤ Real.exp (2 * τ * φ (boxPoint e3 0 (L / 2) y + sL)) *
        ‖dirDeriv e3 0 u (boxPoint e3 0 (L / 2) y)‖ ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
  have hunm : ∀ (j : Fin 3) (s : ℝ) (hs : s = L / 2 ∨ s = -L / 2) (sgn c_disp : ℝ),
      (∀ y, sgn * ksuDisp a (boxPoint e3 j s y + sL) j = c_disp) → L ≤ c_disp →
      (L / 2) * (∫ y in boxCube 2 L, Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) ≤
      sgn * (∫ y in boxCube 2 L, (-φ' (boxPoint e3 j s y + sL)) *
        ksuDisp a (boxPoint e3 j s y + sL) j *
        (Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2)) :=
    fun j s hs sgn c_disp hc_eq hc_ge => by
      rw [← integral_const_mul, ← integral_const_mul]
      have hcongr : (fun y => sgn * ((-φ' (boxPoint e3 j s y + sL)) *
            ksuDisp a (boxPoint e3 j s y + sL) j *
            (Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
              ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2))) =
          fun y => c_disp * (-φ' (boxPoint e3 j s y + sL)) *
            (Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
              ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2) := funext fun y => by
        rw [← hc_eq y]; ring
      rw [hcongr]
      refine setIntegral_mono_on ((hface_int j s).const_mul _)
        (hface_int_w j s c_disp) (measurableSet_boxCube 2 L) fun y hy => ?_
      have hlo := (hφ_bd _ (hbp_mem j s hs y hy)).1
      have hnn : 0 ≤ Real.exp (2 * τ * φ (boxPoint e3 j s y + sL)) *
          ‖dirDeriv e3 j u (boxPoint e3 j s y)‖ ^ 2 := by positivity
      exact mul_le_mul_of_nonneg_right (by nlinarith) hnn
  have h0m := hunm 0 (-L / 2) (Or.inr rfl) (-1) (a + L / 2)
    (fun y => by rw [hdisp_bp]; simp only [↓reduceIte]; ring) (by linarith)
  have h1p := hunm 1 (L / 2) (Or.inl rfl) 1 L
    (fun y => by rw [hdisp_bp]; simp only [one_ne_zero, ↓reduceIte]; ring) le_rfl
  have h2p := hunm 2 (L / 2) (Or.inl rfl) 1 L
    (fun y => by rw [hdisp_bp]; simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]; ring) le_rfl
  have h1m_zero : ∫ y in boxCube 2 L, (-φ' (boxPoint e3 1 (-L / 2) y + sL)) *
      ksuDisp a (boxPoint e3 1 (-L / 2) y + sL) 1 *
      (Real.exp (2 * τ * φ (boxPoint e3 1 (-L / 2) y + sL)) *
        ‖dirDeriv e3 1 u (boxPoint e3 1 (-L / 2) y)‖ ^ 2) = 0 := by
    have h0 : ∀ y, ksuDisp a (boxPoint e3 1 (-L / 2) y + sL) 1 = 0 := fun y => by
      rw [hdisp_bp]; simp only [one_ne_zero, ↓reduceIte]; ring
    simp_rw [h0, mul_zero, zero_mul, integral_zero]
  have h2m_zero : ∫ y in boxCube 2 L, (-φ' (boxPoint e3 2 (-L / 2) y + sL)) *
      ksuDisp a (boxPoint e3 2 (-L / 2) y + sL) 2 *
      (Real.exp (2 * τ * φ (boxPoint e3 2 (-L / 2) y + sL)) *
        ‖dirDeriv e3 2 u (boxPoint e3 2 (-L / 2) y)‖ ^ 2) = 0 := by
    have h0 : ∀ y, ksuDisp a (boxPoint e3 2 (-L / 2) y + sL) 2 = 0 := fun y => by
      rw [hdisp_bp]; simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]; ring
    simp_rw [h0, mul_zero, zero_mul, integral_zero]
  rw [h1m_zero, h2m_zero]
  have h2τ : (0 : ℝ) ≤ 2 * τ := by positivity
  have h0p' := mul_le_mul_of_nonneg_left h0p h2τ
  have h0m' := mul_le_mul_of_nonneg_left h0m h2τ
  have h1p' := mul_le_mul_of_nonneg_left h1p h2τ
  have h2p' := mul_le_mul_of_nonneg_left h2p h2τ
  unfold threeOppositeFacesWeightedSq
  linarith

/-- **Shifted-Pole 3-Opposite-Face Complex Carleman Estimate on `Q_L`:**
With `wedgePole a L = (a, -L/2, -L/2)`, `σ = -1`, `α = c₀ / τ`, `a > m > L / 2`, and
`4 M_q² R_max⁴ ≤ c₀ τ²`:
the bulk weighted `L²` norm AND all three opposite unmeasured faces (`{x 0 = -L/2}`, `{x 1 = L/2}`,
`{x 2 = L/2}`, with coefficient `L * τ`!) are controlled by the bulk PDE residual plus ONLY the
single measured front face `{x 0 = +L/2}` — with ZERO terms on `{x 1 = -L/2}` or `{x 2 = -L/2}`! -/
theorem wedge_carleman_estimate_3D_complex {L a m c₀ M_q R_max τ : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hmL : L / 2 < m) (hma : m < a) (hc₀ : 0 < c₀) (hτ : 0 < τ)
    (_hRmax : 0 < R_max)
    (hR_le : ∀ x ∈ closedBox3 L, ksuR hm hma (x + wedgeShift L) ≤ R_max)
    (hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ∧
      -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ≤ 3 / 2)
    (hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2)
    {q : R3 → ℂ} (hq_cont : Continuous q) (hq_bd : ∀ x ∈ boxSetND e3 L, ‖q x‖ ≤ M_q)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hbdry : VanishesOnBoxBdry3D L u) :
    (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
        Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (x + wedgeShift L)) *
          ‖u x‖ ^ 2 / ksuR hm hma (x + wedgeShift L) ^ 2) +
      L * τ * threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ u ≤
      2 * (∫ x in boxSetND e3 L,
        ksuR hm hma (x + wedgeShift L) ^ 2 *
          Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (x + wedgeShift L)) *
          ‖-laplacian u x + q x * u x‖ ^ 2) +
      3 * (a - L / 2) * τ * wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) (c₀ / τ) τ u := by
  set sL := wedgeShift L
  set α := c₀ / τ
  set r := ksuR hm hma
  set φ := ksuPhi hm hma (-1) α
  set φ' := ksuPhiDeriv hm hma (-1) α
  have hshift_c : Continuous (fun z : R3 => z + sL) := continuous_id.add continuous_const
  let W : R3 → ℝ := fun y => Real.sqrt (r y) * Real.exp (τ * φ y)
  let u_tr : R3 → ℂ := fun y => u (y - sL)
  let w_re : R3 → ℝ := fun x => W (x + sL) * (u x).re
  let w_im : R3 → ℝ := fun x => W (x + sL) * (u x).im
  have hW_cd : ContDiff ℝ 2 W := by
    refine ContDiff.mul ?_ (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_ksuPhi hm hma (-1) α)))
    rw [contDiff_iff_contDiffAt]; intro z
    exact ContDiffAt.sqrt (contDiff_ksuR hm hma).contDiffAt (ksuR_pos hm hma z).ne'
  have hu_tr_cd : ContDiff ℝ 2 u_tr := hu.comp (contDiff_id.sub contDiff_const)
  have hwre_cd : ContDiff ℝ 2 w_re :=
    (hW_cd.comp (contDiff_id.add contDiff_const)).mul (Complex.reCLM.contDiff.comp hu)
  have hwim_cd : ContDiff ℝ 2 w_im :=
    (hW_cd.comp (contDiff_id.add contDiff_const)).mul (Complex.imCLM.contDiff.comp hu)
  have hbd_re : VanishesOnBoxBdry3DR L w_re := fun j y hy => by
    obtain ⟨h1, h2⟩ := hbdry j y hy
    exact ⟨by dsimp only [w_re]; rw [h1]; simp, by dsimp only [w_re]; rw [h2]; simp⟩
  have hbd_im : VanishesOnBoxBdry3DR L w_im := fun j y hy => by
    obtain ⟨h1, h2⟩ := hbdry j y hy
    exact ⟨by dsimp only [w_im]; rw [h1]; simp, by dsimp only [w_im]; rw [h2]; simp⟩
  have hid_re := wedge_carleman_identity_3D_real hL hm hmL hma (-1) α τ hwre_cd hbd_re
  have hid_im := wedge_carleman_identity_3D_real hL hm hmL hma (-1) α τ hwim_cd hbd_im
  have hατ3 : α * τ ^ 3 = c₀ * τ ^ 2 := by dsimp only [α]; field_simp [hτ.ne']
  have hnn_int : ∀ (g : R3 → ℝ), (∀ x, 0 ≤ g x) → 0 ≤ ∫ x in boxSetND e3 L, g x :=
    fun g hg => setIntegral_nonneg (measurableSet_boxSetND e3 L) fun x _ => hg x
  have hα_pos : 0 < α := div_pos hc₀ hτ
  let w_re_tr : R3 → ℝ := fun y => w_re (y - sL)
  let w_im_tr : R3 → ℝ := fun y => w_im (y - sL)
  have hwre_tr_eq : w_re_tr = fun y => W y * (u_tr y).re := funext fun y => by
    dsimp only [w_re_tr, w_re, u_tr]; rw [sub_add_cancel]
  have hwim_tr_eq : w_im_tr = fun y => W y * (u_tr y).im := funext fun y => by
    dsimp only [w_im_tr, w_im, u_tr]; rw [sub_add_cancel]
  have hlap_tr : ∀ x : R3, laplacian u_tr (x + sL) = laplacian u x := fun x => by
    rw [laplacian_eq_sum_dirDeriv2 e3 u_tr, laplacian_eq_sum_dirDeriv2 e3 u]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd1 : ∀ z : R3, dirDeriv e3 j u_tr z = dirDeriv e3 j u (z - sL) := fun z => by
      unfold dirDeriv u_tr
      have htr : HasFDerivAt (fun w : R3 => w - sL) (ContinuousLinearMap.id ℝ R3) z :=
        (hasFDerivAt_id z).sub_const sL
      have hcomp := ((hu.of_le (by norm_num)).differentiable one_ne_zero (z - sL)).hasFDerivAt.comp
        z htr
      change fderiv ℝ (u ∘ fun w => w - sL) z (e3 j) = _
      rw [hcomp.fderiv]; simp
    rw [← dirDeriv_dirDeriv e3 j hu_tr_cd, ← dirDeriv_dirDeriv e3 j hu]
    have hfun : dirDeriv e3 j u_tr = fun z => dirDeriv e3 j u (z - sL) := funext hd1
    have htr : HasFDerivAt (fun w : R3 => w - sL) (ContinuousLinearMap.id ℝ R3) (x + sL) :=
      (hasFDerivAt_id (x + sL)).sub_const sL
    have hdd : ContDiff ℝ 1 (dirDeriv e3 j u) :=
      (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hu).2.2
    have hcomp := (hdd.differentiable one_ne_zero _).hasFDerivAt.comp (x + sL) htr
    rw [hfun]
    change fderiv ℝ (dirDeriv e3 j u ∘ fun w => w - sL) (x + sL) (e3 j) =
      fderiv ℝ (dirDeriv e3 j u) x (e3 j)
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      add_sub_cancel_right]
  have hlhs_eq :
      (∫ x in boxSetND e3 L, ksuConjOpR hm hma (-1) α τ w_re_tr (x + sL) ^ 2 / r (x + sL) ^ 3) +
      (∫ x in boxSetND e3 L, ksuConjOpR hm hma (-1) α τ w_im_tr (x + sL) ^ 2 / r (x + sL) ^ 3) =
      ∫ x in boxSetND e3 L,
        r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) * ‖-laplacian u x‖ ^ 2 := by
    have hcont_w : ∀ {w : R3 → ℝ}, ContDiff ℝ 2 w →
        Continuous (fun x => ksuConjOpR hm hma (-1) α τ w (x + sL) ^ 2 / r (x + sL) ^ 3) :=
      fun {w} hw => by
        have hc : Continuous (ksuConjOpR hm hma (-1) α τ w) := by
          unfold ksuConjOpR ksuSymOpR ksuAntiOpR lapR3
          refine ((((contDiff_ksuR hm hma (n := 1)).continuous.pow 2).neg.mul
            (continuous_finsetSum_ksu _ fun j _ => continuous_dR3_2_ksu j j hw)).add
            (continuous_finsetSum_ksu _ fun k _ =>
              (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).mul
                (continuous_dR3_ksu k (hw.of_le (by norm_num)))))).add
            ((continuous_const.sub (continuous_const.mul
              ((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.pow 2))).mul
                hw.continuous) |>.add
            (((continuous_const.mul (contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous).mul
              (continuous_finsetSum_ksu _ fun k _ =>
                (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.sub continuous_const).mul
                  (continuous_dR3_ksu k (hw.of_le (by norm_num)))))).add
              (continuous_const.mul hw.continuous))
        exact ((hc.comp hshift_c).pow 2).div
          (((contDiff_ksuR hm hma (n := 1)).continuous.comp hshift_c).pow 3)
          fun x => pow_ne_zero 3 (ksuR_pos hm hma _).ne'
    have hwre_tr_cd : ContDiff ℝ 2 w_re_tr := hwre_cd.comp (contDiff_id.sub contDiff_const)
    have hwim_tr_cd : ContDiff ℝ 2 w_im_tr := hwim_cd.comp (contDiff_id.sub contDiff_const)
    rw [← integral_add (integrableOn_box3_R_ksu (hcont_w hwre_tr_cd))
        (integrableOn_box3_R_ksu (hcont_w hwim_tr_cd))]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => ?_
    have hx0 : |(x + sL) 0| < m := by
      have h0 := hx 0; rw [inner_e3_apply] at h0
      have hs0 : (x + sL) 0 = x 0 := by simp [sL, wedgeShift]
      rw [hs0]; exact abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
    have hWu_cd : ContDiff ℝ 2 (fun z => (W z : ℂ) * u_tr z) :=
      (Complex.ofRealCLM.contDiff.comp hW_cd).mul hu_tr_cd
    have hsp := ksuConjOpC_split hm hma (-1) α τ hWu_cd (x + sL)
    have hcj := ksuConjOpC_exp_mul hm hma (-1) α τ hu_tr_cd hx0
    have hre_w : (fun z => ((W z : ℂ) * u_tr z).re) = w_re_tr := by
      rw [hwre_tr_eq]; ext z; simp
    have him_w : (fun z => ((W z : ℂ) * u_tr z).im) = w_im_tr := by
      rw [hwim_tr_eq]; ext z; simp
    rw [hre_w, him_w] at hsp
    have hnsq : ‖ksuConjOpC hm hma (-1) α τ (fun z => (W z : ℂ) * u_tr z) (x + sL)‖ ^ 2 =
        ksuConjOpR hm hma (-1) α τ w_re_tr (x + sL) ^ 2 +
          ksuConjOpR hm hma (-1) α τ w_im_tr (x + sL) ^ 2 := by
      rw [hsp, Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have hnsq2 : ‖ksuConjOpC hm hma (-1) α τ (fun z => (W z : ℂ) * u_tr z) (x + sL)‖ ^ 2 =
        (r (x + sL) ^ 2 * W (x + sL)) ^ 2 * ‖-laplacian u x‖ ^ 2 := by
      rw [hcj, hlap_tr x, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hWsq : (r (x + sL) ^ 2 * W (x + sL)) ^ 2 / r (x + sL) ^ 3 =
        r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) := by
      dsimp only [W]
      rw [mul_pow, mul_pow, Real.sq_sqrt (ksuR_pos hm hma _).le, ← Real.exp_nat_mul]
      have hex : (2 : ℕ) * (τ * φ (x + sL)) = 2 * τ * φ (x + sL) := by push_cast; ring
      rw [hex]; field_simp [(ksuR_pos hm hma _).ne']; ring
    calc ksuConjOpR hm hma (-1) α τ w_re_tr (x + sL) ^ 2 / r (x + sL) ^ 3 +
            ksuConjOpR hm hma (-1) α τ w_im_tr (x + sL) ^ 2 / r (x + sL) ^ 3
        = (ksuConjOpR hm hma (-1) α τ w_re_tr (x + sL) ^ 2 +
            ksuConjOpR hm hma (-1) α τ w_im_tr (x + sL) ^ 2) / r (x + sL) ^ 3 := by ring
      _ = ((r (x + sL) ^ 2 * W (x + sL)) ^ 2 / r (x + sL) ^ 3) * ‖-laplacian u x‖ ^ 2 := by
          rw [← hnsq, hnsq2]; ring
      _ = _ := by rw [hWsq]
  have hbulk_ge :
      c₀ * τ ^ 2 * (∫ x in boxSetND e3 L,
          Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2) ≤
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, φ' (x + sL) ^ 2 * w_re x ^ 2 / r (x + sL) ^ 3) +
      4 * α * τ ^ 3 * (∫ x in boxSetND e3 L, φ' (x + sL) ^ 2 * w_im x ^ 2 / r (x + sL) ^ 3) := by
    rw [← mul_add, mul_assoc 4 α (τ ^ 3), hατ3]
    have hc_r : Continuous (fun x => φ' (x + sL) ^ 2 * w_re x ^ 2 / r (x + sL) ^ 3) :=
      ((((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.comp hshift_c).pow 2).mul
        (hwre_cd.continuous.pow 2)).div
        (((contDiff_ksuR hm hma (n := 1)).continuous.comp hshift_c).pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma _).ne'
    have hc_i : Continuous (fun x => φ' (x + sL) ^ 2 * w_im x ^ 2 / r (x + sL) ^ 3) :=
      ((((contDiff_ksuPhiDeriv hm hma (-1) α (n := 1)).continuous.comp hshift_c).pow 2).mul
        (hwim_cd.continuous.pow 2)).div
        (((contDiff_ksuR hm hma (n := 1)).continuous.comp hshift_c).pow 3)
        fun x => pow_ne_zero 3 (ksuR_pos hm hma _).ne'
    have hc_l : Continuous (fun x =>
        Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp hshift_c))).mul
        (hu.continuous.norm.pow 2)).div
        (((contDiff_ksuR hm hma (n := 1)).continuous.comp hshift_c).pow 2)
        fun x => pow_ne_zero 2 (ksuR_pos hm hma _).ne'
    rw [← integral_add (integrableOn_box3_R_ksu hc_r) (integrableOn_box3_R_ksu hc_i),
        show 4 * (c₀ * τ ^ 2) * (∫ x in boxSetND e3 L, _) =
          c₀ * τ ^ 2 * ∫ x in boxSetND e3 L,
            4 * (φ' (x + sL) ^ 2 * w_re x ^ 2 / r (x + sL) ^ 3 +
              φ' (x + sL) ^ 2 * w_im x ^ 2 / r (x + sL) ^ 3) by
          rw [integral_const_mul]; ring]
    refine mul_le_mul_of_nonneg_left
      (setIntegral_mono_on (integrableOn_box3_R_ksu hc_l)
        ((integrableOn_box3_R_ksu hc_r).add (integrableOn_box3_R_ksu hc_i) |>.const_mul 4)
        (measurableSet_boxSetND e3 L) fun x hx => ?_) (by positivity)
    have hφ2 : (1 / 4 : ℝ) ≤ φ' (x + sL) ^ 2 := by
      have hlo := (hφ_bd x (boxSetND_subset_closedBox3 L hx)).1; nlinarith
    have hW2 : (w_re x ^ 2 + w_im x ^ 2) / r (x + sL) ^ 3 =
        Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2 := by
      dsimp only [w_re, w_im, W]
      have hns : (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hsq : Real.sqrt (r (x + sL)) ^ 2 = r (x + sL) := Real.sq_sqrt (ksuR_pos hm hma _).le
      have hex : Real.exp (τ * φ (x + sL)) ^ 2 = Real.exp (2 * τ * φ (x + sL)) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hrx := (ksuR_pos hm hma (x + sL)).ne'
      calc ((Real.sqrt (r (x + sL)) * Real.exp (τ * φ (x + sL)) * (u x).re) ^ 2 +
            (Real.sqrt (r (x + sL)) * Real.exp (τ * φ (x + sL)) * (u x).im) ^ 2) / r (x + sL) ^ 3
          = (Real.sqrt (r (x + sL)) ^ 2 * Real.exp (τ * φ (x + sL)) ^ 2 *
              ((u x).re ^ 2 + (u x).im ^ 2)) / r (x + sL) ^ 3 := by ring
        _ = (r (x + sL) * Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2) / r (x + sL) ^ 3 := by
            rw [hsq, hex, hns]
        _ = Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2 := by field_simp [hrx]
    have hnn : 0 ≤ Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2 := by positivity
    calc Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2
        ≤ (4 * φ' (x + sL) ^ 2) * (Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2) := by
          nlinarith
      _ = 4 * (φ' (x + sL) ^ 2 * w_re x ^ 2 / r (x + sL) ^ 3 +
            φ' (x + sL) ^ 2 * w_im x ^ 2 / r (x + sL) ^ 3) := by rw [← hW2]; ring
  have h3_bd := wedge_carleman_face_bd_3D hL hm hmL hma hτ hφ_bd hu hbdry
  have hzero_q :
      c₀ * τ ^ 2 * (∫ x in boxSetND e3 L,
          Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2) +
        L * τ * threeOppositeFacesWeightedSq hm hma L (-1) α τ u ≤
      (∫ x in boxSetND e3 L, r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) *
        ‖-laplacian u x‖ ^ 2) +
        3 * (a - L / 2) * τ * wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) α τ u := by
    have hSre := hnn_int (fun x => ksuSymOpR hm hma (-1) α τ w_re_tr (x + sL) ^ 2 /
      r (x + sL) ^ 3) fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma _).le 3)
    have hAre := hnn_int (fun x => ksuAntiOpR hm hma (-1) α τ w_re_tr (x + sL) ^ 2 /
      r (x + sL) ^ 3) fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma _).le 3)
    have hSim := hnn_int (fun x => ksuSymOpR hm hma (-1) α τ w_im_tr (x + sL) ^ 2 /
      r (x + sL) ^ 3) fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma _).le 3)
    have hAim := hnn_int (fun x => ksuAntiOpR hm hma (-1) α τ w_im_tr (x + sL) ^ 2 /
      r (x + sL) ^ 3) fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma _).le 3)
    have hDre := hnn_int (fun x => (∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w_re x) ^ 2 /
      r (x + sL) ^ 3) fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma _).le 3)
    have hDim := hnn_int (fun x => (∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w_im x) ^ 2 /
      r (x + sL) ^ 3) fun x => div_nonneg (sq_nonneg _) (pow_nonneg (ksuR_pos hm hma _).le 3)
    have h4ατ : 0 ≤ 4 * α * τ := by positivity
    have hD1 : 0 ≤ 4 * α * τ * (∫ x in boxSetND e3 L,
        (∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w_re x) ^ 2 / r (x + sL) ^ 3) :=
      mul_nonneg h4ατ hDre
    have hD2 : 0 ≤ 4 * α * τ * (∫ x in boxSetND e3 L,
        (∑ k : Fin 3, ksuDisp a (x + sL) k * dR3 k w_im x) ^ 2 / r (x + sL) ^ 3) :=
      mul_nonneg h4ατ hDim
    have hsum_id : (∫ x in boxSetND e3 L, r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) *
          ‖-laplacian u x‖ ^ 2) = _ := hlhs_eq.symm.trans (congrArg₂ (· + ·) hid_re hid_im)
    linarith
  have hlap_c : Continuous (laplacian u) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 u)]
    exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hu
  have hq_split :
      ∫ x in boxSetND e3 L, r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) *
        ‖-laplacian u x‖ ^ 2 ≤
      2 * (∫ x in boxSetND e3 L, r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) *
        ‖-laplacian u x + q x * u x‖ ^ 2) +
      (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
        Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2) := by
    have hc_l : Continuous (fun x => r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) *
        ‖-laplacian u x‖ ^ 2) :=
      ((((contDiff_ksuR hm hma (n := 1)).continuous.comp hshift_c).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul
          ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp hshift_c)))).mul
        (hlap_c.neg.norm.pow 2)
    have hc_r1 : Continuous (fun x => r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) *
        ‖-laplacian u x + q x * u x‖ ^ 2) :=
      ((((contDiff_ksuR hm hma (n := 1)).continuous.comp hshift_c).pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul
          ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp hshift_c)))).mul
        ((hlap_c.neg.add (hq_cont.mul hu.continuous)).norm.pow 2)
    have hc_r2 : Continuous (fun x =>
        Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2) :=
      ((Real.continuous_exp.comp (continuous_const.mul
        ((contDiff_ksuPhi hm hma (-1) α (n := 1)).continuous.comp hshift_c))).mul
        (hu.continuous.norm.pow 2)).div
        (((contDiff_ksuR hm hma (n := 1)).continuous.comp hshift_c).pow 2)
        fun x => pow_ne_zero 2 (ksuR_pos hm hma _).ne'
    have hi_r1 := (integrableOn_box3_R_ksu (L := L) hc_r1).const_mul 2
    have hi_r2 := (integrableOn_box3_R_ksu (L := L) hc_r2).const_mul ((c₀ / 2) * τ ^ 2)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi_r1 hi_r2]
    refine setIntegral_mono_on (integrableOn_box3_R_ksu hc_l) (hi_r1.add hi_r2)
      (measurableSet_boxSetND e3 L) fun x hx => ?_
    have hrx : 0 < r (x + sL) := ksuR_pos hm hma _
    have htri : ‖-laplacian u x‖ ≤ ‖-laplacian u x + q x * u x‖ + ‖q x * u x‖ := by
      have h1 : -laplacian u x = (-laplacian u x + q x * u x) - q x * u x := by ring
      conv_lhs => rw [h1]
      exact norm_sub_le (-laplacian u x + q x * u x) (q x * u x)
    have h2 : ‖-laplacian u x‖ ^ 2 ≤ 2 * ‖-laplacian u x + q x * u x‖ ^ 2 +
        2 * ‖q x * u x‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith only [hsq, sq_nonneg (‖-laplacian u x + q x * u x‖ - ‖q x * u x‖)]
    have hqu : ‖q x * u x‖ ^ 2 ≤ M_q ^ 2 * ‖u x‖ ^ 2 := by
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hq_bd x hx) 2)
        (sq_nonneg _)
    have hr4 : r (x + sL) ^ 4 ≤ R_max ^ 4 :=
      pow_le_pow_left₀ hrx.le (hR_le x (boxSetND_subset_closedBox3 L hx)) 4
    have hcoef : 2 * M_q ^ 2 * r (x + sL) ^ 2 ≤ (c₀ / 2) * τ ^ 2 / r (x + sL) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hrx 2)]
      have h1 : 2 * M_q ^ 2 * r (x + sL) ^ 2 * r (x + sL) ^ 2 =
          2 * M_q ^ 2 * r (x + sL) ^ 4 := by ring
      rw [h1]; nlinarith only [hr4, hτ_q, sq_nonneg M_q]
    have hmul_u :=
      mul_le_mul_of_nonneg_right hcoef
        (mul_nonneg (Real.exp_pos (2 * τ * φ (x + sL))).le (sq_nonneg ‖u x‖))
    have hnn_w : 0 ≤ r (x + sL) ^ 2 * Real.exp (2 * τ * φ (x + sL)) := by positivity
    have hstep1 := mul_le_mul_of_nonneg_left (h2.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hqu zero_le_two))) hnn_w
    have hrew : (c₀ / 2) * τ ^ 2 / r (x + sL) ^ 2 *
          (Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2) =
        (c₀ / 2) * τ ^ 2 * (Real.exp (2 * τ * φ (x + sL)) * ‖u x‖ ^ 2 / r (x + sL) ^ 2) := by
      ring
    linarith only [hstep1, hmul_u, hrew]
  linarith only [hzero_q, hq_split]

end WedgeCarlemanOnCube

/-! ## Section 2: `ℤ/2 × ℤ/2` Non-Stationary-Phase Cross-Term Cancellation -/

section WedgeNonStationaryPhase


private lemma dR3_ksuNegY0 {a m : ℝ} (hm : 0 < m) (hma : m < a) {x : R3} (hx : |x 0| < m)
    (j : Fin 3) : dR3 j (ksuNegY0 hm hma) x = if j = 0 then -1 else 0 := by
  unfold dR3
  rw [(ksuNegY0_eventuallyEq hm hma hx).fderiv_eq]
  have hp0 : DifferentiableAt ℝ (fun z : R3 => z 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
  change dR3 j (fun z : R3 => a - z 0) x = _
  rw [dR3_sub (differentiableAt_const a) hp0 j, dR3_const, dR3_coord 0 j x]
  split_ifs <;> ring

private lemma dR3_neg {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    dR3 j (fun z => -f z) x = -dR3 j f x := by
  have h := dR3_const_mul (-1) hf j
  simpa using h

private lemma dR3_div {f g : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hg0 : g x ≠ 0) (j : Fin 3) :
    dR3 j (fun z => f z / g z) x = (dR3 j f x * g x - f x * dR3 j g x) / g x ^ 2 := by
  have hfun : (fun z => f z / g z) = fun z => f z * (g z)⁻¹ := funext fun z => div_eq_mul_inv _ _
  rw [hfun, dR3_mul hf (hg.fun_inv hg0) j, dR3_inv hg hg0 j]
  field_simp [hg0]
  ring

private lemma dR3_arctan {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (j : Fin 3) :
    dR3 j (fun z => Real.arctan (f z)) x = (1 + f x ^ 2)⁻¹ * dR3 j f x := by
  unfold dR3
  have h := (Real.hasDerivAt_arctan (f x)).comp_hasFDerivAt x hf.hasFDerivAt
  change fderiv ℝ (Real.arctan ∘ f) x (e3 j) = _
  rw [h.fderiv]
  simp [smul_eq_mul]

private lemma dR3_ksuYp (c s : ℝ) (j : Fin 3) (x : R3) :
    dR3 j (ksuYp c s) x = (if j = 1 then c else 0) + (if j = 2 then s else 0) := by
  unfold ksuYp
  have h1 : DifferentiableAt ℝ (fun z : R3 => z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun z : R3 => z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  rw [dR3_add (h1.const_mul c) (h2.const_mul s) j,
    dR3_const_mul c h1 j, dR3_const_mul s h2 j, dR3_coord 1 j x, dR3_coord 2 j x]
  split_ifs <;> ring

private lemma dR3_ksuYq (c s : ℝ) (j : Fin 3) (x : R3) :
    dR3 j (ksuYq c s) x = (if j = 1 then -s else 0) + (if j = 2 then c else 0) := by
  unfold ksuYq
  have h1 : DifferentiableAt ℝ (fun z : R3 => z 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun z : R3 => z 2) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
  rw [dR3_add (h1.const_mul (-s)) (h2.const_mul c) j,
    dR3_const_mul (-s) h1 j, dR3_const_mul c h2 j, dR3_coord 1 j x, dR3_coord 2 j x]
  split_ifs <;> ring

private lemma dR3_ksuRPerpSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {x : R3}
    (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuRPerpSq hm hma c s) x =
      2 * ksuNegY0 hm hma x * (if j = 0 then -1 else 0) +
      2 * ksuYq c s x * ((if j = 1 then -s else 0) + (if j = 2 then c else 0)) := by
  unfold ksuRPerpSq
  have hy0 : DifferentiableAt ℝ (ksuNegY0 hm hma) x :=
    (contDiff_ksuNegY0 hm hma (n := 1)).differentiable one_ne_zero x
  have hyq : DifferentiableAt ℝ (ksuYq c s) x :=
    (contDiff_ksuYq c s (n := 1)).differentiable one_ne_zero x
  rw [dR3_add (hy0.fun_pow 2) (hyq.fun_pow 2) j, dR3_pow hy0 2 j, dR3_pow hyq 2 j,
    dR3_ksuNegY0 hm hma hx j, dR3_ksuYq c s j x]
  simp only [Nat.cast_ofNat]
  ring

private lemma dR3_ksuRPerp {a m : ℝ} (hm : 0 < m) (hma : m < a) (c s : ℝ) {x : R3}
    (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuRPerp hm hma c s) x =
      (ksuNegY0 hm hma x * (if j = 0 then -1 else 0) +
        ksuYq c s x * ((if j = 1 then -s else 0) + (if j = 2 then c else 0))) /
      ksuRPerp hm hma c s x := by
  unfold ksuRPerp
  have hd : DifferentiableAt ℝ (ksuRPerpSq hm hma c s) x :=
    (contDiff_ksuRPerpSq hm hma c s (n := 1)).differentiable one_ne_zero x
  rw [dR3_sqrt hd (ksuRPerpSq_pos hm hma c s x).ne' j, dR3_ksuRPerpSq hm hma c s hx j]
  have hrp : Real.sqrt (ksuRPerpSq hm hma c s x) ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  field_simp [hrp]

private lemma dR3_ksuPsi {a m : ℝ} (hm : 0 < m) (hma : m < a) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    {x : R3} (hx : |x 0| < m) (j : Fin 3) :
    dR3 j (ksuPsi hm hma c s) x =
      (ksuYp c s x * (ksuNegY0 hm hma x * (if j = 0 then -1 else 0) +
          ksuYq c s x * ((if j = 1 then -s else 0) + (if j = 2 then c else 0))) -
        ksuRPerpSq hm hma c s x * ((if j = 1 then c else 0) + (if j = 2 then s else 0))) /
      (ksuRPerp hm hma c s x * ksuRSq hm hma x) := by
  unfold ksuPsi
  have hyp : DifferentiableAt ℝ (ksuYp c s) x :=
    (contDiff_ksuYp c s (n := 1)).differentiable one_ne_zero x
  have hrp : DifferentiableAt ℝ (ksuRPerp hm hma c s) x :=
    (contDiff_ksuRPerp hm hma c s (n := 1)).differentiable one_ne_zero x
  have hrp0 : ksuRPerp hm hma c s x ≠ 0 := (ksuRPerp_pos hm hma c s x).ne'
  have hr20 : ksuRSq hm hma x ≠ 0 := (ksuRSq_pos hm hma x).ne'
  have hq : DifferentiableAt ℝ (fun z => ksuYp c s z / ksuRPerp hm hma c s z) x :=
    ((contDiff_ksuYp c s (n := 1)).div (contDiff_ksuRPerp hm hma c s (n := 1))
      fun z => (ksuRPerp_pos hm hma c s z).ne').differentiable one_ne_zero x
  have hat : DifferentiableAt ℝ (fun z => Real.arctan (ksuYp c s z / ksuRPerp hm hma c s z)) x :=
    ((Real.hasDerivAt_arctan _).comp_hasFDerivAt x hq.hasFDerivAt).differentiableAt
  rw [dR3_sub (differentiableAt_const _) hat j,
    dR3_const, dR3_arctan hq j, dR3_div hyp hrp hrp0 j,
    dR3_ksuYp c s j x, dR3_ksuRPerp hm hma c s hx j]
  have hrp_sq : ksuRPerp hm hma c s x ^ 2 = ksuRPerpSq hm hma c s x := ksuRPerp_sq hm hma c s x
  have hsum : ksuRPerpSq hm hma c s x + ksuYp c s x ^ 2 = ksuRSq hm hma x :=
    ksuRPerpSq_add_yp_sq hm hma hcs x
  have hrps0 : ksuRPerpSq hm hma c s x ≠ 0 := (ksuRPerpSq_pos hm hma c s x).ne'
  have h1p : 1 + (ksuYp c s x / ksuRPerp hm hma c s x) ^ 2 =
      ksuRSq hm hma x / ksuRPerpSq hm hma c s x := by
    rw [div_pow, hrp_sq]
    field_simp [hrps0]
    linarith [hsum]
  rw [h1p, hrp_sq]
  field_simp [hrp0, hrps0, hr20]
  rw [← hrp_sq]
  ring


/-- Origin-centered coordinate reflection `S₁(y) = (y 0, -y 1, y 2)`. -/
def reflSign1 (y : R3) : R3 := mk3 (y 0) (-y 1) (y 2)

/-- Origin-centered coordinate reflection `S₂(y) = (y 0, y 1, -y 2)`. -/
def reflSign2 (y : R3) : R3 := mk3 (y 0) (y 1) (-y 2)

/-- Origin-centered composite reflection `S₁₂(y) = (y 0, -y 1, -y 2)`. -/
def reflSign12 (y : R3) : R3 := mk3 (y 0) (-y 1) (-y 2)

lemma reflSign1_apply (y : R3) :
    reflSign1 y 0 = y 0 ∧ reflSign1 y 1 = -y 1 ∧ reflSign1 y 2 = y 2 :=
  ⟨rfl, rfl, rfl⟩

lemma reflSign2_apply (y : R3) :
    reflSign2 y 0 = y 0 ∧ reflSign2 y 1 = y 1 ∧ reflSign2 y 2 = -y 2 :=
  ⟨rfl, rfl, rfl⟩

lemma reflSign12_apply (y : R3) :
    reflSign12 y 0 = y 0 ∧ reflSign12 y 1 = -y 1 ∧ reflSign12 y 2 = -y 2 :=
  ⟨rfl, rfl, rfl⟩

lemma reflNeg_1_add_wedgeShift (L : ℝ) (x : R3) :
    reflNeg 1 L x + wedgeShift L = reflSign1 (x + wedgeShift L) := by
  ext k; rw [PiLp.add_apply]; fin_cases k
  · simp [reflSign1, reflNeg_apply_ne, wedgeShift]
  · simp [reflSign1, reflNeg_apply_self, wedgeShift]; ring
  · simp [reflSign1, reflNeg_apply_ne, wedgeShift]

lemma reflNeg_2_add_wedgeShift (L : ℝ) (x : R3) :
    reflNeg 2 L x + wedgeShift L = reflSign2 (x + wedgeShift L) := by
  ext k; rw [PiLp.add_apply]; fin_cases k
  · simp [reflSign2, reflNeg_apply_ne, wedgeShift]
  · simp [reflSign2, reflNeg_apply_ne, wedgeShift]
  · simp [reflSign2, reflNeg_apply_self, wedgeShift]; ring

lemma reflNeg_12_add_wedgeShift (L : ℝ) (x : R3) :
    reflNeg 1 L (reflNeg 2 L x) + wedgeShift L = reflSign12 (x + wedgeShift L) := by
  ext k; rw [PiLp.add_apply]; fin_cases k
  · simp [reflSign12, reflNeg_apply_ne, wedgeShift]
  · simp [reflSign12, reflNeg_apply_self, reflNeg_apply_ne, wedgeShift]; ring
  · simp [reflSign12, reflNeg_apply_ne, reflNeg_apply_self, wedgeShift]; ring

lemma reflSign1_involutive (y : R3) : reflSign1 (reflSign1 y) = y := by
  ext k; fin_cases k <;> simp [reflSign1]

lemma reflSign2_involutive (y : R3) : reflSign2 (reflSign2 y) = y := by
  ext k; fin_cases k <;> simp [reflSign2]

lemma reflSign12_involutive (y : R3) : reflSign12 (reflSign12 y) = y := by
  ext k; fin_cases k <;> simp [reflSign12]

private def reflSign1CLM : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := reflSign1
      map_add' := fun x y => by ext k; fin_cases k <;> simp [reflSign1]; ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp [reflSign1] }

private def reflSign2CLM : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := reflSign2
      map_add' := fun x y => by ext k; fin_cases k <;> simp [reflSign2]; ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp [reflSign2] }

private def reflSign12CLM : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := reflSign12
      map_add' := fun x y => by ext k; fin_cases k <;> simp [reflSign12] <;> ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp [reflSign12] }

lemma contDiff_reflSign1 {n : WithTop ℕ∞} : ContDiff ℝ n reflSign1 := reflSign1CLM.contDiff
lemma contDiff_reflSign2 {n : WithTop ℕ∞} : ContDiff ℝ n reflSign2 := reflSign2CLM.contDiff
lemma contDiff_reflSign12 {n : WithTop ℕ∞} : ContDiff ℝ n reflSign12 := reflSign12CLM.contDiff

lemma ksuNegY0_reflSign1 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuNegY0 hm hma (reflSign1 y) = ksuNegY0 hm hma y := by
  unfold ksuNegY0; rfl

lemma ksuNegY0_reflSign2 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuNegY0 hm hma (reflSign2 y) = ksuNegY0 hm hma y := by
  unfold ksuNegY0; rfl

lemma ksuRSq_reflSign1 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuRSq hm hma (reflSign1 y) = ksuRSq hm hma y := by
  unfold ksuRSq; rw [ksuNegY0_reflSign1]; simp [reflSign1]

lemma ksuRSq_reflSign2 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuRSq hm hma (reflSign2 y) = ksuRSq hm hma y := by
  unfold ksuRSq; rw [ksuNegY0_reflSign2]; simp [reflSign2]

lemma ksuRSq_reflSign12 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuRSq hm hma (reflSign12 y) = ksuRSq hm hma y := by
  unfold ksuRSq ksuNegY0; simp [reflSign12]

lemma ksuLogR_reflSign1 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuLogR hm hma (reflSign1 y) = ksuLogR hm hma y := by
  unfold ksuLogR; rw [ksuRSq_reflSign1]

lemma ksuLogR_reflSign2 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuLogR hm hma (reflSign2 y) = ksuLogR hm hma y := by
  unfold ksuLogR; rw [ksuRSq_reflSign2]

lemma ksuLogR_reflSign12 {a m : ℝ} (hm : 0 < m) (hma : m < a) (y : R3) :
    ksuLogR hm hma (reflSign12 y) = ksuLogR hm hma y := by
  unfold ksuLogR; rw [ksuRSq_reflSign12]

private lemma dR3_comp_reflSign1 {f : R3 → ℝ} {y : R3} (hf : DifferentiableAt ℝ f (reflSign1 y))
    (j : Fin 3) :
    dR3 j (fun z => f (reflSign1 z)) y = (if j = 1 then -1 else 1) * dR3 j f (reflSign1 y) := by
  unfold dR3
  have hcomp := hf.hasFDerivAt.comp y (reflSign1CLM.hasFDerivAt (x := y))
  change fderiv ℝ (f ∘ reflSign1) y (e3 j) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hev : reflSign1CLM (e3 j) = (if j = 1 then (-1 : ℝ) else 1) • e3 j := by
    ext k; fin_cases j <;> fin_cases k <;> simp [reflSign1CLM, reflSign1]
  rw [hev, map_smul, smul_eq_mul]

private lemma dR3_comp_reflSign2 {f : R3 → ℝ} {y : R3} (hf : DifferentiableAt ℝ f (reflSign2 y))
    (j : Fin 3) :
    dR3 j (fun z => f (reflSign2 z)) y = (if j = 2 then -1 else 1) * dR3 j f (reflSign2 y) := by
  unfold dR3
  have hcomp := hf.hasFDerivAt.comp y (reflSign2CLM.hasFDerivAt (x := y))
  change fderiv ℝ (f ∘ reflSign2) y (e3 j) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hev : reflSign2CLM (e3 j) = (if j = 2 then (-1 : ℝ) else 1) • e3 j := by
    ext k; fin_cases j <;> fin_cases k <;> simp [reflSign2CLM, reflSign2]
  rw [hev, map_smul, smul_eq_mul]

private lemma yp_eq_of_tan_eq {R2 p0 r0 p1 r1 : ℝ} (hR2 : 0 < R2) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (h0 : r0 ^ 2 + p0 ^ 2 = R2) (h1 : r1 ^ 2 + p1 ^ 2 = R2) (heq : p1 / r1 = p0 / r0) :
    p1 = p0 := by
  have hcr : p1 * r0 = p0 * r1 := (div_eq_div_iff hr1.ne' hr0.ne').mp heq
  have hsq : p1 ^ 2 * r0 ^ 2 = p0 ^ 2 * r1 ^ 2 := by
    calc p1 ^ 2 * r0 ^ 2 = (p1 * r0) ^ 2 := by ring
      _ = (p0 * r1) ^ 2 := by rw [hcr]
      _ = p0 ^ 2 * r1 ^ 2 := by ring
  have hR : p1 ^ 2 * R2 = p0 ^ 2 * R2 := by nlinarith
  have hp2 : p1 ^ 2 = p0 ^ 2 := mul_right_cancel₀ hR2.ne' hR
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp2 with h | h
  · exact h
  · have hsum : p0 * (r0 + r1) = 0 := by nlinarith
    have hp0 : p0 = 0 := (mul_eq_zero.mp hsum).resolve_right (by linarith)
    linarith

/-- **Non-Vanishing Gradient of the `S₁`-Reflected Phase Difference (`c ≠ 0`):**
On `{|y 0| < m}`, `∇(ψ(y) - ψ(S₁ y))` NEVER vanishes at any point: `∂₀ ≠ 0` when `y 1 ≠ 0`, and
`∂₁ = -2 c / r_⊥ ≠ 0` when `y 1 = 0`! -/
theorem wedge_phase_grad_pos_S1 {a m c s : ℝ} (hm : 0 < m) (hma : m < a)
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : c ≠ 0) {y : R3} (hy : |y 0| < m) :
    0 < ∑ j : Fin 3,
      dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y ^ 2 := by
  have hy1 : |(reflSign1 y) 0| < m := hy
  have hψ_d : ∀ z, DifferentiableAt ℝ (ksuPsi hm hma c s) z := fun z =>
    (contDiff_ksuPsi hm hma c s (n := 1)).differentiable one_ne_zero z
  have hψ1_d : DifferentiableAt ℝ (fun z => ksuPsi hm hma c s (reflSign1 z)) y :=
    (hψ_d _).comp y ((contDiff_reflSign1 (n := 1)).differentiable one_ne_zero y)
  by_cases hy_1 : y 1 = 0
  · have href_eq : reflSign1 y = y := by
      ext k; fin_cases k <;> simp [reflSign1, hy_1]
    have hd1 : dR3 1 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y =
        2 * dR3 1 (ksuPsi hm hma c s) y := by
      rw [dR3_sub (hψ_d y) hψ1_d 1, dR3_comp_reflSign1 (hψ_d _) 1, href_eq]; simp; ring
    have hdψ1 : dR3 1 (ksuPsi hm hma c s) y = -c / ksuRPerp hm hma c s y := by
      rw [dR3_ksuPsi hm hma hcs hy 1]
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, mul_zero, zero_add,
        (by decide : (1 : Fin 3) ≠ 2), add_zero]
      have hnum : ksuYp c s y * (ksuYq c s y * -s) - ksuRPerpSq hm hma c s y * c =
          -c * ksuRSq hm hma y := by
        have hsum := ksuRPerpSq_add_yp_sq hm hma hcs y
        unfold ksuYp at hsum ⊢; unfold ksuYq
        rw [hy_1] at hsum ⊢
        linear_combination -c * hsum
      rw [hnum]
      field_simp [(ksuRPerp_pos hm hma c s y).ne', (ksuRSq_pos hm hma y).ne']
    have hne : dR3 1 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y ≠ 0 := by
      rw [hd1, hdψ1]
      exact mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.mpr hc)
        (ksuRPerp_pos hm hma c s y).ne')
    calc 0 < dR3 1 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y ^ 2 :=
          sq_pos_of_ne_zero hne
      _ ≤ _ := Finset.single_le_sum
          (f := fun j : Fin 3 =>
            dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ (1 : Fin 3))
  · have hd0 : dR3 0 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y =
        (ksuNegY0 hm hma y / ksuRSq hm hma y) *
          (ksuYp c s (reflSign1 y) / ksuRPerp hm hma c s (reflSign1 y) -
            ksuYp c s y / ksuRPerp hm hma c s y) := by
      rw [dR3_sub (hψ_d y) hψ1_d 0, dR3_comp_reflSign1 (hψ_d _) 0,
        dR3_ksuPsi hm hma hcs hy 0, dR3_ksuPsi hm hma hcs hy1 0,
        ksuNegY0_reflSign1 hm hma y, ksuRSq_reflSign1 hm hma y]
      simp only [Fin.isValue, (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
        ↓reduceIte, one_mul, add_zero, mul_zero, sub_zero]
      field_simp [(ksuRPerp_pos hm hma c s y).ne', (ksuRPerp_pos hm hma c s (reflSign1 y)).ne',
        (ksuRSq_pos hm hma y).ne']
      ring
    have hne : dR3 0 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y ≠ 0 := by
      rw [hd0]
      refine mul_ne_zero (div_ne_zero (ksuNegY0_pos hm hma y).ne' (ksuRSq_pos hm hma y).ne') ?_
      intro hsub
      have htan := sub_eq_zero.mp hsub
      have hyp_eq := yp_eq_of_tan_eq (ksuRSq_pos hm hma y) (ksuRPerp_pos hm hma c s y)
        (ksuRPerp_pos hm hma c s (reflSign1 y))
        (by rw [ksuRPerp_sq]; exact ksuRPerpSq_add_yp_sq hm hma hcs y)
        (by rw [ksuRPerp_sq, ← ksuRSq_reflSign1 hm hma y]; exact ksuRPerpSq_add_yp_sq hm hma hcs _)
        htan
      unfold ksuYp at hyp_eq
      simp only [reflSign1_apply] at hyp_eq
      have h2cy : 2 * c * y 1 = 0 := by linarith
      exact (mul_ne_zero (mul_ne_zero two_ne_zero hc) hy_1) h2cy
    calc 0 < dR3 0 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y ^ 2 :=
          sq_pos_of_ne_zero hne
      _ ≤ _ := Finset.single_le_sum
          (f := fun j : Fin 3 =>
            dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign1 z)) y ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))

/-- **Non-Vanishing Gradient of the `S₂`-Reflected Phase Difference (`s ≠ 0`):**
On `{|y 0| < m}`, `∇(ψ(y) - ψ(S₂ y))` NEVER vanishes at any point: `∂₀ ≠ 0` when `y 2 ≠ 0`, and
`∂₂ = -2 s / r_⊥ ≠ 0` when `y 2 = 0`! -/
theorem wedge_phase_grad_pos_S2 {a m c s : ℝ} (hm : 0 < m) (hma : m < a)
    (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) {y : R3} (hy : |y 0| < m) :
    0 < ∑ j : Fin 3,
      dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y ^ 2 := by
  have hy2 : |(reflSign2 y) 0| < m := hy
  have hψ_d : ∀ z, DifferentiableAt ℝ (ksuPsi hm hma c s) z := fun z =>
    (contDiff_ksuPsi hm hma c s (n := 1)).differentiable one_ne_zero z
  have hψ2_d : DifferentiableAt ℝ (fun z => ksuPsi hm hma c s (reflSign2 z)) y :=
    (hψ_d _).comp y ((contDiff_reflSign2 (n := 1)).differentiable one_ne_zero y)
  by_cases hy_2 : y 2 = 0
  · have href_eq : reflSign2 y = y := by
      ext k; fin_cases k <;> simp [reflSign2, hy_2]
    have hd2 : dR3 2 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y =
        2 * dR3 2 (ksuPsi hm hma c s) y := by
      rw [dR3_sub (hψ_d y) hψ2_d 2, dR3_comp_reflSign2 (hψ_d _) 2, href_eq]; simp; ring
    have hdψ2 : dR3 2 (ksuPsi hm hma c s) y = -s / ksuRPerp hm hma c s y := by
      rw [dR3_ksuPsi hm hma hcs hy 2]
      simp only [Fin.isValue, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1),
        ↓reduceIte, mul_zero, zero_add]
      have hnum : ksuYp c s y * (ksuYq c s y * c) - ksuRPerpSq hm hma c s y * s =
          -s * ksuRSq hm hma y := by
        have hsum := ksuRPerpSq_add_yp_sq hm hma hcs y
        unfold ksuYp at hsum ⊢; unfold ksuYq
        rw [hy_2] at hsum ⊢
        linear_combination -s * hsum
      rw [hnum]
      field_simp [(ksuRPerp_pos hm hma c s y).ne', (ksuRSq_pos hm hma y).ne']
    have hne : dR3 2 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y ≠ 0 := by
      rw [hd2, hdψ2]
      exact mul_ne_zero two_ne_zero (div_ne_zero (neg_ne_zero.mpr hs)
        (ksuRPerp_pos hm hma c s y).ne')
    calc 0 < dR3 2 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y ^ 2 :=
          sq_pos_of_ne_zero hne
      _ ≤ _ := Finset.single_le_sum
          (f := fun j : Fin 3 =>
            dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ (2 : Fin 3))
  · have hd0 : dR3 0 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y =
        (ksuNegY0 hm hma y / ksuRSq hm hma y) *
          (ksuYp c s (reflSign2 y) / ksuRPerp hm hma c s (reflSign2 y) -
            ksuYp c s y / ksuRPerp hm hma c s y) := by
      rw [dR3_sub (hψ_d y) hψ2_d 0, dR3_comp_reflSign2 (hψ_d _) 0,
        dR3_ksuPsi hm hma hcs hy 0, dR3_ksuPsi hm hma hcs hy2 0,
        ksuNegY0_reflSign2 hm hma y, ksuRSq_reflSign2 hm hma y]
      simp only [Fin.isValue, (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2),
        ↓reduceIte, one_mul, add_zero, mul_zero, sub_zero]
      field_simp [(ksuRPerp_pos hm hma c s y).ne', (ksuRPerp_pos hm hma c s (reflSign2 y)).ne',
        (ksuRSq_pos hm hma y).ne']
      ring
    have hne : dR3 0 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y ≠ 0 := by
      rw [hd0]
      refine mul_ne_zero (div_ne_zero (ksuNegY0_pos hm hma y).ne' (ksuRSq_pos hm hma y).ne') ?_
      intro hsub
      have htan := sub_eq_zero.mp hsub
      have hyp_eq := yp_eq_of_tan_eq (ksuRSq_pos hm hma y) (ksuRPerp_pos hm hma c s y)
        (ksuRPerp_pos hm hma c s (reflSign2 y))
        (by rw [ksuRPerp_sq]; exact ksuRPerpSq_add_yp_sq hm hma hcs y)
        (by rw [ksuRPerp_sq, ← ksuRSq_reflSign2 hm hma y]; exact ksuRPerpSq_add_yp_sq hm hma hcs _)
        htan
      unfold ksuYp at hyp_eq
      simp only [reflSign2_apply] at hyp_eq
      have h2sy : 2 * s * y 2 = 0 := by linarith
      exact (mul_ne_zero (mul_ne_zero two_ne_zero hs) hy_2) h2sy
    calc 0 < dR3 0 (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y ^ 2 :=
          sq_pos_of_ne_zero hne
      _ ≤ _ := Finset.single_le_sum
          (f := fun j : Fin 3 =>
            dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign2 z)) y ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))

/-- **Non-Vanishing Gradient of the `S₁₂`-Reflected Phase Difference (All `(c, s) ∈ S¹`):**
Since `ψ(S₁₂ y) = π - ψ(y)`, `ψ(y) - ψ(S₁₂ y) = 2 ψ(y) - π`, whose squared gradient equals
`4 / r(y)² > 0` EVERYWHERE on `{|y 0| < m}` by the eikonal identity! -/
theorem wedge_phase_grad_pos_S12 {a m c s : ℝ} (hm : 0 < m) (hma : m < a)
    (hcs : c ^ 2 + s ^ 2 = 1) {y : R3} (hy : |y 0| < m) :
    0 < ∑ j : Fin 3,
      dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign12 z)) y ^ 2 := by
  have hfun : (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (reflSign12 z)) =
      fun z => 2 * ksuPsi hm hma c s z - Real.pi := funext fun z => by
    unfold ksuPsi ksuYp ksuRPerp ksuRPerpSq ksuYq ksuNegY0
    have h1 : (c * reflSign12 z 1 + s * reflSign12 z 2) = -(c * z 1 + s * z 2) := by
      simp [reflSign12]; ring
    have h2 : (-s * reflSign12 z 1 + c * reflSign12 z 2) ^ 2 = (-s * z 1 + c * z 2) ^ 2 := by
      simp [reflSign12]; ring
    have h3 : reflSign12 z 0 = z 0 := rfl
    rw [h1, h2, h3, neg_div, Real.arctan_neg]; ring
  rw [hfun]
  have hψ_d : DifferentiableAt ℝ (ksuPsi hm hma c s) y :=
    (contDiff_ksuPsi hm hma c s (n := 1)).differentiable one_ne_zero y
  have hd : ∀ j : Fin 3, dR3 j (fun z => 2 * ksuPsi hm hma c s z - Real.pi) y =
      2 * dR3 j (ksuPsi hm hma c s) y := fun j => by
    rw [dR3_sub (hψ_d.const_mul 2) (differentiableAt_const _) j, dR3_const, sub_zero,
      dR3_const_mul 2 hψ_d j]
  simp_rw [hd, mul_pow, ← Finset.mul_sum]
  have heik : ∑ j : Fin 3, dR3 j (ksuPsi hm hma c s) y ^ 2 = (ksuRSq hm hma y)⁻¹ := by
    rw [Fin.sum_univ_three, dR3_ksuPsi hm hma hcs hy 0, dR3_ksuPsi hm hma hcs hy 1,
      dR3_ksuPsi hm hma hcs hy 2]
    simp only [Fin.isValue, ↓reduceIte, (by decide : (0 : Fin 3) ≠ 1),
      (by decide : (0 : Fin 3) ≠ 2),
      (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (2 : Fin 3) ≠ 1), add_zero, zero_add, mul_zero, sub_zero]
    have hrp2 := ksuRPerp_sq hm hma c s y
    have hsum := ksuRPerpSq_add_yp_sq hm hma hcs y
    have hdef : ksuRPerpSq hm hma c s y = ksuNegY0 hm hma y ^ 2 + ksuYq c s y ^ 2 := rfl
    field_simp [(ksuRPerp_pos hm hma c s y).ne', (ksuRSq_pos hm hma y).ne']
    rw [hrp2]
    linear_combination
      (ksuYp c s y ^ 2 * ksuYq c s y ^ 2 + ksuRPerpSq hm hma c s y ^ 2) * hcs -
      ksuYp c s y ^ 2 * hdef +
      ksuRPerpSq hm hma c s y * hsum
  rw [heik]
  exact mul_pos (by norm_num) (inv_pos.mpr (ksuRSq_pos hm hma y))

/-- **Uniform Smooth Approximation of Continuous Compactly-Supported Real Functions on `Q_L`:**
For any `Continuous f : R3 → ℝ` vanishing outside `openBox3 (L - 2 * δ)` (`0 < δ < L / 2`) and
any `ε > 0`, `mollify3D h f` is `C²`, vanishes on `∂Q_L`, and approximates `f` uniformly within
`ε` on `closedBox3 L`. -/
lemma exists_smooth_bdry_zero_uniform_approx {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) (_hδL : δ < L / 2)
    {f : R3 → ℝ} (hf_cont : Continuous f)
    (hf_supp : ∀ x : R3, (∃ j : Fin 3, L / 2 - δ ≤ |x j|) → f x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : R3 → ℝ, ContDiff ℝ 2 g ∧ VanishesOnBoxBdry3DR L g ∧
      ∀ x : R3, |g x - f x| ≤ ε := by
  have hcs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox3 L) fun x hx => ?_
    rw [mem_closedBox3_iff]; intro j
    by_contra hgt; push Not at hgt
    exact hx (hf_supp x ⟨j, by linarith⟩)
  obtain ⟨Cf, hCf⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hf_cont.continuousOn
  have hf_bd : ∀ z : R3, |f z| ≤ max Cf 0 := fun z => by
    by_cases hz : z ∈ closedBox3 L
    · exact (hCf z hz).trans (le_max_left _ _)
    · have hex : ∃ j : Fin 3, L / 2 - δ ≤ |z j| := by
        by_contra hall; push Not at hall
        exact hz (mem_closedBox3_iff.mpr fun j => by linarith [hall j])
      rw [hf_supp z hex, abs_zero]; exact le_max_right _ _
  have huc : UniformContinuous f := hcs.uniformContinuous_of_continuous hf_cont
  obtain ⟨r₁, hr₁_pos, huc₁⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  set h : ℝ := min (δ / (2 * Real.sqrt 3)) (r₁ / (2 * Real.sqrt 3))
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have h3h_lt_δ : Real.sqrt 3 * h < δ := by
    have h1 : h ≤ δ / (2 * Real.sqrt 3) := min_le_left _ _
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1 hs3.le
    have hrew : Real.sqrt 3 * (δ / (2 * Real.sqrt 3)) = δ / 2 := by field_simp [hs3.ne']
    linarith
  have h3h_lt_r1 : Real.sqrt 3 * h < r₁ := by
    have h1 : h ≤ r₁ / (2 * Real.sqrt 3) := min_le_right _ _
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1 hs3.le
    have hrew : Real.sqrt 3 * (r₁ / (2 * Real.sqrt 3)) = r₁ / 2 := by field_simp [hs3.ne']
    linarith
  refine ⟨mollify3D h f,
    (RoughCalderonUnrestricted3D.contDiff_mollify3D_two hh_pos (le_max_right Cf 0)
      hf_cont.aestronglyMeasurable hf_bd).1,
    ?_, ?_⟩
  · intro j y _
    have hzero : ∀ s : ℝ, |s| = L / 2 → mollify3D h f (boxPoint e3 j s y) = 0 := fun s hs => by
      unfold mollify3D
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
      change polyMollifier3D h z * f (boxPoint e3 j s y - z) = 0
      by_cases hz : Real.sqrt 3 * h < ‖z‖
      · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul]
      · push Not at hz
        have hzj : |z j| ≤ Real.sqrt 3 * h := (PiLp.norm_apply_le z j).trans hz
        have hbpj : |(boxPoint e3 j s y - z) j| ≥ L / 2 - δ := by
          rw [PiLp.sub_apply, boxPoint_e3_apply_same]
          have htri := abs_sub_abs_le_abs_sub s (z j)
          linarith
        rw [hf_supp _ ⟨j, hbpj⟩, mul_zero]
    exact ⟨hzero (L / 2) (abs_of_pos (half_pos hL)),
      hzero (-L / 2) (by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)])⟩
  · intro x
    have hphi := integrable_polyMollifier3D hh_pos
    have h1 := integral_polyMollifier3D_eq_one hh_pos
    have hsub_eq : mollify3D h f x - f x = ∫ z : R3, polyMollifier3D h z * (f (x - z) - f x) := by
      unfold mollify3D
      have hconst : f x = ∫ z : R3, polyMollifier3D h z * f x := by
        rw [integral_mul_const, h1, one_mul]
      conv_lhs => rhs; rw [hconst]
      have hi1 : Integrable (fun z : R3 => polyMollifier3D h z * f (x - z)) volume := by
        refine (hphi.mul_const (max Cf 0)).mono'
          (hphi.aestronglyMeasurable.mul
            (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
            exact mul_le_mul_of_nonneg_left (hf_bd _) (polyMollifier3D_nonneg hh_pos z))
      rw [← integral_sub hi1 (hphi.mul_const (f x))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    rw [hsub_eq]
    calc |∫ z : R3, polyMollifier3D h z * (f (x - z) - f x)|
        ≤ ∫ z : R3, |polyMollifier3D h z * (f (x - z) - f x)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : R3, polyMollifier3D h z * ε := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hphi.mul_const ε) (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
          by_cases hz : Real.sqrt 3 * h < ‖z‖
          · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul, zero_mul]
          · push Not at hz
            have hdist : dist (x - z) x < r₁ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (huc₁ hdist).le)
              (polyMollifier3D_nonneg hh_pos z)
      _ = ε := by rw [integral_mul_const, h1, one_mul]

private lemma continuous_dirDeriv_C1 (j : Fin 3) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) :
    Continuous (dirDeriv e3 j f) :=
  (ContinuousLinearMap.apply ℝ ℂ (e3 j)).continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- **General 3D Non-Stationary-Phase Cancellation Theorem (`O(1/τ)` after Mollification):**
If `Φ : R3 → ℝ` is `C²` with `0 < ∑ j, (dR3 j Φ x)²` everywhere on `closedBox3 L`, `A : R3 → ℂ`
is `C¹`, and `f : R3 → ℝ` is continuous and vanishes in a `δ`-collar of `∂Q_L`, then
`∫_{Q_L} f(x) A(x) exp(-i τ Φ(x)) dx → 0` as `τ → ∞`! -/
theorem oscillatory_integral_tendsto_zero_of_nonstat_phase {L δ : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hδL : δ < L / 2) {Φ : R3 → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (hgrad_pos : ∀ x ∈ closedBox3 L, 0 < ∑ j : Fin 3, dR3 j Φ x ^ 2)
    {A : R3 → ℂ} (hA : ContDiff ℝ 1 A)
    {f : R3 → ℝ} (hf_cont : Continuous f)
    (hf_supp : ∀ x : R3, (∃ j : Fin 3, L / 2 - δ ≤ |x j|) → f x = 0) :
    Tendsto (fun τ : ℝ => ∫ x in boxSetND e3 L,
      (f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨MA, hMA⟩ :=
    (isCompact_closedBox3 L).exists_bound_of_continuousOn hA.continuous.continuousOn
  set V_L : ℝ := (volume (boxSetND e3 L)).toReal
  have hVL_nn : 0 ≤ V_L := ENNReal.toReal_nonneg
  set M_A : ℝ := max MA 0
  have hMA_nn : 0 ≤ M_A := le_max_right _ _
  set η : ℝ := ε / (2 * (M_A * V_L + 1))
  have hη : 0 < η := by positivity
  obtain ⟨g, hg_cd, hg_bdry, hgf⟩ :=
    exists_smooth_bdry_zero_uniform_approx hL hδ hδL hf_cont hf_supp hη
  -- Build globally C¹ strictly positive denominator G_safe agreeing with G = ∑_k (∂_k Φ)² on Q_L
  let G : R3 → ℝ := fun x => ∑ k : Fin 3, dR3 k Φ x ^ 2
  have hG_cd : ContDiff ℝ 1 G := ContDiff.sum fun k _ => (contDiff_dR3_ksu k hΦ).pow 2
  have hG_open : IsOpen {x : R3 | 0 < G x} := isOpen_lt continuous_const hG_cd.continuous
  obtain ⟨δ_g, hδg_pos, hthick⟩ :=
    (isCompact_closedBox3 L).exists_thickening_subset_open hG_open hgrad_pos
  set L_g : ℝ := L + δ_g / Real.sqrt 3
  have hLLg : L < L_g := by
    have hpos : 0 < δ_g / Real.sqrt 3 := by positivity
    dsimp only [L_g]; linarith
  have hG_pos_Lg : ∀ x ∈ closedBox3 L_g, 0 < G x := fun x hx => by
    apply hthick
    rw [Metric.mem_thickening_iff]
    let y : R3 := WithLp.toLp 2 fun k => max (-L / 2) (min (L / 2) (x k))
    have hy_mem : y ∈ closedBox3 L := mem_closedBox3_iff.mpr fun k => by
      dsimp only [y]
      have h1 : -L / 2 ≤ max (-L / 2) (min (L / 2) (x k)) := le_max_left _ _
      have h2 : max (-L / 2) (min (L / 2) (x k)) ≤ L / 2 := max_le (by linarith) (min_le_left _ _)
      exact abs_le.mpr ⟨by linarith [h1], h2⟩
    refine ⟨y, hy_mem, ?_⟩
    rw [dist_eq_norm]
    have hcoord : ∀ k : Fin 3, |x k - y k| ≤ δ_g / (2 * Real.sqrt 3) := fun k => by
      dsimp only [y]
      have hxk := abs_le.mp (mem_closedBox3_iff.mp hx k)
      have hLg_h : L_g / 2 = L / 2 + δ_g / (2 * Real.sqrt 3) := by dsimp only [L_g]; ring
      rw [hLg_h] at hxk
      rcases le_total (x k) (L / 2) with hle | hge
      · rw [min_eq_right hle]
        rcases le_total (-L / 2) (x k) with hge2 | hle2
        · rw [max_eq_right hge2, sub_self, abs_zero]; positivity
        · rw [max_eq_left hle2, abs_of_nonpos (by linarith)]; linarith
      · rw [min_eq_left hge, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith
    have hsq : ‖x - y‖ ^ 2 ≤ (δ_g / 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hsum : ∑ k : Fin 3, ‖(x - y) k‖ ^ 2 ≤ ∑ _k : Fin 3, (δ_g / (2 * Real.sqrt 3)) ^ 2 :=
        Finset.sum_le_sum fun k _ => by
          rw [PiLp.sub_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
      have hrhs : (∑ _k : Fin 3, (δ_g / (2 * Real.sqrt 3)) ^ 2) = (δ_g / 2) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_ofNat]
        rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
      linarith
    have hlt : ‖x - y‖ ≤ δ_g / 2 := by
      have hrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hrt
    linarith
  let b1 : ContDiffBump (0 : ℝ) := ⟨L / 2, L_g / 2, half_pos hL, by linarith⟩
  let χ_b : R3 → ℝ := fun x => b1 (x 0) * b1 (x 1) * b1 (x 2)
  have hχb_cd : ContDiff ℝ 1 χ_b := by
    have hb1 : ContDiff ℝ 1 b1 := b1.contDiff (n := 1)
    exact ((hb1.comp (EuclideanSpace.proj (𝕜 := ℝ) 0).contDiff).mul
      (hb1.comp (EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff)).mul
      (hb1.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  have hχb_le1 : ∀ x : R3, χ_b x ≤ 1 := fun x => by
    dsimp only [χ_b]
    have h0 := b1.nonneg' (x 0); have h1 := b1.nonneg' (x 1); have h2 := b1.nonneg' (x 2)
    have u0 := b1.le_one (x := x 0); have u1 := b1.le_one (x := x 1)
    have u2 := b1.le_one (x := x 2)
    have h01 : b1 (x 0) * b1 (x 1) ≤ 1 := by nlinarith
    nlinarith
  have hχb_one : ∀ x ∈ closedBox3 L, χ_b x = 1 := fun x hx => by
    have hk : ∀ k : Fin 3, b1 (x k) = 1 := fun k => by
      apply b1.one_of_mem_closedBall
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, b1] using
        mem_closedBox3_iff.mp hx k
    dsimp only [χ_b]; rw [hk 0, hk 1, hk 2]; ring
  have hχb_zero_out : ∀ x : R3, x ∉ closedBox3 L_g → χ_b x = 0 := fun x hx => by
    have hex : ∃ k : Fin 3, L_g / 2 < |x k| := by
      by_contra hall; push Not at hall; exact hx (mem_closedBox3_iff.mpr hall)
    obtain ⟨k, hk⟩ := hex
    have hbk : b1 (x k) = 0 := by
      apply b1.zero_of_le_dist
      simpa [dist_zero_right, Real.norm_eq_abs, b1] using hk.le
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp [χ_b, hbk]
  let G_safe : R3 → ℝ := fun x => G x + (1 - χ_b x)
  have hGs_cd : ContDiff ℝ 1 G_safe := hG_cd.add (contDiff_const.sub hχb_cd)
  have hGs_pos : ∀ x : R3, 0 < G_safe x := fun x => by
    dsimp only [G_safe]
    by_cases hx : x ∈ closedBox3 L_g
    · have hGx := hG_pos_Lg x hx
      have h1 := hχb_le1 x
      linarith
    · rw [hχb_zero_out x hx, sub_zero]
      have hGnn : 0 ≤ G x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
  have hGs_eq : ∀ x ∈ closedBox3 L, G_safe x = G x := fun x hx => by
    dsimp only [G_safe]; rw [hχb_one x hx]; ring
  let B : Fin 3 → R3 → ℂ := fun j x =>
    ((g x : ℂ) * A x * ((dR3 j Φ x : ℝ) : ℂ)) * (((G_safe x)⁻¹ : ℝ) : ℂ)
  have hB_cd : ∀ j : Fin 3, ContDiff ℝ 1 (B j) := fun j =>
    (((Complex.ofRealCLM.contDiff.comp (hg_cd.of_le (by norm_num))).mul hA).mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_dR3_ksu j hΦ))).mul
      (Complex.ofRealCLM.contDiff.comp (hGs_cd.inv fun x => (hGs_pos x).ne'))
  have hdivB_cont : Continuous (fun x => ∑ j : Fin 3, dirDeriv e3 j (B j) x) :=
    continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv_C1 j (hB_cd j)
  obtain ⟨M_div, hMdiv⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    hdivB_cont.continuousOn
  set C_ibp : ℝ := max M_div 0 * V_L
  have hCibp_nn : 0 ≤ C_ibp := by positivity
  refine ⟨max 1 (2 * (C_ibp + 1) / ε), fun τ hτ => ?_⟩
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hτ)
  have hτ_ge : 2 * (C_ibp + 1) / ε ≤ τ := (le_max_right _ _).trans hτ
  have hcont_e : Continuous (fun x : R3 =>
      Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp hΦ.continuous))
  have hcd_e : ContDiff ℝ 1 (fun x : R3 => Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) :=
    Complex.contDiff_exp.comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (hΦ.of_le (by norm_num))))
  have hi_f : IntegrableOn (fun x =>
      (f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)))
      (boxSetND e3 L) volume :=
    (((Complex.continuous_ofReal.comp hf_cont).mul hA.continuous).mul hcont_e).continuousOn
      |>.integrableOn_compact (isCompact_closedBox3 L) |>.mono_set (boxSetND_subset_closedBox3 L)
  have hi_g : IntegrableOn (fun x =>
      (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)))
      (boxSetND e3 L) volume :=
    (((Complex.continuous_ofReal.comp hg_cd.continuous).mul
      hA.continuous).mul hcont_e).continuousOn
      |>.integrableOn_compact (isCompact_closedBox3 L) |>.mono_set (boxSetND_subset_closedBox3 L)
  have hdiff_bd : ‖(∫ x in boxSetND e3 L,
        (f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) -
      (∫ x in boxSetND e3 L,
        (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)))‖ ≤
      η * M_A * V_L := by
    rw [← integral_sub hi_f hi_g]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpt : ∀ x ∈ boxSetND e3 L,
        ‖(f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)) -
          (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))‖ ≤ η * M_A :=
      fun x hx => by
        have hfac : (f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)) -
            (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)) =
            (((f x - g x : ℝ) : ℂ) * A x) *
              Complex.exp (((-(τ * Φ x) : ℝ) : ℂ) * Complex.I) := by
          have heq : -Complex.I * (τ : ℂ) * (Φ x : ℂ) =
              (((-(τ * Φ x) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
          rw [heq]; push_cast; ring
        rw [hfac, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_mul (hgf x) ((hMA x (boxSetND_subset_closedBox3 L hx)).trans (le_max_left _ _))
          (norm_nonneg _) hη.le
    calc ∫ x in boxSetND e3 L, ‖_‖ ≤ ∫ _x in boxSetND e3 L, (η * M_A) :=
          setIntegral_mono_on (hi_f.sub hi_g).norm
            (integrableOn_box3_R_ksu (continuous_const (y := η * M_A)))
            (measurableSet_boxSetND e3 L) hpt
      _ = η * M_A * V_L := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
  have hg_ibp_zero : ∀ j : Fin 3,
      ∫ x in boxSetND e3 L,
        dirDeriv e3 j (fun z => B j z * Complex.exp (-Complex.I * (τ : ℂ) * (Φ z : ℂ))) x = 0 := by
    intro j
    let V : R3 → ℂ := fun z => B j z * Complex.exp (-Complex.I * (τ : ℂ) * (Φ z : ℂ))
    have hV_cd : ContDiff ℝ 1 V := (hB_cd j).mul hcd_e
    have hdV_cont : Continuous (dirDeriv e3 j V) := continuous_dirDeriv_C1 j hV_cd
    rw [integral_boxSetND_eq_iterated e3 hL j hdV_cont]
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
      fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    have hderiv : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
        HasDerivAt (fun s : ℝ => V (boxPoint e3 j s y)) (dirDeriv e3 j V (boxPoint e3 j t y)) t :=
      fun t _ =>
        (hV_cd.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_boxPoint e3 j y t)
    have hcont_line : Continuous (fun s : ℝ => boxPoint e3 j s y) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_boxPoint e3 j y s).continuousAt
    have hint : IntervalIntegrable (fun t => dirDeriv e3 j V (boxPoint e3 j t y))
        volume (-L / 2) (L / 2) :=
      (hdV_cont.comp hcont_line).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hV_pos : V (boxPoint e3 j (L / 2) y) = 0 := by
      dsimp only [V, B]; rw [(hg_bdry j y hy_icc).1]; simp
    have hV_neg : V (boxPoint e3 j (-L / 2) y) = 0 := by
      dsimp only [V, B]; rw [(hg_bdry j y hy_icc).2]; simp
    rw [hV_pos, hV_neg, sub_self]
  have hprod_pt : ∀ (j : Fin 3) (x : R3),
      dirDeriv e3 j (fun z => B j z * Complex.exp (-Complex.I * (τ : ℂ) * (Φ z : ℂ))) x =
        dirDeriv e3 j (B j) x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)) +
        B j x * ((-Complex.I * (τ : ℂ) * ((dR3 j Φ x : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) := fun j x => by
    have hBd : DifferentiableAt ℝ (B j) x := (hB_cd j).differentiable one_ne_zero x
    have hΦd : DifferentiableAt ℝ Φ x := (hΦ.of_le (by norm_num)).differentiable one_ne_zero x
    have hed : DifferentiableAt ℝ (fun z => Complex.exp (-Complex.I * (τ : ℂ) * (Φ z : ℂ))) x :=
      hcd_e.differentiable one_ne_zero x
    rw [dirDeriv_mul_ksu j hBd hed]
    congr 1; congr 1
    unfold dirDeriv dR3
    have h1 := ((Complex.ofRealCLM.hasFDerivAt).comp x hΦd.hasFDerivAt).const_mul
      (-Complex.I * (τ : ℂ))
    have h2 := (Complex.hasDerivAt_exp _).comp_hasFDerivAt x h1
    change fderiv ℝ (Complex.exp ∘ fun z => -Complex.I * (τ : ℂ) * (Complex.ofRealCLM ∘ Φ) z)
      x (e3 j) = _
    rw [h2.fderiv]
    simp [smul_eq_mul]; ring
  have hsum_pt : ∀ x ∈ closedBox3 L,
      ∑ j : Fin 3,
          dirDeriv e3 j (fun z => B j z * Complex.exp (-Complex.I * (τ : ℂ) * (Φ z : ℂ))) x =
        (∑ j : Fin 3, dirDeriv e3 j (B j) x) * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)) -
        Complex.I * (τ : ℂ) *
          ((g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) := fun x hx => by
    have h1 := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hprod_pt j x
    rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul]
    have hGneC : ((G x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hgrad_pos x hx).ne'
    have hsum_B : ∑ j : Fin 3, B j x * ((-Complex.I * (τ : ℂ) * ((dR3 j Φ x : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) =
        (-Complex.I * (τ : ℂ)) * ((g x : ℂ) * A x *
          Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) *
          (((∑ j : Fin 3, (dR3 j Φ x : ℂ) ^ 2) / ((G x : ℝ) : ℂ))) := by
      rw [mul_div_assoc', Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [B]; rw [hGs_eq x hx, Complex.ofReal_inv, div_eq_mul_inv]; ring
    have hGeq : (∑ j : Fin 3, ((dR3 j Φ x : ℝ) : ℂ) ^ 2) = ((G x : ℝ) : ℂ) := by
      dsimp only [G]; push_cast; rfl
    rw [hsum_B, hGeq, div_self hGneC, mul_one]; ring
  have hi_divB : IntegrableOn (fun x =>
      (∑ j : Fin 3, dirDeriv e3 j (B j) x) * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)))
      (boxSetND e3 L) volume :=
    ((hdivB_cont.mul hcont_e).continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
      (boxSetND_subset_closedBox3 L)
  have hi_tot : ∀ j : Fin 3, IntegrableOn (fun x =>
      dirDeriv e3 j (fun z => B j z * Complex.exp (-Complex.I * (τ : ℂ) * (Φ z : ℂ))) x)
      (boxSetND e3 L) volume := fun j =>
    ((continuous_dirDeriv_C1 j ((hB_cd j).mul hcd_e)).continuousOn.integrableOn_compact
      (isCompact_closedBox3 L)).mono_set (boxSetND_subset_closedBox3 L)
  have hibp_eq :
      Complex.I * (τ : ℂ) * (∫ x in boxSetND e3 L,
          (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) =
        ∫ x in boxSetND e3 L,
          (∑ j : Fin 3, dirDeriv e3 j (B j) x) *
            Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)) := by
    have h0 : ∫ x in boxSetND e3 L, ∑ j : Fin 3,
        dirDeriv e3 j (fun z => B j z * Complex.exp (-Complex.I * (τ : ℂ) * (Φ z : ℂ))) x = 0 := by
      rw [integral_finsetSum _ fun j _ => hi_tot j]
      exact Finset.sum_eq_zero fun j _ => hg_ibp_zero j
    rw [setIntegral_congr_fun (measurableSet_boxSetND e3 L)
      fun x hx => hsum_pt x (boxSetND_subset_closedBox3 L hx),
      integral_sub hi_divB (hi_g.const_mul (Complex.I * (τ : ℂ))),
      integral_const_mul] at h0
    exact (sub_eq_zero.mp h0).symm
  have hg_bd : ‖∫ x in boxSetND e3 L,
      (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))‖ ≤ C_ibp / τ := by
    have hmul : τ * ‖∫ x in boxSetND e3 L,
        (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))‖ ≤ C_ibp := by
      have hnorm_eq : τ * ‖∫ x in boxSetND e3 L,
            (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))‖ =
          ‖Complex.I * (τ : ℂ) * (∫ x in boxSetND e3 L,
            (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)))‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hτ_pos.le]
      rw [hnorm_eq, hibp_eq]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ x ∈ boxSetND e3 L,
          ‖(∑ j : Fin 3, dirDeriv e3 j (B j) x) *
            Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))‖ ≤ max M_div 0 := fun x hx => by
        have he : Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)) =
            Complex.exp (((-(τ * Φ x) : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
        rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hMdiv x (boxSetND_subset_closedBox3 L hx)).trans (le_max_left _ _)
      calc ∫ x in boxSetND e3 L, ‖_‖ ≤ ∫ _x in boxSetND e3 L, max M_div 0 :=
            setIntegral_mono_on hi_divB.norm
              (integrableOn_box3_R_ksu (continuous_const (y := max M_div 0)))
              (measurableSet_boxSetND e3 L) hpt
        _ = C_ibp := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def]; dsimp only [C_ibp, V_L]; ring
    rw [le_div_iff₀ hτ_pos]; linarith
  have h1_lt : η * M_A * V_L < ε / 2 := by
    dsimp only [η]
    have hden : 0 < M_A * V_L + 1 := by positivity
    calc ε / (2 * (M_A * V_L + 1)) * M_A * V_L
        = (ε / 2) * (M_A * V_L / (M_A * V_L + 1)) := by field_simp [hden.ne']
      _ < (ε / 2) * 1 := by
          gcongr
          rw [div_lt_one hden]; linarith
      _ = ε / 2 := mul_one _
  have h2_lt : C_ibp / τ < ε / 2 := by
    have hstep : (C_ibp + 1) / τ ≤ ε / 2 := by
      rw [div_le_iff₀ hτ_pos]
      have h := (div_le_iff₀ hε).mp hτ_ge
      linarith
    have hlt : C_ibp / τ < (C_ibp + 1) / τ := by
      exact div_lt_div_of_pos_right (by linarith) hτ_pos
    linarith
  rw [dist_zero_right]
  have htri : ‖∫ x in boxSetND e3 L,
        (f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))‖ ≤
      ‖(∫ x in boxSetND e3 L,
          (f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) -
        (∫ x in boxSetND e3 L,
          (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)))‖ +
      ‖∫ x in boxSetND e3 L,
          (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))‖ := by
    have h := norm_add_le
      ((∫ x in boxSetND e3 L, (f x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))) -
        (∫ x in boxSetND e3 L, (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ))))
      (∫ x in boxSetND e3 L, (g x : ℂ) * A x * Complex.exp (-Complex.I * (τ : ℂ) * (Φ x : ℂ)))
    simpa only [sub_add_cancel] using h
  linarith

end WedgeNonStationaryPhase

/-! ## Section 3: Slice Trace, Antisymmetrized CGOs, Dual 3-Face Bound & Wedge-Collar Weak Lift -/

section WedgeDualCGOAndAntisym

private lemma mem_boxSetND_e3_iff {L : ℝ} {x : R3} :
    x ∈ boxSetND e3 L ↔ ∀ j : Fin 3, -L / 2 < x j ∧ x j ≤ L / 2 := by
  constructor
  · intro hx j; have hj := hx j; rwa [inner_e3_apply] at hj
  · intro hx j; rw [inner_e3_apply]; exact hx j

private lemma boxSetND_e3_mono {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    boxSetND e3 L₁ ⊆ boxSetND e3 L₂ := fun x hx =>
  mem_boxSetND_e3_iff.mpr fun j =>
    have hj := mem_boxSetND_e3_iff.mp hx j
    ⟨by linarith [hj.1], by linarith [hj.2]⟩

private lemma closedBox3_mono {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    closedBox3 L₁ ⊆ closedBox3 L₂ := fun x hx =>
  mem_closedBox3_iff.mpr fun j => (mem_closedBox3_iff.mp hx j).trans (by linarith)

private lemma intervalIntegral_sq_le_mul {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh : Continuous h) :
    (∫ u in a..b, h u) ^ 2 ≤ (b - a) * ∫ u in a..b, h u ^ 2 := by
  set A : ℝ := ∫ u in a..b, h u
  set c : ℝ := A / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hnn : 0 ≤ ∫ u in a..b, (h u - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun u _ => sq_nonneg _
  have hi2 : IntervalIntegrable (fun u => h u ^ 2) volume a b := (hh.pow 2).intervalIntegrable a b
  have hi1 : IntervalIntegrable (fun u => 2 * c * h u) volume a b :=
    (continuous_const.mul hh).intervalIntegrable a b
  have hic : IntervalIntegrable (fun _ => c ^ 2) volume a b :=
    continuous_const.intervalIntegrable a b
  have hexp : ∫ u in a..b, (h u - c) ^ 2 =
      (∫ u in a..b, h u ^ 2) - 2 * c * A + c ^ 2 * (b - a) := by
    have hcongr : (fun u => (h u - c) ^ 2) = fun u => h u ^ 2 - 2 * c * h u + c ^ 2 :=
      funext fun u => by ring
    rw [hcongr, intervalIntegral.integral_add (hi2.sub hi1) hic,
      intervalIntegral.integral_sub hi2 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hexp] at hnn
  have hmul := mul_nonneg hba.le hnn
  have hsimp : (b - a) * ((∫ u in a..b, h u ^ 2) - 2 * c * A + c ^ 2 * (b - a)) =
      (b - a) * (∫ u in a..b, h u ^ 2) - A ^ 2 := by
    dsimp only [c]; field_simp [hba.ne']; ring
  linarith

/-- **General 3D Interior/Boundary Slice Trace Inequality:**
For ANY `L > 0`, ANY axis `j : Fin 3`, ANY slice coordinate `s₀` with `|s₀| ≤ L / 2`, and ANY
`C¹` function `f : R3 → ℂ`,
`∫_{y ∈ boxCube 2 L} ‖f(boxPoint e3 j s₀ y)‖² ≤ (2/L) ∫_{Q_L} ‖f‖² + 2 L ∫_{Q_L} ‖∂_j f‖²`. -/
theorem slice_trace_L2_le_3D {L : ℝ} (hL : 0 < L) (j : Fin 3) {s₀ : ℝ}
    (hs₀ : |s₀| ≤ L / 2) {f : R3 → ℂ} (hf : ContDiff ℝ 1 f) :
    ∫ y in boxCube 2 L, ‖f (boxPoint e3 j s₀ y)‖ ^ 2 ≤
      (2 / L) * (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) +
      2 * L * (∫ x in boxSetND e3 L, ‖dirDeriv e3 j f x‖ ^ 2) := by
  have hs₀_icc : s₀ ∈ Set.Icc (-L / 2) (L / 2) := by
    have h := abs_le.mp hs₀; exact ⟨by linarith [h.1], h.2⟩
  have h1d : ∀ y : Fin 2 → ℝ,
      ‖f (boxPoint e3 j s₀ y)‖ ^ 2 ≤
        (2 / L) * (∫ t in (-L / 2)..(L / 2), ‖f (boxPoint e3 j t y)‖ ^ 2) +
        2 * L * (∫ t in (-L / 2)..(L / 2), ‖dirDeriv e3 j f (boxPoint e3 j t y)‖ ^ 2) := by
    intro y
    let g : ℝ → ℂ := fun t => f (boxPoint e3 j t y)
    let dg : ℝ → ℂ := fun t => dirDeriv e3 j f (boxPoint e3 j t y)
    have hderiv : ∀ t : ℝ, HasDerivAt g (dg t) t := fun t => by
      have hfd := (hf.differentiable one_ne_zero (boxPoint e3 j t y)).hasFDerivAt
      exact hfd.comp_hasDerivAt t (hasDerivAt_boxPoint e3 j y t)
    have hcont_line : Continuous (fun s : ℝ => boxPoint e3 j s y) :=
      continuous_iff_continuousAt.mpr fun s => (hasDerivAt_boxPoint e3 j y s).continuousAt
    have hgc : Continuous g := hf.continuous.comp hcont_line
    have hdgc : Continuous dg := (continuous_dirDeriv_C1 j hf).comp hcont_line
    have hcs : (∫ u in (-L / 2)..(L / 2), ‖dg u‖) ^ 2 ≤
        L * (∫ u in (-L / 2)..(L / 2), ‖dg u‖ ^ 2) := by
      have h := intervalIntegral_sq_le_mul (by linarith : -L / 2 < L / 2) hdgc.norm
      have hsub : L / 2 - (-L / 2) = L := by ring
      rwa [hsub] at h
    have hpt : ∀ t ∈ Set.Icc (-L / 2) (L / 2),
        ‖g s₀‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + 2 * L * (∫ u in (-L / 2)..(L / 2), ‖dg u‖ ^ 2) := by
      intro t ht
      have hftc : ∫ u in s₀..t, dg u = g t - g s₀ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
          (hdgc.intervalIntegrable s₀ t)
      have hdiff_eq : g s₀ = g t - ∫ u in s₀..t, dg u := by
        rw [hftc]; abel
      have htri : ‖g s₀‖ ≤ ‖g t‖ + ‖∫ u in s₀..t, dg u‖ := by
        rw [hdiff_eq]; exact norm_sub_le _ _
      have hint_le : ‖∫ u in s₀..t, dg u‖ ≤ ∫ u in (-L / 2)..(L / 2), ‖dg u‖ := by
        rcases le_total s₀ t with hst | hts
        · calc ‖∫ u in s₀..t, dg u‖
              ≤ ∫ u in s₀..t, ‖dg u‖ :=
                intervalIntegral.norm_integral_le_integral_norm hst
            _ = ∫ u in Set.Ioc s₀ t, ‖dg u‖ := intervalIntegral.integral_of_le hst
            _ ≤ ∫ u in Set.Ioc (-L / 2) (L / 2), ‖dg u‖ :=
                setIntegral_mono_set
                  ((hdgc.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                    Set.Ioc_subset_Icc_self)
                  (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                  (Filter.Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt hs₀_icc.1 hu.1,
                    hu.2.trans ht.2⟩)
            _ = ∫ u in (-L / 2)..(L / 2), ‖dg u‖ :=
                (intervalIntegral.integral_of_le (by linarith)).symm
        · rw [intervalIntegral.integral_symm, norm_neg]
          calc ‖∫ u in t..s₀, dg u‖
              ≤ ∫ u in t..s₀, ‖dg u‖ :=
                intervalIntegral.norm_integral_le_integral_norm hts
            _ = ∫ u in Set.Ioc t s₀, ‖dg u‖ := intervalIntegral.integral_of_le hts
            _ ≤ ∫ u in Set.Ioc (-L / 2) (L / 2), ‖dg u‖ :=
                setIntegral_mono_set
                  ((hdgc.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
                    Set.Ioc_subset_Icc_self)
                  (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                  (Filter.Eventually.of_forall fun u hu => ⟨lt_of_le_of_lt ht.1 hu.1,
                    hu.2.trans hs₀_icc.2⟩)
            _ = ∫ u in (-L / 2)..(L / 2), ‖dg u‖ :=
                (intervalIntegral.integral_of_le (by linarith)).symm
      have hsq : ‖g s₀‖ ^ 2 ≤ 2 * ‖g t‖ ^ 2 + 2 * (∫ u in (-L / 2)..(L / 2), ‖dg u‖) ^ 2 := by
        have h1 : ‖g s₀‖ ≤ ‖g t‖ + ∫ u in (-L / 2)..(L / 2), ‖dg u‖ := htri.trans (by linarith)
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖g t‖ - ∫ u in (-L / 2)..(L / 2), ‖dg u‖)]
      linarith
    have hint_t : L * ‖g s₀‖ ^ 2 ≤
        2 * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) +
        2 * L ^ 2 * (∫ u in (-L / 2)..(L / 2), ‖dg u‖ ^ 2) := by
      have hi_l : IntervalIntegrable (fun _ => ‖g s₀‖ ^ 2) volume (-L / 2) (L / 2) :=
        continuous_const.intervalIntegrable _ _
      have hi_r1 : IntervalIntegrable (fun t => 2 * ‖g t‖ ^ 2) volume (-L / 2) (L / 2) :=
        (continuous_const.mul (hgc.norm.pow 2)).intervalIntegrable _ _
      have hi_r2 : IntervalIntegrable
          (fun _ => 2 * L * ∫ u in (-L / 2)..(L / 2), ‖dg u‖ ^ 2) volume (-L / 2) (L / 2) :=
        continuous_const.intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by linarith) hi_l (hi_r1.add hi_r2) hpt
      rw [intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_add hi_r1 hi_r2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hsub : L / 2 - -L / 2 = L := by ring
      rw [hsub] at hmono; linarith
    have hdiv : (L * ‖g s₀‖ ^ 2) / L ≤
        (2 * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) +
          2 * L ^ 2 * (∫ u in (-L / 2)..(L / 2), ‖dg u‖ ^ 2)) / L :=
      div_le_div_of_nonneg_right hint_t hL.le
    have hlhs : (L * ‖g s₀‖ ^ 2) / L = ‖g s₀‖ ^ 2 := by field_simp [hL.ne']
    have hrhs : (2 * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) +
        2 * L ^ 2 * (∫ u in (-L / 2)..(L / 2), ‖dg u‖ ^ 2)) / L =
        (2 / L) * (∫ t in (-L / 2)..(L / 2), ‖g t‖ ^ 2) +
        2 * L * (∫ u in (-L / 2)..(L / 2), ‖dg u‖ ^ 2) := by field_simp [hL.ne']
    rw [hlhs, hrhs] at hdiv; exact hdiv
  have hcf2 : Continuous (fun x => ‖f x‖ ^ 2) := hf.continuous.norm.pow 2
  have hcdf2 : Continuous (fun x => ‖dirDeriv e3 j f x‖ ^ 2) :=
    (continuous_dirDeriv_C1 j hf).norm.pow 2
  have hbp_c := continuous_boxPoint e3 j s₀
  have hi_slice : IntegrableOn (fun y => ‖f (boxPoint e3 j s₀ y)‖ ^ 2) (boxCube 2 L) volume :=
    integrableOn_boxCubeR_ksu L (hcf2.comp hbp_c)
  have h_it_real : ∀ {F : R3 → ℝ}, Continuous F →
      ∫ x in boxSetND e3 L, F x =
        ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), F (boxPoint e3 j t y) := fun {F} hF => by
    have hC := integral_boxSetND_eq_iterated e3 hL j (Complex.continuous_ofReal.comp hF)
    have hre := congrArg Complex.re hC
    have h1 : (∫ x in boxSetND e3 L, (F x : ℂ)).re = ∫ x in boxSetND e3 L, F x := by
      rw [integral_complex_ofReal, Complex.ofReal_re]
    have h2 : (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), (F (boxPoint e3 j t y) : ℂ)).re =
        ∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), F (boxPoint e3 j t y) := by
      have heq : (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), (F (boxPoint e3 j t y) : ℂ)) =
          fun y => ((∫ t in (-L / 2)..(L / 2), F (boxPoint e3 j t y) : ℝ) : ℂ) :=
        funext fun y => intervalIntegral.integral_ofReal
      rw [heq, integral_complex_ofReal, Complex.ofReal_re]
    dsimp only [Function.comp_apply] at hre; rwa [h1, h2] at hre
  have h_it1 := h_it_real hcf2
  have h_it2 := h_it_real hcdf2
  have hint_iter : ∀ {F : R3 → ℝ}, Continuous F →
      IntegrableOn (fun y : Fin 2 → ℝ => ∫ t in (-L / 2)..(L / 2), F (boxPoint e3 j t y))
        (boxCube 2 L) volume := fun {F} hF => by
    have hcont_it : Continuous (fun y : Fin 2 → ℝ =>
        ∫ t in (-L / 2)..(L / 2), F (boxPoint e3 j t y)) := by
      have hjoint : Continuous (fun p : (Fin 2 → ℝ) × ℝ => F (boxPoint e3 j p.2 p.1)) := by
        refine hF.comp ?_
        have heq : (fun p : (Fin 2 → ℝ) × ℝ => boxPoint e3 j p.2 p.1) =
            fun p => boxPoint e3 j 0 p.1 + p.2 • e3 j :=
          funext fun p => boxPoint_eq_add_smul e3 j p.2 p.1
        rw [heq]
        exact ((continuous_boxPoint e3 j 0).comp continuous_fst).add
          (continuous_snd.smul continuous_const)
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hjoint _ _
    exact integrableOn_boxCubeR_ksu L hcont_it
  have hi_r1 := (hint_iter hcf2).const_mul (2 / L)
  have hi_r2 := (hint_iter hcdf2).const_mul (2 * L)
  calc ∫ y in boxCube 2 L, ‖f (boxPoint e3 j s₀ y)‖ ^ 2
      ≤ ∫ y in boxCube 2 L,
          ((2 / L) * (∫ t in (-L / 2)..(L / 2), ‖f (boxPoint e3 j t y)‖ ^ 2) +
           2 * L * (∫ t in (-L / 2)..(L / 2), ‖dirDeriv e3 j f (boxPoint e3 j t y)‖ ^ 2)) :=
        setIntegral_mono_on hi_slice (hi_r1.add hi_r2) (measurableSet_boxCube 2 L)
          fun y _ => h1d y
    _ = (2 / L) * (∫ y in boxCube 2 L, ∫ t in (-L / 2)..(L / 2), ‖f (boxPoint e3 j t y)‖ ^ 2) +
        2 * L * (∫ y in boxCube 2 L,
          ∫ t in (-L / 2)..(L / 2), ‖dirDeriv e3 j f (boxPoint e3 j t y)‖ ^ 2) := by
        rw [integral_add hi_r1 hi_r2, integral_const_mul, integral_const_mul]
    _ = _ := by rw [← h_it1, ← h_it2]

/-- `reflSign1` as a linear isometry equivalence `R3 ≃ₗᵢ[ℝ] R3`. -/
def reflSign1LIE : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearEquiv :=
    { toFun := reflSign1
      invFun := reflSign1
      left_inv := reflSign1_involutive
      right_inv := reflSign1_involutive
      map_add' := fun x y => by ext k; fin_cases k <;> simp [reflSign1]; ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp [reflSign1] }
  norm_map' := fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflSign1]

/-- `reflSign2` as a linear isometry equivalence `R3 ≃ₗᵢ[ℝ] R3`. -/
def reflSign2LIE : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearEquiv :=
    { toFun := reflSign2
      invFun := reflSign2
      left_inv := reflSign2_involutive
      right_inv := reflSign2_involutive
      map_add' := fun x y => by ext k; fin_cases k <;> simp [reflSign2]; ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp [reflSign2] }
  norm_map' := fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflSign2]

/-- `reflSign12` as a linear isometry equivalence `R3 ≃ₗᵢ[ℝ] R3`. -/
def reflSign12LIE : R3 ≃ₗᵢ[ℝ] R3 where
  toLinearEquiv :=
    { toFun := reflSign12
      invFun := reflSign12
      left_inv := reflSign12_involutive
      right_inv := reflSign12_involutive
      map_add' := fun x y => by ext k; fin_cases k <;> simp [reflSign12] <;> ring
      map_smul' := fun r x => by ext k; fin_cases k <;> simp [reflSign12] }
  norm_map' := fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; rw [Fin.sum_univ_three, Fin.sum_univ_three]
    simp [reflSign12]

private lemma boxCube2_ae_eq_Icc (L : ℝ) :
    (boxCube 2 L : Set (Fin 2 → ℝ)) =ᵐ[volume]
      Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) := by
  have hpi : ∀ k : Fin 2, (Set.Ioc (-L / 2) (L / 2) : Set ℝ) =ᵐ[volume] Set.Icc (-L / 2) (L / 2) :=
    fun _ => MeasureTheory.Ioc_ae_eq_Icc
  unfold boxCube
  exact MeasureTheory.Measure.ae_eq_set_pi fun i _ => hpi i

private lemma setIntegral_boxCube2_signedShift_le {L : ℝ} (_hL : 0 < L)
    (σ : Fin 2 → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (c : Fin 2 → ℝ) (hc : ∀ i, |c i| ≤ L / 2)
    {g : (Fin 2 → ℝ) → ℝ} (hg : Continuous g) (hgnn : ∀ z, 0 ≤ g z) :
    ∫ y in boxCube 2 L, g (fun i => σ i * (y i + c i)) ≤
      ∫ z in boxCube 2 (2 * L), g z := by
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun y i => σ i * (y i + c i)
  have hmp_1d : ∀ i : Fin 2, MeasurePreserving (fun t : ℝ => σ i * (t + c i)) volume volume := by
    intro i
    rcases hσ i with h | h
    · have heq : (fun t : ℝ => σ i * (t + c i)) = fun t => t + c i :=
        funext fun t => by rw [h]; ring
      rw [heq]; exact measurePreserving_add_right volume (c i)
    · have heq : (fun t : ℝ => σ i * (t + c i)) = (fun t => -t) ∘ (fun t => t + c i) :=
        funext fun t => by rw [h]; change (-1 : ℝ) * (t + c i) = -(t + c i); ring
      rw [heq]
      exact (Measure.measurePreserving_neg volume).comp
        (measurePreserving_add_right volume (c i))
  have hmp : MeasurePreserving T volume volume := measurePreserving_pi _ _ hmp_1d
  have hT_inj : Function.Injective T := fun y₁ y₂ h => by
    ext i
    have hi := congrFun h i
    dsimp only [T] at hi
    rcases hσ i with hs | hs <;> (rw [hs] at hi; linarith)
  have hT_me : MeasurableEmbedding T := by
    refine ⟨hT_inj, hmp.measurable, fun s hs => ?_⟩
    let Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z i => σ i * z i - c i
    have hinv_m : Measurable Tinv := (continuous_pi fun i =>
      (continuous_const.mul (continuous_apply i)).sub continuous_const).measurable
    have himg : T '' s = Tinv ⁻¹' s := by
      ext z; constructor
      · rintro ⟨y, hy, rfl⟩
        have hyeq : Tinv (T y) = y := by
          ext i; dsimp only [T, Tinv]; rcases hσ i with hs' | hs' <;> (rw [hs']; ring)
        simpa [hyeq] using hy
      · intro hz
        refine ⟨Tinv z, hz, ?_⟩
        ext i; dsimp only [T, Tinv]; rcases hσ i with hs' | hs' <;> (rw [hs']; ring)
    rw [himg]; exact hinv_m hs
  have hsub : T '' boxCube 2 L ⊆
      Set.univ.pi fun _ : Fin 2 => Set.Icc (-(2 * L) / 2) (2 * L / 2) := by
    rintro z ⟨y, hy, rfl⟩ i _
    have hyi := hy i (Set.mem_univ i)
    have hci := abs_le.mp (hc i)
    dsimp only [T]
    rcases hσ i with hs | hs <;> (rw [hs]; constructor <;> linarith [hyi.1, hyi.2, hci.1, hci.2])
  have hch : ∫ y in boxCube 2 L, g (T y) = ∫ z in T '' boxCube 2 L, g z :=
    (hmp.setIntegral_image_emb hT_me g (boxCube 2 L)).symm
  have hi_icc : IntegrableOn g (Set.univ.pi fun _ : Fin 2 => Set.Icc (-(2 * L) / 2) (2 * L / 2))
      volume := hg.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ => isCompact_Icc)
  rw [hch]
  calc ∫ z in T '' boxCube 2 L, g z
      ≤ ∫ z in Set.univ.pi fun _ : Fin 2 => Set.Icc (-(2 * L) / 2) (2 * L / 2), g z :=
        setIntegral_mono_set hi_icc (Filter.Eventually.of_forall hgnn)
          (Filter.Eventually.of_forall hsub)
    _ = ∫ z in boxCube 2 (2 * L), g z :=
        setIntegral_congr_set (boxCube2_ae_eq_Icc (2 * L)).symm

private lemma setIntegral_boxSetND_reflShift_le {L : ℝ} (hL : 0 < L)
    (S : R3 ≃ₗᵢ[ℝ] R3) (_hS0 : ∀ z : R3, S z 0 = z 0)
    (hS12 : ∀ (z : R3) (k : Fin 3), |S z k| = |z k|)
    {g : R3 → ℝ} (hg : Continuous g) (hgnn : ∀ z, 0 ≤ g z) :
    ∫ x in boxSetND e3 L, g (S (x + wedgeShift L)) ≤
      ∫ z in boxSetND e3 (4 * L), g z := by
  let T : R3 → R3 := fun x => S (x + wedgeShift L)
  have hmp : MeasurePreserving T volume volume :=
    S.measurePreserving.comp (measurePreserving_add_right volume (wedgeShift L))
  have hT_me : MeasurableEmbedding T :=
    S.toHomeomorph.measurableEmbedding.comp (Homeomorph.addRight (wedgeShift L)).measurableEmbedding
  have hsub : T '' boxSetND e3 L ⊆ boxSetND e3 (4 * L) := by
    rintro z ⟨x, hx, rfl⟩
    rw [mem_boxSetND_e3_iff]; intro k
    have hx_b := mem_boxSetND_e3_iff.mp hx
    have hzk : |S (x + wedgeShift L) k| = |(x + wedgeShift L) k| := hS12 _ k
    have hbd : |(x + wedgeShift L) k| ≤ L := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have h0 := hx_b 0
        have heq : (x + wedgeShift L) 0 = x 0 := by rw [PiLp.add_apply]; simp [wedgeShift]
        rw [heq, abs_le]; constructor <;> linarith [h0.1, h0.2]
      · have h1 := hx_b 1
        have heq : (x + wedgeShift L) 1 = x 1 + L / 2 := by rw [PiLp.add_apply]; simp [wedgeShift]
        rw [heq, abs_le]; constructor <;> linarith [h1.1, h1.2]
      · have h2 := hx_b 2
        have heq : (x + wedgeShift L) 2 = x 2 + L / 2 := by rw [PiLp.add_apply]; simp [wedgeShift]
        rw [heq, abs_le]; constructor <;> linarith [h2.1, h2.2]
    have hab := abs_le.mp (hzk.le.trans hbd)
    constructor <;> linarith [hab.1, hab.2]
  have hch : ∫ x in boxSetND e3 L, g (T x) = ∫ z in T '' boxSetND e3 L, g z :=
    (hmp.setIntegral_image_emb hT_me g (boxSetND e3 L)).symm
  rw [hch]
  exact setIntegral_mono_set (integrableOn_box3_R_ksu hg)
    (Filter.Eventually.of_forall hgnn) (Filter.Eventually.of_forall hsub)

/-- **Antisymmetrized `ℤ/2 × ℤ/2` Wedge CGO on `Q_L`:**
Given a function `u : R3 → ℂ` on the reflected cube `Q_{4L}`, `wedgeAntisym L u` evaluates the
alternating 4-term sum over `{id, S₁, S₂, S₁₂}` at `y = x + wedgeShift L`. It vanishes
IDENTICALLY on BOTH unmeasured no-collar faces `{x 1 = -L/2}` and `{x 2 = -L/2}`! -/
def wedgeAntisym (L : ℝ) (u : R3 → ℂ) (x : R3) : ℂ :=
  let y := x + wedgeShift L
  u y - u (reflSign1 y) - u (reflSign2 y) + u (reflSign12 y)

lemma contDiff_wedgeAntisym {L : ℝ} {n : WithTop ℕ∞} {u : R3 → ℂ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (wedgeAntisym L u) := by
  have hs : ContDiff ℝ n (fun x : R3 => x + wedgeShift L) := contDiff_id.add contDiff_const
  unfold wedgeAntisym
  exact (((hu.comp hs).sub (hu.comp (contDiff_reflSign1.comp hs))).sub
    (hu.comp (contDiff_reflSign2.comp hs))).add (hu.comp (contDiff_reflSign12.comp hs))

theorem wedgeAntisym_eq_zero_face1 {L : ℝ} (u : R3 → ℂ) {x : R3} (hx : x 1 = -L / 2) :
    wedgeAntisym L u x = 0 := by
  unfold wedgeAntisym; dsimp only
  have hy1 : (x + wedgeShift L) 1 = 0 := by rw [PiLp.add_apply, hx]; simp [wedgeShift]; ring
  have h1 : reflSign1 (x + wedgeShift L) = x + wedgeShift L := by
    ext k; fin_cases k <;> simp [reflSign1, hy1]
  have h12 : reflSign12 (x + wedgeShift L) = reflSign2 (x + wedgeShift L) := by
    ext k; fin_cases k <;> simp [reflSign12, reflSign2, hy1]
  rw [h1, h12]; ring

theorem wedgeAntisym_eq_zero_face2 {L : ℝ} (u : R3 → ℂ) {x : R3} (hx : x 2 = -L / 2) :
    wedgeAntisym L u x = 0 := by
  unfold wedgeAntisym; dsimp only
  have hy2 : (x + wedgeShift L) 2 = 0 := by rw [PiLp.add_apply, hx]; simp [wedgeShift]; ring
  have h2 : reflSign2 (x + wedgeShift L) = x + wedgeShift L := by
    ext k; fin_cases k <;> simp [reflSign2, hy2]
  have h12 : reflSign12 (x + wedgeShift L) = reflSign1 (x + wedgeShift L) := by
    ext k; fin_cases k <;> simp [reflSign12, reflSign1, hy2]
  rw [h2, h12]; ring

private lemma laplacian_comp_add_const_C (s₀ : R3) {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    laplacian (fun z => u (z + s₀)) x = laplacian u (x + s₀) := by
  rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hu_sh : ContDiff ℝ 2 (fun z => u (z + s₀)) := hu.comp (contDiff_id.add contDiff_const)
  rw [← dirDeriv_dirDeriv e3 j hu_sh, ← dirDeriv_dirDeriv e3 j hu]
  have hd1 : dirDeriv e3 j (fun z => u (z + s₀)) = fun z => dirDeriv e3 j u (z + s₀) := by
    ext z; unfold dirDeriv
    have htr : HasFDerivAt (fun w : R3 => w + s₀) (ContinuousLinearMap.id ℝ R3) z :=
      (hasFDerivAt_id z).add_const s₀
    have hc := ((hu.of_le (by norm_num)).differentiable one_ne_zero (z + s₀)).hasFDerivAt.comp
      z htr
    change fderiv ℝ (u ∘ fun w => w + s₀) z (e3 j) = _
    rw [hc.fderiv]; simp
  rw [hd1]
  have hdd : ContDiff ℝ 1 (dirDeriv e3 j u) :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hu).2.2
  have htr : HasFDerivAt (fun w : R3 => w + s₀) (ContinuousLinearMap.id ℝ R3) x :=
    (hasFDerivAt_id x).add_const s₀
  have hc := (hdd.differentiable one_ne_zero (x + s₀)).hasFDerivAt.comp x htr
  change fderiv ℝ (dirDeriv e3 j u ∘ fun w => w + s₀) x (e3 j) =
    fderiv ℝ (dirDeriv e3 j u) (x + s₀) (e3 j)
  rw [hc.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]

private lemma laplacian_comp_sign_CLM (S : R3 →L[ℝ] R3) (σ : Fin 3 → ℝ)
    (hσ : ∀ j, σ j = 1 ∨ σ j = -1) (hSe : ∀ j, S (e3 j) = σ j • e3 j)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    laplacian (fun z => u (S z)) x = laplacian u (S x) := by
  rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3]
  refine Finset.sum_congr rfl fun j _ => ?_
  have huS : ContDiff ℝ 2 (fun z => u (S z)) := hu.comp S.contDiff
  rw [← dirDeriv_dirDeriv e3 j huS, ← dirDeriv_dirDeriv e3 j hu]
  have hd1 : dirDeriv e3 j (fun z => u (S z)) = fun z => (σ j : ℂ) * dirDeriv e3 j u (S z) := by
    ext z; unfold dirDeriv
    have hc := ((hu.of_le (by norm_num)).differentiable one_ne_zero (S z)).hasFDerivAt.comp
      z (S.hasFDerivAt (x := z))
    change fderiv ℝ (u ∘ S) z (e3 j) = _
    rw [hc.fderiv, ContinuousLinearMap.comp_apply, hSe j, map_smul, Complex.real_smul]
  rw [hd1]
  have hdd : ContDiff ℝ 1 (dirDeriv e3 j u) :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hu).2.2
  have hc := (hdd.differentiable one_ne_zero (S x)).hasFDerivAt.comp x (S.hasFDerivAt (x := x))
  have hc2 := hc.const_mul (σ j : ℂ)
  change fderiv ℝ (fun z => (σ j : ℂ) * (dirDeriv e3 j u ∘ S) z) x (e3 j) =
    fderiv ℝ (dirDeriv e3 j u) (S x) (e3 j)
  rw [hc2.fderiv, smul_apply, ContinuousLinearMap.comp_apply,
    hSe j, map_smul, Complex.real_smul, smul_eq_mul]
  have hsq : ((σ j : ℂ)) * ((σ j : ℂ)) = 1 := by
    rcases hσ j with h | h <;> (rw [h]; norm_num)
  calc (σ j : ℂ) * ((σ j : ℂ) * (fderiv ℝ (dirDeriv e3 j u) (S x)) (e3 j))
      = ((σ j : ℂ) * (σ j : ℂ)) * (fderiv ℝ (dirDeriv e3 j u) (S x)) (e3 j) := by ring
    _ = (fderiv ℝ (dirDeriv e3 j u) (S x)) (e3 j) := by rw [hsq, one_mul]

private lemma laplacian_add_C {u v : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : R3) :
    laplacian (fun z => u z + v z) x = laplacian u x + laplacian v x := by
  rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3,
    laplacian_eq_sum_dirDeriv2 e3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dirDeriv_dirDeriv e3 j (hu.add hv), ← dirDeriv_dirDeriv e3 j hu,
    ← dirDeriv_dirDeriv e3 j hv]
  have hd1 : dirDeriv e3 j (fun z => u z + v z) =
      fun z => dirDeriv e3 j u z + dirDeriv e3 j v z := by
    ext z; unfold dirDeriv
    have h1 := ((hu.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
    have h2 := ((hv.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
    change fderiv ℝ (u + v) z (e3 j) = _
    rw [(h1.add h2).fderiv]; rfl
  rw [hd1]
  have hdu : ContDiff ℝ 1 (dirDeriv e3 j u) :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hu).2.2
  have hdv : ContDiff ℝ 1 (dirDeriv e3 j v) :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hv).2.2
  change fderiv ℝ (dirDeriv e3 j u + dirDeriv e3 j v) x (e3 j) =
    fderiv ℝ (dirDeriv e3 j u) x (e3 j) + fderiv ℝ (dirDeriv e3 j v) x (e3 j)
  rw [((hdu.differentiable one_ne_zero x).hasFDerivAt.add
    (hdv.differentiable one_ne_zero x).hasFDerivAt).fderiv]; rfl

private lemma laplacian_sub_C {u v : R3 → ℂ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : R3) :
    laplacian (fun z => u z - v z) x = laplacian u x - laplacian v x := by
  rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3,
    laplacian_eq_sum_dirDeriv2 e3, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dirDeriv_dirDeriv e3 j (hu.sub hv), ← dirDeriv_dirDeriv e3 j hu,
    ← dirDeriv_dirDeriv e3 j hv]
  have hd1 : dirDeriv e3 j (fun z => u z - v z) =
      fun z => dirDeriv e3 j u z - dirDeriv e3 j v z := by
    ext z; unfold dirDeriv
    have h1 := ((hu.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
    have h2 := ((hv.of_le (by norm_num)).differentiable one_ne_zero z).hasFDerivAt
    change fderiv ℝ (u - v) z (e3 j) = _
    rw [(h1.sub h2).fderiv]; rfl
  rw [hd1]
  have hdu : ContDiff ℝ 1 (dirDeriv e3 j u) :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hu).2.2
  have hdv : ContDiff ℝ 1 (dirDeriv e3 j v) :=
    (ContinuousLinearMap.apply ℝ ℂ (e3 j)).contDiff.comp (contDiff_succ_iff_fderiv.mp hv).2.2
  change fderiv ℝ (dirDeriv e3 j u - dirDeriv e3 j v) x (e3 j) =
    fderiv ℝ (dirDeriv e3 j u) x (e3 j) - fderiv ℝ (dirDeriv e3 j v) x (e3 j)
  rw [((hdu.differentiable one_ne_zero x).hasFDerivAt.sub
    (hdv.differentiable one_ne_zero x).hasFDerivAt).fderiv]; rfl

theorem laplacian_wedgeAntisym {L : ℝ} {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) (x : R3) :
    let y := x + wedgeShift L
    laplacian (wedgeAntisym L u) x =
      laplacian u y - laplacian u (reflSign1 y) -
        laplacian u (reflSign2 y) + laplacian u (reflSign12 y) := by
  intro y
  have hs : ContDiff ℝ 2 (fun z : R3 => z + wedgeShift L) := contDiff_id.add contDiff_const
  have h0 : ContDiff ℝ 2 (fun z => u (z + wedgeShift L)) := hu.comp hs
  have h1 : ContDiff ℝ 2 (fun z => u (reflSign1 (z + wedgeShift L))) :=
    hu.comp (contDiff_reflSign1.comp hs)
  have h2 : ContDiff ℝ 2 (fun z => u (reflSign2 (z + wedgeShift L))) :=
    hu.comp (contDiff_reflSign2.comp hs)
  have h12 : ContDiff ℝ 2 (fun z => u (reflSign12 (z + wedgeShift L))) :=
    hu.comp (contDiff_reflSign12.comp hs)
  unfold wedgeAntisym
  rw [laplacian_add_C ((h0.sub h1).sub h2) h12 x, laplacian_sub_C (h0.sub h1) h2 x,
    laplacian_sub_C h0 h1 x]
  have hl0 : laplacian (fun z => u (z + wedgeShift L)) x = laplacian u y :=
    laplacian_comp_add_const_C (wedgeShift L) hu x
  have hl1 : laplacian (fun z => u (reflSign1 (z + wedgeShift L))) x =
      laplacian u (reflSign1 y) := by
    have h := laplacian_comp_add_const_C (wedgeShift L) (hu.comp contDiff_reflSign1) x
    change laplacian (fun z => (u ∘ reflSign1) (z + wedgeShift L)) x = _
    rw [h]
    exact laplacian_comp_sign_CLM reflSign1CLM (fun j => if j = 1 then -1 else 1)
      (fun j => by split_ifs <;> simp)
      (fun j => by ext k; fin_cases j <;> fin_cases k <;> simp [reflSign1CLM, reflSign1]) hu y
  have hl2 : laplacian (fun z => u (reflSign2 (z + wedgeShift L))) x =
      laplacian u (reflSign2 y) := by
    have h := laplacian_comp_add_const_C (wedgeShift L) (hu.comp contDiff_reflSign2) x
    change laplacian (fun z => (u ∘ reflSign2) (z + wedgeShift L)) x = _
    rw [h]
    exact laplacian_comp_sign_CLM reflSign2CLM (fun j => if j = 2 then -1 else 1)
      (fun j => by split_ifs <;> simp)
      (fun j => by ext k; fin_cases j <;> fin_cases k <;> simp [reflSign2CLM, reflSign2]) hu y
  have hl12 : laplacian (fun z => u (reflSign12 (z + wedgeShift L))) x =
      laplacian u (reflSign12 y) := by
    have h := laplacian_comp_add_const_C (wedgeShift L) (hu.comp contDiff_reflSign12) x
    change laplacian (fun z => (u ∘ reflSign12) (z + wedgeShift L)) x = _
    rw [h]
    exact laplacian_comp_sign_CLM reflSign12CLM (fun j => if j = 0 then 1 else -1)
      (fun j => by split_ifs <;> simp)
      (fun j => by ext k; fin_cases j <;> fin_cases k <;> simp [reflSign12CLM, reflSign12]) hu y
  rw [hl0, hl1, hl2, hl12]

/-- PDE residual bound on `Q_L` for `wedgeAntisym L u` from the reflected residual on `Q_{4L}`. -/
theorem wedgeAntisym_residual_L2_le {L : ℝ} (hL : 0 < L) {q q_tilde : R3 → ℂ}
    (hq : Continuous q) (hqt : Continuous q_tilde)
    (heq_box : ∀ x ∈ boxSetND e3 L, q x = q_tilde (x + wedgeShift L))
    (heven1 : ∀ y : R3, q_tilde (reflSign1 y) = q_tilde y)
    (heven2 : ∀ y : R3, q_tilde (reflSign2 y) = q_tilde y)
    {u : R3 → ℂ} (hu : ContDiff ℝ 2 u) :
    ∫ x in boxSetND e3 L, ‖-laplacian (wedgeAntisym L u) x + q x * wedgeAntisym L u x‖ ^ 2 ≤
      16 * ∫ z in boxSetND e3 (4 * L), ‖-laplacian u z + q_tilde z * u z‖ ^ 2 := by
  let R : R3 → ℂ := fun z => -laplacian u z + q_tilde z * u z
  have hlap_c : Continuous (laplacian u) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 u)]
    exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hu
  have hR_c : Continuous R := hlap_c.neg.add (hqt.mul hu.continuous)
  have hlap_v_c : Continuous (laplacian (wedgeAntisym L u)) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 (wedgeAntisym L u))]
    exact continuous_finsetSum_ksu _ fun j _ =>
      continuous_dirDeriv2 e3 j (contDiff_wedgeAntisym hu)
  have heven12 : ∀ y : R3, q_tilde (reflSign12 y) = q_tilde y := fun y => by
    have h : reflSign12 y = reflSign1 (reflSign2 y) := by
      ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
    rw [h, heven1, heven2]
  have hpt : ∀ x ∈ boxSetND e3 L,
      ‖-laplacian (wedgeAntisym L u) x + q x * wedgeAntisym L u x‖ ^ 2 ≤
        4 * ‖R (x + wedgeShift L)‖ ^ 2 +
        4 * ‖R (reflSign1 (x + wedgeShift L))‖ ^ 2 +
        4 * ‖R (reflSign2 (x + wedgeShift L))‖ ^ 2 +
        4 * ‖R (reflSign12 (x + wedgeShift L))‖ ^ 2 := by
    intro x hx
    set y := x + wedgeShift L
    have hsplit : -laplacian (wedgeAntisym L u) x + q x * wedgeAntisym L u x =
        R y - R (reflSign1 y) - R (reflSign2 y) + R (reflSign12 y) := by
      rw [laplacian_wedgeAntisym hu x, heq_box x hx]
      dsimp only [R, wedgeAntisym]
      rw [heven1 y, heven2 y, heven12 y]; ring
    rw [hsplit]
    have htri : ‖R y - R (reflSign1 y) - R (reflSign2 y) + R (reflSign12 y)‖ ≤
        ‖R y‖ + ‖R (reflSign1 y)‖ + ‖R (reflSign2 y)‖ + ‖R (reflSign12 y)‖ := by
      calc _ ≤ ‖R y - R (reflSign1 y) - R (reflSign2 y)‖ + ‖R (reflSign12 y)‖ := norm_add_le _ _
        _ ≤ ‖R y - R (reflSign1 y)‖ + ‖R (reflSign2 y)‖ + ‖R (reflSign12 y)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    set a0 := ‖R y‖; set a1 := ‖R (reflSign1 y)‖
    set a2 := ‖R (reflSign2 y)‖; set a3 := ‖R (reflSign12 y)‖
    nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
      sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
  have hsh : Continuous (fun x : R3 => x + wedgeShift L) := continuous_id.add continuous_const
  have hi_l : IntegrableOn (fun x =>
      ‖-laplacian (wedgeAntisym L u) x + q x * wedgeAntisym L u x‖ ^ 2) (boxSetND e3 L) volume :=
    integrableOn_box3_R_ksu
      ((hlap_v_c.neg.add (hq.mul (contDiff_wedgeAntisym hu).continuous)).norm.pow 2)
  have hi0 : IntegrableOn (fun x => 4 * ‖R (x + wedgeShift L)‖ ^ 2) (boxSetND e3 L) volume :=
    (integrableOn_box3_R_ksu ((hR_c.comp hsh).norm.pow 2)).const_mul 4
  have hi1 : IntegrableOn (fun x => 4 * ‖R (reflSign1 (x + wedgeShift L))‖ ^ 2)
      (boxSetND e3 L) volume :=
    (integrableOn_box3_R_ksu
      ((hR_c.comp ((contDiff_reflSign1 (n := 1)).continuous.comp hsh)).norm.pow 2)).const_mul 4
  have hi2 : IntegrableOn (fun x => 4 * ‖R (reflSign2 (x + wedgeShift L))‖ ^ 2)
      (boxSetND e3 L) volume :=
    (integrableOn_box3_R_ksu
      ((hR_c.comp ((contDiff_reflSign2 (n := 1)).continuous.comp hsh)).norm.pow 2)).const_mul 4
  have hi12 : IntegrableOn (fun x => 4 * ‖R (reflSign12 (x + wedgeShift L))‖ ^ 2)
      (boxSetND e3 L) volume :=
    (integrableOn_box3_R_ksu
      ((hR_c.comp ((contDiff_reflSign12 (n := 1)).continuous.comp hsh)).norm.pow 2)).const_mul 4
  have hi01 : IntegrableOn (fun x => 4 * ‖R (x + wedgeShift L)‖ ^ 2 +
      4 * ‖R (reflSign1 (x + wedgeShift L))‖ ^ 2) (boxSetND e3 L) volume := hi0.add hi1
  have hi012 : IntegrableOn (fun x => 4 * ‖R (x + wedgeShift L)‖ ^ 2 +
      4 * ‖R (reflSign1 (x + wedgeShift L))‖ ^ 2 +
      4 * ‖R (reflSign2 (x + wedgeShift L))‖ ^ 2) (boxSetND e3 L) volume := hi01.add hi2
  have hb0 := setIntegral_boxSetND_reflShift_le hL (LinearIsometryEquiv.refl ℝ R3)
    (fun _ => rfl) (fun _ _ => rfl) (hR_c.norm.pow 2) (fun _ => sq_nonneg _)
  have hb1 := setIntegral_boxSetND_reflShift_le hL reflSign1LIE
    (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign1LIE, reflSign1])
    (hR_c.norm.pow 2) (fun _ => sq_nonneg _)
  have hb2 := setIntegral_boxSetND_reflShift_le hL reflSign2LIE
    (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign2LIE, reflSign2])
    (hR_c.norm.pow 2) (fun _ => sq_nonneg _)
  have hb12 := setIntegral_boxSetND_reflShift_le hL reflSign12LIE
    (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign12LIE, reflSign12])
    (hR_c.norm.pow 2) (fun _ => sq_nonneg _)
  calc ∫ x in boxSetND e3 L, ‖-laplacian (wedgeAntisym L u) x + q x * wedgeAntisym L u x‖ ^ 2
      ≤ ∫ x in boxSetND e3 L, (4 * ‖R (x + wedgeShift L)‖ ^ 2 +
          4 * ‖R (reflSign1 (x + wedgeShift L))‖ ^ 2 +
          4 * ‖R (reflSign2 (x + wedgeShift L))‖ ^ 2 +
          4 * ‖R (reflSign12 (x + wedgeShift L))‖ ^ 2) :=
        setIntegral_mono_on hi_l (hi012.add hi12) (measurableSet_boxSetND e3 L) hpt
    _ = 4 * (∫ x in boxSetND e3 L, ‖R (x + wedgeShift L)‖ ^ 2) +
        4 * (∫ x in boxSetND e3 L, ‖R (reflSign1 (x + wedgeShift L))‖ ^ 2) +
        4 * (∫ x in boxSetND e3 L, ‖R (reflSign2 (x + wedgeShift L))‖ ^ 2) +
        4 * (∫ x in boxSetND e3 L, ‖R (reflSign12 (x + wedgeShift L))‖ ^ 2) := by
        rw [integral_add hi012 hi12, integral_add hi01 hi2, integral_add hi0 hi1,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 16 * ∫ z in boxSetND e3 (4 * L), ‖R z‖ ^ 2 := by
        change ∫ x in boxSetND e3 L, ‖R (x + wedgeShift L)‖ ^ 2 ≤
          ∫ z in boxSetND e3 (4 * L), ‖R z‖ ^ 2 at hb0
        change ∫ x in boxSetND e3 L, ‖R (reflSign1 (x + wedgeShift L))‖ ^ 2 ≤
          ∫ z in boxSetND e3 (4 * L), ‖R z‖ ^ 2 at hb1
        change ∫ x in boxSetND e3 L, ‖R (reflSign2 (x + wedgeShift L))‖ ^ 2 ≤
          ∫ z in boxSetND e3 (4 * L), ‖R z‖ ^ 2 at hb2
        change ∫ x in boxSetND e3 L, ‖R (reflSign12 (x + wedgeShift L))‖ ^ 2 ≤
          ∫ z in boxSetND e3 (4 * L), ‖R z‖ ^ 2 at hb12
        linarith

/-- Dual Carleman-weighted `L²` boundary norm on ONLY the three opposite faces
`{x 0 = -L/2}`, `{x 1 = +L/2}`, `{x 2 = +L/2}` (with shifted pole `wedgePole a L`). -/
def threeOppositeFacesDualSq {a m : ℝ} (hm : 0 < m) (hma : m < a) (L c₀ τ : ℝ)
    (u : R3 → ℂ) : ℝ :=
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 0 (-L / 2) y + wedgeShift L)) *
      ‖u (boxPoint e3 0 (-L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 1 (L / 2) y + wedgeShift L)) *
      ‖u (boxPoint e3 1 (L / 2) y)‖ ^ 2) +
  (∫ y in boxCube 2 L,
    Real.exp (-2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 2 (L / 2) y + wedgeShift L)) *
      ‖u (boxPoint e3 2 (L / 2) y)‖ ^ 2)

private lemma ksuPhi_reflSign1 {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) (y : R3) :
    ksuPhi hm hma σ α (reflSign1 y) = ksuPhi hm hma σ α y := by
  unfold ksuPhi; rw [ksuLogR_reflSign1]

private lemma ksuPhi_reflSign2 {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) (y : R3) :
    ksuPhi hm hma σ α (reflSign2 y) = ksuPhi hm hma σ α y := by
  unfold ksuPhi; rw [ksuLogR_reflSign2]

private lemma ksuPhi_reflSign12 {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ) (y : R3) :
    ksuPhi hm hma σ α (reflSign12 y) = ksuPhi hm hma σ α y := by
  unfold ksuPhi; rw [ksuLogR_reflSign12]

private lemma wedge_face_dual_bound_of_slice {a m L c₀ τ M_w B_slice : ℝ} (hL : 0 < L)
    (hm : 0 < m) (hma : m < a) (hc₀ : 0 < c₀) (hτ_pos : 0 < τ)
    (_hMw_nn : 0 ≤ M_w) (_hBs_nn : 0 ≤ B_slice)
    {c s : ℝ} {U₂ : R3 → ℂ} (hU₂_c : Continuous U₂)
    (hW_le : ∀ z ∈ closedBox3 (2 * L), |ksuW0 hm hma c s z| ≤ M_w)
    (hslice : ∀ (j : Fin 3) (s₀ : ℝ),
      ((j = 0 ∧ s₀ = -L / 2) ∨ (j = 1 ∧ (s₀ = L ∨ s₀ = -L)) ∨ (j = 2 ∧ (s₀ = L ∨ s₀ = -L))) →
      ∫ z in boxCube 2 (2 * L),
        ‖((Real.exp (-τ * ksuPhi hm hma (-1) (c₀ / τ) (boxPoint e3 j s₀ z)) : ℝ) : ℂ) *
          U₂ (boxPoint e3 j s₀ z)‖ ^ 2 ≤ B_slice) :
    threeOppositeFacesDualSq hm hma L c₀ τ
      (wedgeAntisym L (fun y => ksuLead2 hm hma c s τ y + U₂ y)) ≤
      96 * (M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + B_slice) := by
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  let u₂ : R3 → ℂ := fun y => ksuLead2 hm hma c s τ y + U₂ y
  let W_u : R3 → ℝ := fun z =>
    Real.exp (-2 * τ * φ_m z) * ‖u₂ z‖ ^ 2
  have hφ_c : Continuous φ_m := (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous
  have hu₂_c : Continuous u₂ := (contDiff_ksuLead2 hm hma c s τ (n := 1)).continuous.add hU₂_c
  have hWu_c : Continuous W_u :=
    (Real.continuous_exp.comp (continuous_const.mul hφ_c)).mul (hu₂_c.norm.pow 2)
  have hWu_le : ∀ z ∈ closedBox3 (2 * L),
      W_u z ≤ 2 * M_w ^ 2 +
        2 * ‖((Real.exp (-τ * φ_m z) : ℝ) : ℂ) * U₂ z‖ ^ 2 := by
    intro z hz
    have he_sq : Real.exp (-2 * τ * φ_m z) * ‖u₂ z‖ ^ 2 =
        ‖((Real.exp (-τ * φ_m z) : ℝ) : ℂ) * u₂ z‖ ^ 2 := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hlead_bd : ‖((Real.exp (-τ * φ_m z) : ℝ) : ℂ) * ksuLead2 hm hma c s τ z‖ ≤ M_w := by
      unfold ksuLead2 ksuZ
      have hexp_eq : ((Real.exp (-τ * φ_m z) : ℝ) : ℂ) *
          Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma z : ℂ) -
            Complex.I * (ksuPsi hm hma c s z : ℂ))) =
          ((Real.exp (-(c₀ / 2) * ksuLogR hm hma z ^ 2) : ℝ) : ℂ) *
            Complex.exp (((τ * ksuPsi hm hma c s z : ℝ) : ℂ) * Complex.I) := by
        dsimp only [φ_m]; unfold ksuPhi
        rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; field_simp [hτ_pos.ne']; ring
      have hreord : ((Real.exp (-τ * φ_m z) : ℝ) : ℂ) *
          (((ksuW0 hm hma c s z : ℝ) : ℂ) *
            Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma z : ℂ) -
              Complex.I * (ksuPsi hm hma c s z : ℂ)))) =
          ((ksuW0 hm hma c s z : ℝ) : ℂ) *
            (((Real.exp (-τ * φ_m z) : ℝ) : ℂ) *
              Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma z : ℂ) -
                Complex.I * (ksuPsi hm hma c s z : ℂ)))) := by ring
      rw [hreord, hexp_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hle1 : Real.exp (-(c₀ / 2) * ksuLogR hm hma z ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [sq_nonneg (ksuLogR hm hma z)]
      exact (mul_le_of_le_one_right (abs_nonneg _) hle1).trans (hW_le z hz)
    dsimp only [W_u]
    rw [he_sq]
    have htri : ‖((Real.exp (-τ * φ_m z) : ℝ) : ℂ) * u₂ z‖ ≤
        M_w + ‖((Real.exp (-τ * φ_m z) : ℝ) : ℂ) * U₂ z‖ := by
      dsimp only [u₂]; rw [mul_add]
      exact (norm_add_le _ _).trans (add_le_add hlead_bd le_rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (M_w - ‖((Real.exp (-τ * φ_m z) : ℝ) : ℂ) * U₂ z‖)]
  have hWu_slice : ∀ (j : Fin 3) (s₀ : ℝ),
      ((j = 0 ∧ s₀ = -L / 2) ∨ (j = 1 ∧ (s₀ = L ∨ s₀ = -L)) ∨ (j = 2 ∧ (s₀ = L ∨ s₀ = -L))) →
      ∫ z in boxCube 2 (2 * L), W_u (boxPoint e3 j s₀ z) ≤
        2 * M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + 2 * B_slice := by
    intro j s₀ hjs
    have hs₀_le : |s₀| ≤ L := by
      rcases hjs with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
      · rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]; linarith
      · exact (abs_of_pos hL).le
      · rw [abs_neg, abs_of_pos hL]
      · exact (abs_of_pos hL).le
      · rw [abs_neg, abs_of_pos hL]
    have hbp_c := continuous_boxPoint e3 j s₀
    have hi_l := integrableOn_boxCubeR_ksu (2 * L) (hWu_c.comp hbp_c)
    have hi_r1 : IntegrableOn (fun _ : Fin 2 → ℝ => 2 * M_w ^ 2) (boxCube 2 (2 * L)) volume :=
      integrableOn_boxCubeR_ksu (2 * L) continuous_const
    have hi_r2 : IntegrableOn (fun z : Fin 2 → ℝ =>
        2 * ‖((Real.exp (-τ * φ_m (boxPoint e3 j s₀ z)) : ℝ) : ℂ) *
          U₂ (boxPoint e3 j s₀ z)‖ ^ 2) (boxCube 2 (2 * L)) volume :=
      (integrableOn_boxCubeR_ksu (2 * L)
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (hφ_c.comp hbp_c)))).mul
            (hU₂_c.comp hbp_c)).norm.pow 2)).const_mul 2
    calc ∫ z in boxCube 2 (2 * L), W_u (boxPoint e3 j s₀ z)
        ≤ ∫ z in boxCube 2 (2 * L), (2 * M_w ^ 2 +
            2 * ‖((Real.exp (-τ * φ_m (boxPoint e3 j s₀ z)) : ℝ) : ℂ) *
              U₂ (boxPoint e3 j s₀ z)‖ ^ 2) :=
          setIntegral_mono_on hi_l (hi_r1.add hi_r2) (measurableSet_boxCube 2 (2 * L))
            fun z hz => by
            refine hWu_le _ (mem_closedBox3_iff.mpr fun k => ?_)
            by_cases hkj : k = j
            · subst hkj; rw [boxPoint_e3_apply_same]; linarith
            · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hkj
              rw [boxPoint_e3_apply_succAbove]
              have hi := hz i (Set.mem_univ i)
              exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
      _ = 2 * M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal +
          2 * (∫ z in boxCube 2 (2 * L),
            ‖((Real.exp (-τ * φ_m (boxPoint e3 j s₀ z)) : ℝ) : ℂ) *
              U₂ (boxPoint e3 j s₀ z)‖ ^ 2) := by
          rw [integral_add hi_r1 hi_r2, setIntegral_const, smul_eq_mul, Measure.real_def,
            integral_const_mul]; ring
      _ ≤ _ := by gcongr; exact hslice j s₀ hjs
  -- Helper: split each face of wedgeAntisym L u₂ into 4 signed-shift terms
  have h4split : ∀ (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ),
      Real.exp (-2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
        ‖wedgeAntisym L u₂ (boxPoint e3 j s y)‖ ^ 2 ≤
        4 * W_u (boxPoint e3 j s y + wedgeShift L) +
        4 * W_u (reflSign1 (boxPoint e3 j s y + wedgeShift L)) +
        4 * W_u (reflSign2 (boxPoint e3 j s y + wedgeShift L)) +
        4 * W_u (reflSign12 (boxPoint e3 j s y + wedgeShift L)) := by
    intro j s y
    set p := boxPoint e3 j s y + wedgeShift L
    have htri : ‖wedgeAntisym L u₂ (boxPoint e3 j s y)‖ ≤
        ‖u₂ p‖ + ‖u₂ (reflSign1 p)‖ + ‖u₂ (reflSign2 p)‖ + ‖u₂ (reflSign12 p)‖ := by
      unfold wedgeAntisym
      calc _ ≤ ‖u₂ p - u₂ (reflSign1 p) - u₂ (reflSign2 p)‖ + ‖u₂ (reflSign12 p)‖ :=
            norm_add_le _ _
        _ ≤ ‖u₂ p - u₂ (reflSign1 p)‖ + ‖u₂ (reflSign2 p)‖ + ‖u₂ (reflSign12 p)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    have hsq : ‖wedgeAntisym L u₂ (boxPoint e3 j s y)‖ ^ 2 ≤
        4 * ‖u₂ p‖ ^ 2 + 4 * ‖u₂ (reflSign1 p)‖ ^ 2 +
        4 * ‖u₂ (reflSign2 p)‖ ^ 2 + 4 * ‖u₂ (reflSign12 p)‖ ^ 2 := by
      have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
      set a0 := ‖u₂ p‖; set a1 := ‖u₂ (reflSign1 p)‖
      set a2 := ‖u₂ (reflSign2 p)‖; set a3 := ‖u₂ (reflSign12 p)‖
      nlinarith [sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
        sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
    have hmul := mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-2 * τ * φ_m p)).le
    dsimp only [W_u, φ_m] at hmul ⊢
    rw [ksuPhi_reflSign1, ksuPhi_reflSign2, ksuPhi_reflSign12]
    linarith
  have hface_bd : ∀ (j : Fin 3) (s : ℝ),
      (∀ (S : R3 → R3), (S = id ∨ S = reflSign1 ∨ S = reflSign2 ∨ S = reflSign12) →
        ∫ y in boxCube 2 L, W_u (S (boxPoint e3 j s y + wedgeShift L)) ≤
          2 * M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + 2 * B_slice) →
      ∫ y in boxCube 2 L,
        Real.exp (-2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
          ‖wedgeAntisym L u₂ (boxPoint e3 j s y)‖ ^ 2 ≤
        32 * (M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + B_slice) := by
    intro j s hS
    have hbp := continuous_boxPoint e3 j s
    have hbps : Continuous (fun y => boxPoint e3 j s y + wedgeShift L) := hbp.add continuous_const
    have hR1c : Continuous reflSign1 := (contDiff_reflSign1 (n := 1)).continuous
    have hR2c : Continuous reflSign2 := (contDiff_reflSign2 (n := 1)).continuous
    have hR12c : Continuous reflSign12 := (contDiff_reflSign12 (n := 1)).continuous
    have hi0 : IntegrableOn (fun y => 4 * W_u (boxPoint e3 j s y + wedgeShift L))
        (boxCube 2 L) volume := (integrableOn_boxCubeR_ksu L (hWu_c.comp hbps)).const_mul 4
    have hi1 : IntegrableOn (fun y => 4 * W_u (reflSign1 (boxPoint e3 j s y + wedgeShift L)))
        (boxCube 2 L) volume :=
      (integrableOn_boxCubeR_ksu L (hWu_c.comp (hR1c.comp hbps))).const_mul 4
    have hi2 : IntegrableOn (fun y => 4 * W_u (reflSign2 (boxPoint e3 j s y + wedgeShift L)))
        (boxCube 2 L) volume :=
      (integrableOn_boxCubeR_ksu L (hWu_c.comp (hR2c.comp hbps))).const_mul 4
    have hi12 : IntegrableOn (fun y => 4 * W_u (reflSign12 (boxPoint e3 j s y + wedgeShift L)))
        (boxCube 2 L) volume :=
      (integrableOn_boxCubeR_ksu L (hWu_c.comp (hR12c.comp hbps))).const_mul 4
    have hi01 : IntegrableOn (fun y => 4 * W_u (boxPoint e3 j s y + wedgeShift L) +
        4 * W_u (reflSign1 (boxPoint e3 j s y + wedgeShift L))) (boxCube 2 L) volume := hi0.add hi1
    have hi012 : IntegrableOn (fun y => 4 * W_u (boxPoint e3 j s y + wedgeShift L) +
        4 * W_u (reflSign1 (boxPoint e3 j s y + wedgeShift L)) +
        4 * W_u (reflSign2 (boxPoint e3 j s y + wedgeShift L))) (boxCube 2 L) volume := hi01.add hi2
    have h0 := hS id (Or.inl rfl)
    dsimp only [id] at h0
    have h1 := hS reflSign1 (Or.inr (Or.inl rfl))
    have h2 := hS reflSign2 (Or.inr (Or.inr (Or.inl rfl)))
    have h12 := hS reflSign12 (Or.inr (Or.inr (Or.inr rfl)))
    have hcongr_l : IntegrableOn (fun y =>
        Real.exp (-2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
          ‖wedgeAntisym L u₂ (boxPoint e3 j s y)‖ ^ 2) (boxCube 2 L) volume := by
      have hw_c : Continuous (wedgeAntisym L u₂) := by
        have hsc : Continuous (fun x : R3 => x + wedgeShift L) := continuous_id.add continuous_const
        unfold wedgeAntisym
        exact (((hu₂_c.comp hsc).sub (hu₂_c.comp (hR1c.comp hsc))).sub
          (hu₂_c.comp (hR2c.comp hsc))).add (hu₂_c.comp (hR12c.comp hsc))
      exact integrableOn_boxCubeR_ksu L
        ((Real.continuous_exp.comp (continuous_const.mul (hφ_c.comp hbps))).mul
          ((hw_c.comp hbp).norm.pow 2))
    calc ∫ y in boxCube 2 L,
          Real.exp (-2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
            ‖wedgeAntisym L u₂ (boxPoint e3 j s y)‖ ^ 2
        ≤ ∫ y in boxCube 2 L, (4 * W_u (boxPoint e3 j s y + wedgeShift L) +
            4 * W_u (reflSign1 (boxPoint e3 j s y + wedgeShift L)) +
            4 * W_u (reflSign2 (boxPoint e3 j s y + wedgeShift L)) +
            4 * W_u (reflSign12 (boxPoint e3 j s y + wedgeShift L))) :=
          setIntegral_mono_on hcongr_l (hi012.add hi12) (measurableSet_boxCube 2 L)
            fun y _ => h4split j s y
      _ = 4 * (∫ y in boxCube 2 L, W_u (boxPoint e3 j s y + wedgeShift L)) +
          4 * (∫ y in boxCube 2 L, W_u (reflSign1 (boxPoint e3 j s y + wedgeShift L))) +
          4 * (∫ y in boxCube 2 L, W_u (reflSign2 (boxPoint e3 j s y + wedgeShift L))) +
          4 * (∫ y in boxCube 2 L, W_u (reflSign12 (boxPoint e3 j s y + wedgeShift L))) := by
          rw [integral_add hi012 hi12, integral_add hi01 hi2, integral_add hi0 hi1,
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith
  have hWunn : ∀ z, 0 ≤ W_u z := fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  -- Helper applying signedShift_le + hWu_slice
  have hshift_face : ∀ (j : Fin 3) (s₀ : ℝ)
      (hjs : (j = 0 ∧ s₀ = -L / 2) ∨ (j = 1 ∧ (s₀ = L ∨ s₀ = -L)) ∨ (j = 2 ∧ (s₀ = L ∨ s₀ = -L)))
      (σ : Fin 2 → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
      (c' : Fin 2 → ℝ) (hc' : ∀ i, |c' i| ≤ L / 2),
      ∫ y in boxCube 2 L, W_u (boxPoint e3 j s₀ (fun i => σ i * (y i + c' i))) ≤
        2 * M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + 2 * B_slice :=
    fun j s₀ hjs σ hσ c' hc' =>
      (setIntegral_boxCube2_signedShift_le hL σ hσ c' hc'
        (hWu_c.comp (continuous_boxPoint e3 j s₀)) (fun _ => hWunn _)).trans
        (hWu_slice j s₀ hjs)
  have hf0 : ∫ y in boxCube 2 L,
      Real.exp (-2 * τ * φ_m (boxPoint e3 0 (-L / 2) y + wedgeShift L)) *
        ‖wedgeAntisym L u₂ (boxPoint e3 0 (-L / 2) y)‖ ^ 2 ≤
      32 * (M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + B_slice) := by
    refine hface_bd 0 (-L / 2) fun S hS => ?_
    rcases hS with rfl | rfl | rfl | rfl
    · have heq : ∀ y : Fin 2 → ℝ, boxPoint e3 0 (-L / 2) y + wedgeShift L =
          boxPoint e3 0 (-L / 2) (fun i => (1 : ℝ) * (y i + L / 2)) := fun y => by
        ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
        · rw [PiLp.add_apply, boxPoint_e3_apply_same, boxPoint_e3_apply_same]; simp [wedgeShift]
        · rw [PiLp.add_apply, show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
        · rw [PiLp.add_apply, show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [id, heq]
      exact hshift_face 0 (-L / 2) (Or.inl ⟨rfl, rfl⟩) (fun _ => 1) (fun _ => Or.inl rfl)
        (fun _ => L / 2) (fun _ => (abs_of_pos (half_pos hL)).le)
    · have heq : ∀ y : Fin 2 → ℝ, reflSign1 (boxPoint e3 0 (-L / 2) y + wedgeShift L) =
          boxPoint e3 0 (-L / 2) (fun i => (if i = 0 then (-1 : ℝ) else 1) * (y i + L / 2)) :=
        fun y => by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [(reflSign1_apply _).1, PiLp.add_apply, boxPoint_e3_apply_same,
              boxPoint_e3_apply_same]; simp [wedgeShift]
          · rw [(reflSign1_apply _).2.1, PiLp.add_apply,
              show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
          · rw [(reflSign1_apply _).2.2, PiLp.add_apply,
              show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 0 (-L / 2) (Or.inl ⟨rfl, rfl⟩) (fun i => if i = 0 then -1 else 1)
        (fun i => by fin_cases i <;> simp) (fun _ => L / 2)
        (fun _ => (abs_of_pos (half_pos hL)).le)
    · have heq : ∀ y : Fin 2 → ℝ, reflSign2 (boxPoint e3 0 (-L / 2) y + wedgeShift L) =
          boxPoint e3 0 (-L / 2) (fun i => (if i = 1 then (-1 : ℝ) else 1) * (y i + L / 2)) :=
        fun y => by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [(reflSign2_apply _).1, PiLp.add_apply, boxPoint_e3_apply_same,
              boxPoint_e3_apply_same]; simp [wedgeShift]
          · rw [(reflSign2_apply _).2.1, PiLp.add_apply,
              show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
          · rw [(reflSign2_apply _).2.2, PiLp.add_apply,
              show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 0 (-L / 2) (Or.inl ⟨rfl, rfl⟩) (fun i => if i = 1 then -1 else 1)
        (fun i => by fin_cases i <;> simp) (fun _ => L / 2)
        (fun _ => (abs_of_pos (half_pos hL)).le)
    · have heq : ∀ y : Fin 2 → ℝ, reflSign12 (boxPoint e3 0 (-L / 2) y + wedgeShift L) =
          boxPoint e3 0 (-L / 2) (fun i => (-1 : ℝ) * (y i + L / 2)) := fun y => by
        ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · rw [(reflSign12_apply _).1, PiLp.add_apply, boxPoint_e3_apply_same,
            boxPoint_e3_apply_same]; simp [wedgeShift]
        · rw [(reflSign12_apply _).2.1, PiLp.add_apply,
            show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
        · rw [(reflSign12_apply _).2.2, PiLp.add_apply,
            show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 0 (-L / 2) (Or.inl ⟨rfl, rfl⟩) (fun _ => -1) (fun _ => Or.inr rfl)
        (fun _ => L / 2) (fun _ => (abs_of_pos (half_pos hL)).le)
  have hf1 : ∫ y in boxCube 2 L,
      Real.exp (-2 * τ * φ_m (boxPoint e3 1 (L / 2) y + wedgeShift L)) *
        ‖wedgeAntisym L u₂ (boxPoint e3 1 (L / 2) y)‖ ^ 2 ≤
      32 * (M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + B_slice) := by
    refine hface_bd 1 (L / 2) fun S hS => ?_
    have hc_bd : ∀ i : Fin 2, |if i = 0 then (0 : ℝ) else L / 2| ≤ L / 2 := fun i => by
      fin_cases i
      · simp; linarith
      · simp [(abs_of_pos (half_pos hL)).le]
    rcases hS with rfl | rfl | rfl | rfl
    · have heq : ∀ y : Fin 2 → ℝ, boxPoint e3 1 (L / 2) y + wedgeShift L =
          boxPoint e3 1 L (fun i => (1 : ℝ) * (y i + if i = 0 then 0 else L / 2)) := fun y => by
        ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
        · rw [PiLp.add_apply, show (0 : Fin 3) = (1 : Fin 3).succAbove 0 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
        · rw [PiLp.add_apply, boxPoint_e3_apply_same, boxPoint_e3_apply_same]; simp [wedgeShift]
        · rw [PiLp.add_apply, show (2 : Fin 3) = (1 : Fin 3).succAbove 1 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [id, heq]
      exact hshift_face 1 L (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) (fun _ => 1) (fun _ => Or.inl rfl)
        (fun i => if i = 0 then 0 else L / 2) hc_bd
    · have heq : ∀ y : Fin 2 → ℝ, reflSign1 (boxPoint e3 1 (L / 2) y + wedgeShift L) =
          boxPoint e3 1 (-L) (fun i => (1 : ℝ) * (y i + if i = 0 then 0 else L / 2)) := fun y => by
        ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · rw [(reflSign1_apply _).1, PiLp.add_apply,
            show (0 : Fin 3) = (1 : Fin 3).succAbove 0 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
        · rw [(reflSign1_apply _).2.1, PiLp.add_apply, boxPoint_e3_apply_same,
            boxPoint_e3_apply_same]; simp [wedgeShift]
        · rw [(reflSign1_apply _).2.2, PiLp.add_apply,
            show (2 : Fin 3) = (1 : Fin 3).succAbove 1 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 1 (-L) (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)) (fun _ => 1)
        (fun _ => Or.inl rfl) (fun i => if i = 0 then 0 else L / 2) hc_bd
    · have heq : ∀ y : Fin 2 → ℝ, reflSign2 (boxPoint e3 1 (L / 2) y + wedgeShift L) =
          boxPoint e3 1 L
            (fun i => (if i = 1 then (-1 : ℝ) else 1) * (y i + if i = 0 then 0 else L / 2)) :=
        fun y => by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [(reflSign2_apply _).1, PiLp.add_apply,
              show (0 : Fin 3) = (1 : Fin 3).succAbove 0 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
          · rw [(reflSign2_apply _).2.1, PiLp.add_apply, boxPoint_e3_apply_same,
              boxPoint_e3_apply_same]; simp [wedgeShift]
          · rw [(reflSign2_apply _).2.2, PiLp.add_apply,
              show (2 : Fin 3) = (1 : Fin 3).succAbove 1 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 1 L (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)) (fun i => if i = 1 then -1 else 1)
        (fun i => by fin_cases i <;> simp) (fun i => if i = 0 then 0 else L / 2) hc_bd
    · have heq : ∀ y : Fin 2 → ℝ, reflSign12 (boxPoint e3 1 (L / 2) y + wedgeShift L) =
          boxPoint e3 1 (-L)
            (fun i => (if i = 1 then (-1 : ℝ) else 1) * (y i + if i = 0 then 0 else L / 2)) :=
        fun y => by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [(reflSign12_apply _).1, PiLp.add_apply,
              show (0 : Fin 3) = (1 : Fin 3).succAbove 0 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
          · rw [(reflSign12_apply _).2.1, PiLp.add_apply, boxPoint_e3_apply_same,
              boxPoint_e3_apply_same]; simp [wedgeShift]
          · rw [(reflSign12_apply _).2.2, PiLp.add_apply,
              show (2 : Fin 3) = (1 : Fin 3).succAbove 1 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 1 (-L) (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))
        (fun i => if i = 1 then -1 else 1) (fun i => by fin_cases i <;> simp)
        (fun i => if i = 0 then 0 else L / 2) hc_bd
  have hf2 : ∫ y in boxCube 2 L,
      Real.exp (-2 * τ * φ_m (boxPoint e3 2 (L / 2) y + wedgeShift L)) *
        ‖wedgeAntisym L u₂ (boxPoint e3 2 (L / 2) y)‖ ^ 2 ≤
      32 * (M_w ^ 2 * (volume (boxCube 2 (2 * L))).toReal + B_slice) := by
    refine hface_bd 2 (L / 2) fun S hS => ?_
    have hc_bd : ∀ i : Fin 2, |if i = 0 then (0 : ℝ) else L / 2| ≤ L / 2 := fun i => by
      fin_cases i
      · simp; linarith
      · simp [(abs_of_pos (half_pos hL)).le]
    rcases hS with rfl | rfl | rfl | rfl
    · have heq : ∀ y : Fin 2 → ℝ, boxPoint e3 2 (L / 2) y + wedgeShift L =
          boxPoint e3 2 L (fun i => (1 : ℝ) * (y i + if i = 0 then 0 else L / 2)) := fun y => by
        ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
        · rw [PiLp.add_apply, show (0 : Fin 3) = (2 : Fin 3).succAbove 0 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
          simp [wedgeShift, Fin.succAbove]
        · rw [PiLp.add_apply, show (1 : Fin 3) = (2 : Fin 3).succAbove 1 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
          simp [wedgeShift, Fin.succAbove]
        · rw [PiLp.add_apply, boxPoint_e3_apply_same, boxPoint_e3_apply_same]; simp [wedgeShift]
      simp_rw [id, heq]
      exact hshift_face 2 L (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)) (fun _ => 1) (fun _ => Or.inl rfl)
        (fun i => if i = 0 then 0 else L / 2) hc_bd
    · have heq : ∀ y : Fin 2 → ℝ, reflSign1 (boxPoint e3 2 (L / 2) y + wedgeShift L) =
          boxPoint e3 2 L
            (fun i => (if i = 1 then (-1 : ℝ) else 1) * (y i + if i = 0 then 0 else L / 2)) :=
        fun y => by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [(reflSign1_apply _).1, PiLp.add_apply,
              show (0 : Fin 3) = (2 : Fin 3).succAbove 0 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
            simp [wedgeShift, Fin.succAbove]
          · rw [(reflSign1_apply _).2.1, PiLp.add_apply,
              show (1 : Fin 3) = (2 : Fin 3).succAbove 1 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
            simp [wedgeShift, Fin.succAbove]
          · rw [(reflSign1_apply _).2.2, PiLp.add_apply, boxPoint_e3_apply_same,
              boxPoint_e3_apply_same]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 2 L (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)) (fun i => if i = 1 then -1 else 1)
        (fun i => by fin_cases i <;> simp) (fun i => if i = 0 then 0 else L / 2) hc_bd
    · have heq : ∀ y : Fin 2 → ℝ, reflSign2 (boxPoint e3 2 (L / 2) y + wedgeShift L) =
          boxPoint e3 2 (-L) (fun i => (1 : ℝ) * (y i + if i = 0 then 0 else L / 2)) := fun y => by
        ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · rw [(reflSign2_apply _).1, PiLp.add_apply,
            show (0 : Fin 3) = (2 : Fin 3).succAbove 0 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
          simp [wedgeShift, Fin.succAbove]
        · rw [(reflSign2_apply _).2.1, PiLp.add_apply,
            show (1 : Fin 3) = (2 : Fin 3).succAbove 1 from rfl,
            boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
          simp [wedgeShift, Fin.succAbove]
        · rw [(reflSign2_apply _).2.2, PiLp.add_apply, boxPoint_e3_apply_same,
            boxPoint_e3_apply_same]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 2 (-L) (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)) (fun _ => 1)
        (fun _ => Or.inl rfl) (fun i => if i = 0 then 0 else L / 2) hc_bd
    · have heq : ∀ y : Fin 2 → ℝ, reflSign12 (boxPoint e3 2 (L / 2) y + wedgeShift L) =
          boxPoint e3 2 (-L)
            (fun i => (if i = 1 then (-1 : ℝ) else 1) * (y i + if i = 0 then 0 else L / 2)) :=
        fun y => by
          ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · rw [(reflSign12_apply _).1, PiLp.add_apply,
              show (0 : Fin 3) = (2 : Fin 3).succAbove 0 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
            simp [wedgeShift, Fin.succAbove]
          · rw [(reflSign12_apply _).2.1, PiLp.add_apply,
              show (1 : Fin 3) = (2 : Fin 3).succAbove 1 from rfl,
              boxPoint_e3_apply_succAbove, boxPoint_e3_apply_succAbove]
            simp [wedgeShift, Fin.succAbove]
          · rw [(reflSign12_apply _).2.2, PiLp.add_apply, boxPoint_e3_apply_same,
              boxPoint_e3_apply_same]; simp [wedgeShift]
      simp_rw [heq]
      exact hshift_face 2 (-L) (Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩))
        (fun i => if i = 1 then -1 else 1) (fun i => by fin_cases i <;> simp)
        (fun i => if i = 0 then 0 else L / 2) hc_bd
  unfold threeOppositeFacesDualSq
  linarith

/-- **Uniform `O(1)` Dual 3-Opposite-Face Bound for Antisymmetrized KSU CGOs:**
Constructs `U₂ ∈ C^∞(ℝ³, ℂ)` on `Q_{4L}` (`L' > 4 L`, `L'/2 < m < a`) such that
`u₂ = ksuLead2 + U₂` has arbitrarily small PDE residual `≤ η` on `Q_{4L}`, `L²`-weighted
remainder `≤ C₂ / τ²`, AND its antisymmetrization `v₂ = wedgeAntisym L u₂` satisfies the uniform
`τ`-independent bound `threeOppositeFacesDualSq hm hma L c₀ τ v₂ ≤ C_three`! -/
theorem wedge_dual_cgo_three_faces_bound {L L' a m c₀ c s : ℝ}
    (hL : 0 < L) (hLL' : 4 * L < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a)
    (hc₀ : 0 < c₀) (hcs : c ^ 2 + s ^ 2 = 1) {q₂ : R3 → ℂ} (hq₂ : Continuous q₂) :
    ∃ τ₀ ≥ (1 : ℝ), ∃ C₂ > 0, ∃ C_three > 0, ∀ {τ η : ℝ}, τ₀ ≤ τ → 0 < η →
      ∃ U₂ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) U₂ ∧
        let u₂ : R3 → ℂ := fun y => ksuLead2 hm hma c s τ y + U₂ y
        (∫ y in boxSetND e3 (4 * L), ‖-laplacian u₂ y + q₂ y * u₂ y‖ ^ 2) ≤ η ∧
        (∫ y in boxSetND e3 (4 * L),
          ‖((Real.exp (τ * ksuLogR hm hma y) : ℝ) : ℂ) * U₂ y‖ ^ 2) ≤ C₂ / τ ^ 2 ∧
        threeOppositeFacesDualSq hm hma L c₀ τ (wedgeAntisym L u₂) ≤ C_three := by
  have h4L : 0 < 4 * L := by positivity
  have h2L : 0 < 2 * L := by positivity
  have h23L : 2 * L < 3 * L := by linarith
  have h34L : 3 * L ≤ 4 * L := by linarith
  obtain ⟨τ₀, hτ0_ge1, C₂, hC₂_pos, _, _, hdual⟩ :=
    ksu_cgo_dual_quasimode_exists h4L hLL' hm hmL' hma hc₀ hcs hq₂
  obtain ⟨M_t, hMt⟩ := (isCompact_closedBox3 (3 * L)).exists_bound_of_continuousOn
    (contDiff_ksuLogR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_q, hMq⟩ := (isCompact_closedBox3 (3 * L)).exists_bound_of_continuousOn hq₂.continuousOn
  obtain ⟨M_w, hMw⟩ := (isCompact_closedBox3 (2 * L)).exists_bound_of_continuousOn
    (contDiff_ksuW0 hm hma c s (n := 1)).continuous.continuousOn
  have hgrad_t_bd : ∃ M_dt ≥ (0 : ℝ), ∀ x ∈ closedBox3 (3 * L), ∀ j : Fin 3,
      |dR3 j (ksuLogR hm hma) x| ≤ M_dt := by
    have hcont : Continuous (fun x => ∑ j : Fin 3, |dR3 j (ksuLogR hm hma) x|) :=
      continuous_finsetSum_ksu _ fun j _ =>
        (continuous_dR3_ksu j (contDiff_ksuLogR hm hma)).abs
    obtain ⟨M, hM⟩ := (isCompact_closedBox3 (3 * L)).exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun x hx j => ?_⟩
    have h1 := Finset.single_le_sum (f := fun k : Fin 3 => |dR3 k (ksuLogR hm hma) x|)
      (fun k _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 := hM x hx
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => abs_nonneg _)] at h2
    linarith [le_max_left M 0]
  obtain ⟨M_dt, hMdt_nn, hMdt⟩ := hgrad_t_bd
  obtain ⟨M_lt, hMlt⟩ := (isCompact_closedBox3 (3 * L)).exists_bound_of_continuousOn
    (continuous_finsetSum_ksu (Finset.univ : Finset (Fin 3)) fun j _ =>
      continuous_dR3_2_ksu j j (contDiff_ksuLogR hm hma)).abs.continuousOn
  set T_max : ℝ := max M_t 0
  set Mq_nn : ℝ := max M_q 0
  set Mw_nn : ℝ := max M_w 0
  set Mlt_nn : ℝ := max M_lt 0
  have hT_le : ∀ x ∈ closedBox3 (3 * L), |ksuLogR hm hma x| ≤ T_max := fun x hx => by
    have h1 := hMt x hx; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  have hQ_le : ∀ x ∈ closedBox3 (3 * L), ‖q₂ x‖ ≤ Mq_nn := fun x hx =>
    (hMq x hx).trans (le_max_left _ _)
  have hW_le : ∀ x ∈ closedBox3 (2 * L), |ksuW0 hm hma c s x| ≤ Mw_nn := fun x hx => by
    have h1 := hMw x hx; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left _ _)
  set M_g : ℝ := (1 + c₀ * T_max) * M_dt
  set M_lap : ℝ := (1 + c₀ * T_max) * Mlt_nn + 3 * c₀ * M_dt ^ 2
  obtain ⟨C_η, hCη_pos, hcacc⟩ := ksu_caccioppoli_grad_bound_3D h2L h23L
    (le_max_right M_q 0) (by positivity : 0 ≤ M_g) (by positivity : 0 ≤ M_lap)
  let A₂ : R3 → ℂ := fun x => ((ksuW0 hm hma c s x : ℝ) : ℂ)
  have hA₂_cd : ContDiff ℝ 2 A₂ := Complex.ofRealCLM.contDiff.comp (contDiff_ksuW0 hm hma c s)
  let G₂ : R3 → ℂ := fun x => -laplacian A₂ x + q₂ x * A₂ x
  have hG₂_cont : Continuous G₂ := by
    have hlapA : Continuous (laplacian A₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 A₂)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hA₂_cd
    exact hlapA.neg.add (hq₂.mul hA₂_cd.continuous)
  set I_G₂ : ℝ := ∫ x in boxSetND e3 (3 * L), ‖G₂ x‖ ^ 2
  have hIG₂_nn : 0 ≤ I_G₂ :=
    setIntegral_nonneg (measurableSet_boxSetND e3 (3 * L)) fun _ _ => sq_nonneg _
  set C_grad : ℝ := C_η * C₂ + (2 + 2 * I_G₂)
  set B_slice : ℝ := (2 / (2 * L)) * C₂ + 2 * (2 * L) * C_grad
  set C_three : ℝ := 96 * (Mw_nn ^ 2 * (volume (boxCube 2 (2 * L))).toReal + B_slice)
  have hBs_pos : 0 < B_slice := by positivity
  refine ⟨τ₀, hτ0_ge1, C₂, hC₂_pos, C_three, by positivity, fun {τ η} hτ hη => ?_⟩
  have hτ_ge1 : 1 ≤ τ := hτ0_ge1.trans hτ
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  set B_exp : ℝ := 2 * τ * T_max + c₀ * T_max ^ 2
  set η' : ℝ := min η (Real.exp (-B_exp))
  have hη'_pos : 0 < η' := lt_min hη (Real.exp_pos _)
  obtain ⟨U₂, hU₂_cd, hU₂_res, hU₂_L2, _⟩ := hdual hτ hη'_pos
  refine ⟨U₂, hU₂_cd, hU₂_res.trans (min_le_left _ _), hU₂_L2, ?_⟩
  let V₂ : R3 → ℂ := fun x => ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * U₂ x
  have hV₂_cd : ContDiff ℝ 2 V₂ :=
    (Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp
      (contDiff_const.mul (contDiff_ksuPhi hm hma (-1) (c₀ / τ))))).mul (hU₂_cd.of_le (by simp))
  have hV₂_le_U₂ : ∀ x : R3, ‖V₂ x‖ ^ 2 ≤
      ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2 := fun x => by
    dsimp only [V₂, φ_m]; unfold ksuPhi
    rw [norm_mul, mul_pow, norm_mul, mul_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have h1 : (2 : ℕ) * (-τ * (-1 * ksuLogR hm hma x + c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) =
        2 * τ * ksuLogR hm hma x - c₀ * ksuLogR hm hma x ^ 2 := by
      push_cast; field_simp [hτ_pos.ne']; ring
    have h2 : (2 : ℕ) * (τ * ksuLogR hm hma x) = 2 * τ * ksuLogR hm hma x := by push_cast; ring
    rw [h1, h2]; nlinarith [sq_nonneg (ksuLogR hm hma x)]
  have hV₂_L2_3L : ∫ x in boxSetND e3 (3 * L), ‖V₂ x‖ ^ 2 ≤ C₂ / τ ^ 2 := by
    have hi_e : IntegrableOn (fun x =>
        ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2) (boxSetND e3 (4 * L)) volume :=
      integrableOn_box3_R_ksu (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
          hU₂_cd.continuous).norm.pow 2)
    calc ∫ x in boxSetND e3 (3 * L), ‖V₂ x‖ ^ 2
        ≤ ∫ x in boxSetND e3 (3 * L),
            ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2 :=
          setIntegral_mono_on (integrableOn_box3_R_ksu (hV₂_cd.continuous.norm.pow 2))
            (hi_e.mono_set (boxSetND_e3_mono h34L)) (measurableSet_boxSetND e3 (3 * L))
            fun x _ => hV₂_le_U₂ x
      _ ≤ ∫ x in boxSetND e3 (4 * L),
            ‖((Real.exp (τ * ksuLogR hm hma x) : ℝ) : ℂ) * U₂ x‖ ^ 2 :=
          setIntegral_mono_set hi_e (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall (boxSetND_e3_mono h34L))
      _ ≤ C₂ / τ ^ 2 := hU₂_L2
  have hV₂_L2_2L : ∫ x in boxSetND e3 (2 * L), ‖V₂ x‖ ^ 2 ≤ C₂ := by
    calc ∫ x in boxSetND e3 (2 * L), ‖V₂ x‖ ^ 2
        ≤ ∫ x in boxSetND e3 (3 * L), ‖V₂ x‖ ^ 2 :=
          setIntegral_mono_set (integrableOn_box3_R_ksu (hV₂_cd.continuous.norm.pow 2))
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            (Filter.Eventually.of_forall (boxSetND_e3_mono h23L.le))
      _ ≤ C₂ / τ ^ 2 := hV₂_L2_3L
      _ ≤ C₂ := div_le_self hC₂_pos.le (by nlinarith)
  have hφ_g : ∀ x ∈ closedBox3 (3 * L), ∀ j : Fin 3, |dR3 j φ_m x| ≤ M_g := by
    intro x hx j
    have hd : dR3 j φ_m x = ksuPhiDeriv hm hma (-1) (c₀ / τ) x * dR3 j (ksuLogR hm hma) x := by
      dsimp only [φ_m]; unfold ksuPhi ksuPhiDeriv
      have ht_d := (contDiff_ksuLogR hm hma (n := 1)).differentiable one_ne_zero x
      rw [dR3_add (ht_d.const_mul (-1)) ((ht_d.fun_pow 2).const_mul (c₀ / τ / 2)) j,
        dR3_const_mul (-1) ht_d j, dR3_const_mul (c₀ / τ / 2) (ht_d.fun_pow 2) j,
        dR3_pow ht_d 2 j]
      simp only [Nat.cast_ofNat]; ring
    rw [hd, abs_mul]
    have h1 : |ksuPhiDeriv hm hma (-1) (c₀ / τ) x| ≤ 1 + c₀ * T_max := by
      unfold ksuPhiDeriv
      have htx := hT_le x hx
      have hdiv : c₀ / τ ≤ c₀ := div_le_self hc₀.le hτ_ge1
      calc |-1 + c₀ / τ * ksuLogR hm hma x|
          ≤ |-1| + |c₀ / τ * ksuLogR hm hma x| := abs_add_le _ _
        _ = 1 + (c₀ / τ) * |ksuLogR hm hma x| := by
            rw [abs_neg, abs_one, abs_mul, abs_of_pos (div_pos hc₀ hτ_pos)]
        _ ≤ 1 + c₀ * T_max := by gcongr
    exact mul_le_mul h1 (hMdt x hx j) (abs_nonneg _) (by positivity)
  have hφ_lap : ∀ x ∈ closedBox3 (3 * L), |∑ j : Fin 3, dR3_2 j j φ_m x| ≤ M_lap := by
    intro x hx
    have ht_cd : ContDiff ℝ 2 (ksuLogR hm hma) := contDiff_ksuLogR hm hma
    have hd2 : ∀ j : Fin 3, dR3_2 j j φ_m x =
        ksuPhiDeriv hm hma (-1) (c₀ / τ) x * dR3_2 j j (ksuLogR hm hma) x +
        (c₀ / τ) * dR3 j (ksuLogR hm hma) x ^ 2 := fun j => by
      rw [← dR3_dR3 (contDiff_ksuPhi hm hma (-1) (c₀ / τ)) j j x]
      have hfun : dR3 j φ_m =
          fun z => ksuPhiDeriv hm hma (-1) (c₀ / τ) z * dR3 j (ksuLogR hm hma) z :=
        funext fun z => by
          dsimp only [φ_m]; unfold ksuPhi ksuPhiDeriv
          have ht_d := (contDiff_ksuLogR hm hma (n := 1)).differentiable one_ne_zero z
          rw [dR3_add (ht_d.const_mul (-1)) ((ht_d.fun_pow 2).const_mul (c₀ / τ / 2)) j,
            dR3_const_mul (-1) ht_d j, dR3_const_mul (c₀ / τ / 2) (ht_d.fun_pow 2) j,
            dR3_pow ht_d 2 j]
          simp only [Nat.cast_ofNat]; ring
      rw [hfun]
      have hφ'_d := (contDiff_ksuPhiDeriv hm hma (-1) (c₀ / τ) (n := 1)).differentiable
        one_ne_zero x
      have hdt_d := (contDiff_dR3_ksu j ht_cd).differentiable one_ne_zero x
      rw [dR3_mul hφ'_d hdt_d j, dR3_dR3 ht_cd j j x]
      have hdφ' : dR3 j (ksuPhiDeriv hm hma (-1) (c₀ / τ)) x =
          (c₀ / τ) * dR3 j (ksuLogR hm hma) x := by
        unfold ksuPhiDeriv
        rw [dR3_add (differentiableAt_const _)
          ((ht_cd.differentiable (by norm_num) x).const_mul (c₀ / τ)) j,
          dR3_const, dR3_const_mul (c₀ / τ) (ht_cd.differentiable (by norm_num) x) j, zero_add]
      rw [hdφ']; ring
    simp_rw [hd2, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : |ksuPhiDeriv hm hma (-1) (c₀ / τ) x| ≤ 1 + c₀ * T_max := by
      unfold ksuPhiDeriv
      have htx := hT_le x hx
      have hdiv : c₀ / τ ≤ c₀ := div_le_self hc₀.le hτ_ge1
      calc |-1 + c₀ / τ * ksuLogR hm hma x|
          ≤ |-1| + |c₀ / τ * ksuLogR hm hma x| := abs_add_le _ _
        _ = 1 + (c₀ / τ) * |ksuLogR hm hma x| := by
            rw [abs_neg, abs_one, abs_mul, abs_of_pos (div_pos hc₀ hτ_pos)]
        _ ≤ 1 + c₀ * T_max := by gcongr
    have h2 : |∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x| ≤ Mlt_nn := by
      have hm' := hMlt x hx
      rw [Real.norm_of_nonneg (abs_nonneg _)] at hm'
      exact hm'.trans (le_max_left _ _)
    have h3 : ∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2 ≤ 3 * M_dt ^ 2 := by
      have hsum3 : (3 * M_dt ^ 2 : ℝ) = ∑ _j : Fin 3, M_dt ^ 2 := by
        simp [Finset.sum_const, Finset.card_univ]
      rw [hsum3]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hMdt x hx j) 2
    have hdiv : c₀ / τ ≤ c₀ := div_le_self hc₀.le hτ_ge1
    calc |ksuPhiDeriv hm hma (-1) (c₀ / τ) x * (∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x) +
            c₀ / τ * (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2)|
        ≤ |ksuPhiDeriv hm hma (-1) (c₀ / τ) x * (∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x)| +
            |c₀ / τ * (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2)| := abs_add_le _ _
      _ = |ksuPhiDeriv hm hma (-1) (c₀ / τ) x| * |∑ j : Fin 3, dR3_2 j j (ksuLogR hm hma) x| +
            (c₀ / τ) * (∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2) := by
          have hsn : 0 ≤ ∑ j : Fin 3, dR3 j (ksuLogR hm hma) x ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          rw [abs_mul, abs_mul, abs_of_pos (div_pos hc₀ hτ_pos), abs_of_nonneg hsn]
      _ ≤ (1 + c₀ * T_max) * Mlt_nn + c₀ * (3 * M_dt ^ 2) := by gcongr
      _ = M_lap := by dsimp only [M_lap]; ring
  have hReff_L2 : ∫ x in boxSetND e3 (3 * L),
      ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2 ≤
      2 + 2 * I_G₂ := by
    let u₂ : R3 → ℂ := fun y => ksuLead2 hm hma c s τ y + U₂ y
    have hpt : ∀ x ∈ boxSetND e3 (3 * L),
        ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2 ≤
          2 * Real.exp B_exp * ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2 + 2 * ‖G₂ x‖ ^ 2 := by
      intro x hx
      have hxC := boxSetND_subset_closedBox3 (3 * L) hx
      have hx0 : |x 0| < m := (mem_closedBox3_iff.mp hxC 0).trans_lt (by linarith)
      have hlap_add : laplacian u₂ x = laplacian (ksuLead2 hm hma c s τ) x + laplacian U₂ x :=
        laplacian_add_C (contDiff_ksuLead2 hm hma c s τ) (hU₂_cd.of_le (by simp)) x
      have hlead_eq : ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
          (-laplacian (ksuLead2 hm hma c s τ) x + q₂ x * ksuLead2 hm hma c s τ x) =
          ((Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) *
            Complex.exp (((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I) * G₂ x := by
        rw [laplacian_ksuLead2_eq hm hma hcs τ hx0]
        unfold ksuLead2 ksuZ
        dsimp only [φ_m, G₂, A₂]; unfold ksuPhi
        have hexp_eq : ((Real.exp (-τ * (-1 * ksuLogR hm hma x +
              c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) : ℝ) : ℂ) *
            Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma x : ℂ) -
              Complex.I * (ksuPsi hm hma c s x : ℂ))) =
            ((Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) : ℝ) : ℂ) *
              Complex.exp (((τ * ksuPsi hm hma c s x : ℝ) : ℂ) * Complex.I) := by
          rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; field_simp [hτ_pos.ne']; ring
        rw [← hexp_eq]; ring
      have hsplit : ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x) =
          ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian u₂ x + q₂ x * u₂ x) -
          ((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
            (-laplacian (ksuLead2 hm hma c s τ) x + q₂ x * ksuLead2 hm hma c s τ x) := by
        dsimp only [u₂]; rw [hlap_add]; ring
      have hlead_norm : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) *
          (-laplacian (ksuLead2 hm hma c s τ) x + q₂ x * ksuLead2 hm hma c s τ x)‖ ≤ ‖G₂ x‖ := by
        rw [hlead_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        have hle1 : Real.exp (-(c₀ / 2) * ksuLogR hm hma x ^ 2) ≤ 1 := by
          rw [Real.exp_le_one_iff]; nlinarith only [hc₀, sq_nonneg (ksuLogR hm hma x)]
        exact mul_le_of_le_one_left (norm_nonneg _) hle1
      have he_le : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ)‖ ^ 2 ≤ Real.exp B_exp := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        dsimp only [φ_m, B_exp]; unfold ksuPhi
        have h1 : (2 : ℕ) * (-τ * (-1 * ksuLogR hm hma x + c₀ / τ / 2 * ksuLogR hm hma x ^ 2)) =
            2 * τ * ksuLogR hm hma x - c₀ * ksuLogR hm hma x ^ 2 := by
          push_cast; field_simp [hτ_pos.ne']; ring
        rw [h1]
        have h2 : ksuLogR hm hma x ≤ T_max := (le_abs_self _).trans (hT_le x hxC)
        nlinarith only [h2, hτ_pos, hc₀, sq_nonneg (ksuLogR hm hma x), sq_nonneg T_max]
      have htri : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ≤
          ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian u₂ x + q₂ x * u₂ x)‖ + ‖G₂ x‖ := by
        rw [hsplit]; exact (norm_sub_le _ _).trans (add_le_add le_rfl hlead_norm)
      have hsq : ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2 ≤
          2 * ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian u₂ x + q₂ x * u₂ x)‖ ^ 2 +
          2 * ‖G₂ x‖ ^ 2 := by
        have hs := pow_le_pow_left₀ (norm_nonneg _) htri 2
        set aA := ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian u₂ x + q₂ x * u₂ x)‖
        set bB := ‖G₂ x‖
        nlinarith only [hs, sq_nonneg (aA - bB)]
      calc _ ≤ _ := hsq
        _ = 2 * ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ)‖ ^ 2 * ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2 +
            2 * ‖G₂ x‖ ^ 2 := by rw [norm_mul, mul_pow]; ring
        _ ≤ _ := by gcongr
    have hlapU_c : Continuous (laplacian U₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 U₂)]
      exact continuous_finsetSum_ksu _ fun j _ =>
        continuous_dirDeriv2 e3 j (hU₂_cd.of_le (by simp))
    have hlapu_c : Continuous (laplacian u₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 u₂)]
      exact continuous_finsetSum_ksu _ fun j _ =>
        continuous_dirDeriv2 e3 j ((contDiff_ksuLead2 hm hma c s τ).add (hU₂_cd.of_le (by simp)))
    have hu₂_c : Continuous u₂ :=
      (contDiff_ksuLead2 hm hma c s τ (n := 1)).continuous.add hU₂_cd.continuous
    have hi_l : IntegrableOn (fun x =>
        ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2)
        (boxSetND e3 (3 * L)) volume :=
      integrableOn_box3_R_ksu
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const (y := -τ)).mul
            (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous))).mul
          (hlapU_c.neg.add (hq₂.mul hU₂_cd.continuous))).norm.pow 2)
    have hi_res4 : IntegrableOn (fun x => ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2)
        (boxSetND e3 (4 * L)) volume :=
      integrableOn_box3_R_ksu ((hlapu_c.neg.add (hq₂.mul hu₂_c)).norm.pow 2)
    have hi_r1 : IntegrableOn (fun x => 2 * Real.exp B_exp * ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2)
        (boxSetND e3 (3 * L)) volume := (hi_res4.mono_set (boxSetND_e3_mono h34L)).const_mul _
    have hi_r2 : IntegrableOn (fun x => 2 * ‖G₂ x‖ ^ 2) (boxSetND e3 (3 * L)) volume :=
      (integrableOn_box3_R_ksu (hG₂_cont.norm.pow 2)).const_mul 2
    have hres_3L : ∫ x in boxSetND e3 (3 * L), ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2 ≤
        Real.exp (-B_exp) :=
      (setIntegral_mono_set hi_res4 (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall (boxSetND_e3_mono h34L))).trans
        (hU₂_res.trans (min_le_right _ _))
    calc ∫ x in boxSetND e3 (3 * L),
          ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2
        ≤ ∫ x in boxSetND e3 (3 * L),
            (2 * Real.exp B_exp * ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2 + 2 * ‖G₂ x‖ ^ 2) :=
          setIntegral_mono_on hi_l (hi_r1.add hi_r2) (measurableSet_boxSetND e3 (3 * L)) hpt
      _ = 2 * Real.exp B_exp * (∫ x in boxSetND e3 (3 * L), ‖-laplacian u₂ x + q₂ x * u₂ x‖ ^ 2) +
          2 * I_G₂ := by rw [integral_add hi_r1 hi_r2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * Real.exp B_exp * Real.exp (-B_exp) + 2 * I_G₂ := by gcongr
      _ = 2 + 2 * I_G₂ := by
          have hc : Real.exp B_exp * Real.exp (-B_exp) = 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          linarith
  have hgrad_bd : ∑ j : Fin 3, ∫ x in boxSetND e3 (2 * L), ‖dirDeriv e3 j V₂ x‖ ^ 2 ≤ C_grad := by
    have hc := hcacc hτ_ge1 (contDiff_ksuPhi hm hma (-1) (c₀ / τ)) hφ_g hφ_lap hq₂ hQ_le
      (hU₂_cd.of_le (by simp))
    have hterm1 : C_η * τ ^ 2 * (∫ x in boxSetND e3 (3 * L), ‖V₂ x‖ ^ 2) ≤ C_η * C₂ := by
      calc C_η * τ ^ 2 * (∫ x in boxSetND e3 (3 * L), ‖V₂ x‖ ^ 2)
          ≤ C_η * τ ^ 2 * (C₂ / τ ^ 2) := by gcongr
        _ = C_η * C₂ := by field_simp [hτ_pos.ne']
    calc ∑ j : Fin 3, ∫ x in boxSetND e3 (2 * L), ‖dirDeriv e3 j V₂ x‖ ^ 2
        ≤ C_η * τ ^ 2 * (∫ x in boxSetND e3 (3 * L), ‖V₂ x‖ ^ 2) +
            ∫ x in boxSetND e3 (3 * L),
              ‖((Real.exp (-τ * φ_m x) : ℝ) : ℂ) * (-laplacian U₂ x + q₂ x * U₂ x)‖ ^ 2 := hc
      _ ≤ C_η * C₂ + (2 + 2 * I_G₂) := add_le_add hterm1 hReff_L2
      _ = C_grad := rfl
  have hslice_V2 : ∀ (j : Fin 3) (s₀ : ℝ),
      ((j = 0 ∧ s₀ = -L / 2) ∨ (j = 1 ∧ (s₀ = L ∨ s₀ = -L)) ∨ (j = 2 ∧ (s₀ = L ∨ s₀ = -L))) →
      ∫ z in boxCube 2 (2 * L), ‖V₂ (boxPoint e3 j s₀ z)‖ ^ 2 ≤ B_slice := by
    intro j s₀ hjs
    have hs₀_le : |s₀| ≤ (2 * L) / 2 := by
      rcases hjs with ⟨_, rfl⟩ | ⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩
      · rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]; linarith
      · rw [abs_of_pos hL]; linarith
      · rw [abs_neg, abs_of_pos hL]; linarith
      · rw [abs_of_pos hL]; linarith
      · rw [abs_neg, abs_of_pos hL]; linarith
    have htr := slice_trace_L2_le_3D h2L j hs₀_le (hV₂_cd.of_le (by norm_num))
    have hgj : ∫ x in boxSetND e3 (2 * L), ‖dirDeriv e3 j V₂ x‖ ^ 2 ≤ C_grad := by
      calc _ ≤ ∑ k : Fin 3, ∫ x in boxSetND e3 (2 * L), ‖dirDeriv e3 k V₂ x‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun k : Fin 3 => ∫ x in boxSetND e3 (2 * L), ‖dirDeriv e3 k V₂ x‖ ^ 2)
              (fun k _ => setIntegral_nonneg (measurableSet_boxSetND e3 (2 * L))
                fun _ _ => sq_nonneg _)
              (Finset.mem_univ j)
        _ ≤ C_grad := hgrad_bd
    calc _ ≤ (2 / (2 * L)) * (∫ x in boxSetND e3 (2 * L), ‖V₂ x‖ ^ 2) +
            2 * (2 * L) * (∫ x in boxSetND e3 (2 * L), ‖dirDeriv e3 j V₂ x‖ ^ 2) := htr
      _ ≤ (2 / (2 * L)) * C₂ + 2 * (2 * L) * C_grad := by gcongr
      _ = B_slice := rfl
  exact wedge_face_dual_bound_of_slice hL hm hma hc₀ hτ_pos (le_max_right M_w 0) hBs_pos.le
    hU₂_cd.continuous hW_le hslice_V2

private lemma memLp_h1_coord_ks (L : ℝ) (u : H1Box3 L) (k : Fin 4) :
    MemLp (fun x => (u.1 x : EuclideanSpace ℝ (Fin 4)) k) 2 (μBox3 L) :=
  (Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) u.1)).ae_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) k).coeFn_compLp u.1)

private lemma h1ValNormSq_eq_int_ks (L : ℝ) (u : H1Box3 L) :
    h1ValNormSq L u = ∫ x in boxSetND e3 L, ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0) ^ 2 := by
  unfold h1ValNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
  rw [hx]; simp [valProjCLM, sq]

private lemma h1ValNormSq_h1MulSmooth_sqrt_le_ks {L C_max : ℝ} {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x) (hγle : ∀ x, γ x ≤ C_max) (v : H1Box3 L) :
    let hs : ContDiff ℝ 2 (fun x => Real.sqrt (γ x)) := by
      rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ.contDiffAt (hγpos z).ne'
    h1ValNormSq L (h1MulSmooth L hs v) ≤ C_max * h1ValNormSq L v := by
  intro hs
  rw [h1ValNormSq_eq_int_ks, h1ValNormSq_eq_int_ks, ← integral_const_mul]
  refine integral_mono_ae (memLp_h1_coord_ks L (h1MulSmooth L hs v) 0).integrable_sq
    ((memLp_h1_coord_ks L v 0).integrable_sq.const_mul C_max) ?_
  filter_upwards [h1MulSmooth_coeFn_ae L hs v] with x hx
  have h0 : ((h1MulSmooth L hs v).1 x : EuclideanSpace ℝ (Fin 4)) 0 =
      Real.sqrt (γ x) * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
    rw [hx]; simp [jet4Mul]
  rw [h0, mul_pow, Real.sq_sqrt (hγpos x).le]
  exact mul_le_mul_of_nonneg_right (hγle x) (sq_nonneg _)

private lemma e3_eq_single_ks (j : Fin 3) : e3 j = EuclideanSpace.single j (1 : ℝ) := by
  ext k; rw [e3_apply]
  change (if k = j then (1 : ℝ) else 0) = Pi.single (M := fun _ : Fin 3 => ℝ) j (1 : ℝ) k
  rw [Pi.single_apply]

private lemma gradVec_eq_fderiv_e3 (f : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradVec f x j = fderiv ℝ f x (e3 j) := by
  unfold gradVec; rw [e3_eq_single_ks]

private lemma gradVec_mul_ks {a b : R3 → ℝ} (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (x : R3) (j : Fin 3) :
    gradVec (fun z => a z * b z) x j = gradVec a x j * b x + a x * gradVec b x j := by
  rw [gradVec_eq_fderiv_e3, gradVec_eq_fderiv_e3, gradVec_eq_fderiv_e3]
  have h1 := (ha.differentiable one_ne_zero x).hasFDerivAt
  have h2 := (hb.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (a * b) x (e3 j) = _
  rw [(h1.mul h2).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

/-- **Wedge-Collar `H¹` Weak Integration by Parts for `φ * ∂_k(√γ)` (ZERO Collar on `{x 1 = -L/2}`
and `{x 2 = -L/2}`, ZERO `C³` Regularity Needed!):**
Mollifies `gradVec (√(wedgeReflect L γ)) · k` directly (preserving compact support away from the 4
collar faces) and multiplies by `φ` (preserving vanishing on `{x 1 = -L/2}` and `{x 2 = -L/2}`!). -/
private lemma h1_ibp_wedge_collar_ks {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hnd₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0)
    (hcol : HasWedgeCollar L δ γ)
    (u : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ) (hfive : VanishesFiveUnmeasuredFaces3D L φ)
    (k : Fin 3) :
    let s : R3 → ℝ := fun x => Real.sqrt (γ x)
    let η : R3 → ℝ := fun z => φ z * gradVec s z k
    ∫ x in boxSetND b3 L,
      ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec η x k +
        (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x) = 0 := by
  intro s η
  obtain ⟨hγw_cd, hγw_eq, _, _, hγw_bnd, hγw_supp⟩ :=
    wedge_doubled_box_lift hγ hbnd hnd₁ hnd₂ hcol
  have hγpos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
  have hγwpos : ∀ x, 0 < wedgeReflect L γ x := fun x => lt_of_lt_of_le hc_min (hγw_bnd x).1
  have hs_cd : ContDiff ℝ 2 s := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ.contDiffAt (hγpos z).ne'
  let s_w : R3 → ℝ := fun x => Real.sqrt (wedgeReflect L γ x)
  have hsw_cd : ContDiff ℝ 2 s_w := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγw_cd.contDiffAt (hγwpos z).ne'
  let g_k : R3 → ℝ := fun z => gradVec s_w z k
  have hgk_cd : ContDiff ℝ 1 g_k :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hsw_cd).2.2
  -- g_k vanishes outside wedgeSubBox L (L/2 - δ) (L - δ)
  have hgk_supp : ∀ z : R3, z ∉ wedgeSubBox L (L / 2 - δ) (L - δ) → g_k z = 0 := fun z hz => by
    have hopen : IsOpen (wedgeSubBox L (L / 2 - δ) (L - δ))ᶜ :=
      (isClosed_wedgeSubBox L _ _).isOpen_compl
    have hev : s_w =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      have h0 : wedgeReflect L γ w - 1 = 0 :=
        image_eq_zero_of_notMem_tsupport (f := fun p => wedgeReflect L γ p - 1)
          fun hm => hw (hγw_supp hm)
      dsimp only [s_w]; rw [show wedgeReflect L γ w = 1 by linarith, Real.sqrt_one]
    dsimp only [g_k]; unfold gradVec; rw [hev.fderiv_eq]; simp
  -- On open boxSetND b3 L, s_w =ᶠ[𝓝 x] s, so η_w agrees with η and gradVec η_w = gradVec η!
  let η_w : R3 → ℝ := fun z => φ z * g_k z
  have hηw_c1 : ContDiff ℝ 1 η_w := (hφ.of_le (by norm_num)).mul hgk_cd
  have hη_c1 : ContDiff ℝ 1 η := (hφ.of_le (by norm_num)).mul
    ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
      (contDiff_succ_iff_fderiv.mp hs_cd).2.2)
  have hη_eq_open : ∀ x ∈ boxSetND b3 L, η x = η_w x ∧ gradVec η x k = gradVec η_w x k := by
    intro x hx
    have hopen_q : IsOpen {z : R3 | -L / 2 < z 1 ∧ -L / 2 < z 2} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hxq : x ∈ {z : R3 | -L / 2 < z 1 ∧ -L / 2 < z 2} :=
      ⟨(mem_boxSetND_e3_iff.mp hx 1).1, (mem_boxSetND_e3_iff.mp hx 2).1⟩
    have hev_s : s_w =ᶠ[𝓝 x] s := by
      filter_upwards [hopen_q.mem_nhds hxq] with z hz
      dsimp only [s_w, s]; rw [hγw_eq z hz.1.le hz.2.le]
    have hev_g : g_k =ᶠ[𝓝 x] fun z => gradVec s z k := by
      filter_upwards [hev_s.eventuallyEq_nhds] with z hz
      dsimp only [g_k]; unfold gradVec; rw [hz.fderiv_eq]
    have hev_η : η_w =ᶠ[𝓝 x] η := by
      filter_upwards [hev_g] with z hz
      dsimp only [η_w, η]; rw [hz]
    refine ⟨hev_η.eq_of_nhds.symm, ?_⟩
    unfold gradVec; rw [hev_η.fderiv_eq]
  -- Reduce target to ⟪u.1, ibpTestLp L η_w hηw_c1 k⟫ = 0
  have htarget_eq : (∫ x in boxSetND b3 L,
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec η x k +
          (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x)) =
      ⟪u.1, ibpTestLp L η_w hηw_c1 k⟫ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L),
      (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hηw_c1 k)).coeFn_toLp] with x hx h3
    obtain ⟨he1, he2⟩ := hη_eq_open x hx
    rw [he1, he2]
    change _ = ⟪u.1 x, (memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec hηw_c1 k)).toLp (ibpTestVec η_w k) x⟫
    rw [h3, EuclideanSpace.inner_eq_star_dotProduct]
    have h1_4 : (1 : Fin 4) = Fin.succ 0 := rfl
    have h2_4 : (2 : Fin 4) = Fin.succ 1 := rfl
    have h3_4 : (3 : Fin 4) = Fin.succ 2 := rfl
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp,
      h1_4, h2_4, h3_4]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [Fin.succ] <;> ring
  rw [htarget_eq]
  by_contra hne
  set I : ℝ := |⟪u.1, ibpTestLp L η_w hηw_c1 k⟫|
  have hI : 0 < I := abs_pos.mpr hne
  set vol : ℝ := Real.sqrt (L ^ 3)
  have hvol_pos : 0 < vol := Real.sqrt_pos.mpr (pow_pos hL 3)
  -- Compact support of g_k inside closedBox3 (4 * L)
  have hsub_4L : wedgeSubBox L (L / 2 - δ) (L - δ) ⊆ closedBox3 (4 * L) := by
    intro z hz
    rw [mem_closedBox3_iff]; intro j
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact hz.1.trans (by linarith)
    · have h1 := abs_le.mp hz.2.1; exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
    · have h2 := abs_le.mp hz.2.2; exact abs_le.mpr ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hgk_cs : HasCompactSupport g_k :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox3 (4 * L)) fun z hz =>
      hsub_4L (by by_contra hnot; exact hz (hgk_supp z hnot))
  have hdgk_cs : HasCompactSupport (fun z => gradVec g_k z k) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBox3 (4 * L)) fun z hz =>
      hsub_4L (by
        by_contra hnot
        have hopen : IsOpen (wedgeSubBox L (L / 2 - δ) (L - δ))ᶜ :=
          (isClosed_wedgeSubBox L _ _).isOpen_compl
        have hev : g_k =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (hopen.mem_nhds hnot) fun w hw => hgk_supp w hw
        apply hz; change gradVec g_k z k = 0; unfold gradVec; rw [hev.fderiv_eq]; simp)
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn
    hgk_cd.continuous.continuousOn
  have hgk_bd : ∀ z : R3, |g_k z| ≤ max Cg 0 := fun z => by
    by_cases hz : z ∈ closedBox3 (4 * L)
    · exact (hCg z hz).trans (le_max_left _ _)
    · rw [hgk_supp z fun hm => hz (hsub_4L hm), abs_zero]; exact le_max_right _ _
  obtain ⟨M1, hM1⟩ := (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn
    (hgk_cd.continuous_fderiv one_ne_zero).continuousOn
  have hfgk_bd : ∀ z : R3, ‖fderiv ℝ g_k z‖ ≤ max M1 0 := fun z => by
    by_cases hz : z ∈ closedBox3 (4 * L)
    · exact (hM1 z hz).trans (le_max_left _ _)
    · have hnot : z ∉ wedgeSubBox L (L / 2 - δ) (L - δ) := fun hm => hz (hsub_4L hm)
      have hev : g_k =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem ((isClosed_wedgeSubBox L _ _).isOpen_compl.mem_nhds hnot)
          fun w hw => hgk_supp w hw
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]; exact le_max_right _ _
  obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    hφ.continuous.continuousOn
  obtain ⟨Mdφ, hMdφ⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn
    (continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) k).continuousOn
  set C_φ : ℝ := max (max Mφ 0) (max Mdφ 0) + 1
  have hCφ_pos : 0 < C_φ := by positivity
  set ε : ℝ := I / (8 * C_φ * (‖u.1‖ + 1) * vol)
  have hε_pos : 0 < ε := by positivity
  obtain ⟨r₁, hr₁, huc₁⟩ := Metric.uniformContinuous_iff.mp
    (hgk_cs.uniformContinuous_of_continuous hgk_cd.continuous) ε hε_pos
  obtain ⟨r₂, hr₂, huc₂⟩ := Metric.uniformContinuous_iff.mp
    (hdgk_cs.uniformContinuous_of_continuous (continuous_gradVec_coord_h1 hgk_cd k)) ε hε_pos
  set h : ℝ := min (min r₁ r₂) δ / (2 * Real.sqrt 3)
  have hh_pos : 0 < h := by
    have : 0 < min (min r₁ r₂) δ := lt_min (lt_min hr₁ hr₂) hδ
    positivity
  have h3h_lt_δ : Real.sqrt 3 * h < δ := by
    have h1 : h ≤ δ / (2 * Real.sqrt 3) :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1 hs3.le
    have hrew : Real.sqrt 3 * (δ / (2 * Real.sqrt 3)) = δ / 2 := by field_simp [hs3.ne']
    linarith
  have h3h_lt_r1 : Real.sqrt 3 * h < r₁ := by
    have h1 : h ≤ r₁ / (2 * Real.sqrt 3) :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1 hs3.le
    have hrew : Real.sqrt 3 * (r₁ / (2 * Real.sqrt 3)) = r₁ / 2 := by field_simp [hs3.ne']
    linarith
  have h3h_lt_r2 : Real.sqrt 3 * h < r₂ := by
    have h1 : h ≤ r₂ / (2 * Real.sqrt 3) :=
      div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (by positivity)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left h1 hs3.le
    have hrew : Real.sqrt 3 * (r₂ / (2 * Real.sqrt 3)) = r₂ / 2 := by field_simp [hs3.ne']
    linarith
  let g_kh : R3 → ℝ := mollify3D h g_k
  have hgkh_c2 : ContDiff ℝ 2 g_kh :=
    (RoughCalderonUnrestricted3D.contDiff_mollify3D_two hh_pos (le_max_right Cg 0)
      hgk_cd.continuous.aestronglyMeasurable hgk_bd).1
  let η_h : R3 → ℝ := fun z => φ z * g_kh z
  have hηh_c2 : ContDiff ℝ 2 η_h := hφ.mul hgkh_c2
  have hgkh_zero_face : ∀ (j : Fin 3) (s' : ℝ) (y : Fin 2 → ℝ),
      ((j = 0 ∧ |s'| = L / 2) ∨ (j = 1 ∧ s' = L / 2) ∨ (j = 2 ∧ s' = L / 2)) →
      g_kh (boxPoint b3 j s' y) = 0 := by
    intro j s' y hjs
    dsimp only [g_kh]; unfold mollify3D
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun z => ?_)
    change polyMollifier3D h z * g_k (boxPoint b3 j s' y - z) = 0
    by_cases hz : Real.sqrt 3 * h < ‖z‖
    · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul]
    · push Not at hz
      have hzj : |z j| ≤ Real.sqrt 3 * h := (PiLp.norm_apply_le z j).trans hz
      have hnot : boxPoint b3 j s' y - z ∉ wedgeSubBox L (L / 2 - δ) (L - δ) := by
        intro hm
        rcases hjs with ⟨rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have h0 := hm.1
          rw [PiLp.sub_apply, boxPoint_e3_apply_same] at h0
          have htri := abs_sub_abs_le_abs_sub s' (z 0)
          linarith
        · have h1 := (abs_le.mp hm.2.1).2
          rw [PiLp.sub_apply, boxPoint_e3_apply_same] at h1
          have hz1 := (abs_le.mp hzj).2; linarith
        · have h2 := (abs_le.mp hm.2.2).2
          rw [PiLp.sub_apply, boxPoint_e3_apply_same] at h2
          have hz2 := (abs_le.mp hzj).2; linarith
      rw [hgk_supp _ hnot, mul_zero]
  have hηh_bdry : VanishesBoxBdryR L η_h := fun j y hy => by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩
      · dsimp only [η_h]
        rw [hgkh_zero_face 0 (L / 2) y (Or.inl ⟨rfl, abs_of_pos (half_pos hL)⟩), mul_zero]
      · dsimp only [η_h]
        rw [hgkh_zero_face 0 (-L / 2) y
          (Or.inl ⟨rfl, by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]⟩), mul_zero]
    · refine ⟨?_, ?_⟩
      · dsimp only [η_h]
        rw [hgkh_zero_face 1 (L / 2) y (Or.inr (Or.inl ⟨rfl, rfl⟩)), mul_zero]
      · dsimp only [η_h]
        rw [(hfive.2.1 y fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))).2, zero_mul]
    · refine ⟨?_, ?_⟩
      · dsimp only [η_h]
        rw [hgkh_zero_face 2 (L / 2) y (Or.inr (Or.inr ⟨rfl, rfl⟩)), mul_zero]
      · dsimp only [η_h]
        rw [(hfive.2.2 y fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))).2, zero_mul]
  have hηh_zero : ⟪u.1, ibpTestLp L η_h (hηh_c2.of_le (by norm_num)) k⟫ = 0 :=
    u.2 η_h hηh_c2 hηh_bdry k
  -- Uniform approximation |g_kh - g_k| ≤ ε and |∂_k g_kh - ∂_k g_k| ≤ ε
  have hgk_approx : ∀ x : R3, |g_kh x - g_k x| ≤ ε := fun x => by
    have hphi := integrable_polyMollifier3D hh_pos
    have h1 := integral_polyMollifier3D_eq_one hh_pos
    have hsub_eq : g_kh x - g_k x = ∫ z : R3, polyMollifier3D h z * (g_k (x - z) - g_k x) := by
      dsimp only [g_kh]; unfold mollify3D
      have hconst : g_k x = ∫ z : R3, polyMollifier3D h z * g_k x := by
        rw [integral_mul_const, h1, one_mul]
      conv_lhs => rhs; rw [hconst]
      have hi1 : Integrable (fun z : R3 => polyMollifier3D h z * g_k (x - z)) volume := by
        refine (hphi.mul_const (max Cg 0)).mono'
          (hphi.aestronglyMeasurable.mul
            (hgk_cd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
            exact mul_le_mul_of_nonneg_left (hgk_bd _) (polyMollifier3D_nonneg hh_pos z))
      rw [← integral_sub hi1 (hphi.mul_const (g_k x))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    rw [hsub_eq]
    calc |∫ z : R3, polyMollifier3D h z * (g_k (x - z) - g_k x)|
        ≤ ∫ z : R3, |polyMollifier3D h z * (g_k (x - z) - g_k x)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : R3, polyMollifier3D h z * ε := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hphi.mul_const ε) (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
          by_cases hz : Real.sqrt 3 * h < ‖z‖
          · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul, zero_mul]
          · push Not at hz
            have hdist : dist (x - z) x < r₁ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (huc₁ hdist).le)
              (polyMollifier3D_nonneg hh_pos z)
      _ = ε := by rw [integral_mul_const, h1, one_mul]
  have hdgk_approx : ∀ x : R3, |gradVec g_kh x k - gradVec g_k x k| ≤ ε := fun x => by
    have hcomm : gradVec g_kh x k = mollify3D h (fun z => gradVec g_k z k) x := by
      rw [gradVec_eq_fderiv_e3]
      have hc := RoughCalderonUnrestricted3D.fderiv_mollify3D_comm_C1 hh_pos (le_max_right Cg 0)
        (le_max_right M1 0) hgk_cd hgk_bd hfgk_bd k x
      rw [hc]; unfold mollify3D; congr 1; ext z; dsimp only; rw [gradVec_eq_fderiv_e3]
    rw [hcomm]
    have hphi := integrable_polyMollifier3D hh_pos
    have h1 := integral_polyMollifier3D_eq_one hh_pos
    have hgd_bd : ∀ z : R3, |gradVec g_k z k| ≤ max M1 0 := fun z => by
      rw [gradVec_eq_fderiv_e3]
      have h1' := ContinuousLinearMap.le_opNorm (fderiv ℝ g_k z) (e3 k)
      rw [e3.orthonormal.1 k, mul_one, Real.norm_eq_abs] at h1'
      exact h1'.trans (hfgk_bd z)
    have hsub_eq : mollify3D h (fun z => gradVec g_k z k) x - gradVec g_k x k =
        ∫ z : R3, polyMollifier3D h z * (gradVec g_k (x - z) k - gradVec g_k x k) := by
      unfold mollify3D
      have hconst : gradVec g_k x k = ∫ z : R3, polyMollifier3D h z * gradVec g_k x k := by
        rw [integral_mul_const, h1, one_mul]
      conv_lhs => rhs; rw [hconst]
      have hi1 : Integrable (fun z : R3 => polyMollifier3D h z * gradVec g_k (x - z) k) volume := by
        refine (hphi.mul_const (max M1 0)).mono'
          (hphi.aestronglyMeasurable.mul
            ((continuous_gradVec_coord_h1 hgk_cd k).comp
              (continuous_const.sub continuous_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
            exact mul_le_mul_of_nonneg_left (hgd_bd _) (polyMollifier3D_nonneg hh_pos z))
      rw [← integral_sub hi1 (hphi.mul_const (gradVec g_k x k))]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by ring)
    rw [hsub_eq]
    calc |∫ z : R3, polyMollifier3D h z * (gradVec g_k (x - z) k - gradVec g_k x k)|
        ≤ ∫ z : R3, |polyMollifier3D h z * (gradVec g_k (x - z) k - gradVec g_k x k)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ z : R3, polyMollifier3D h z * ε := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (hphi.mul_const ε) (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          rw [abs_mul, abs_of_nonneg (polyMollifier3D_nonneg hh_pos z)]
          by_cases hz : Real.sqrt 3 * h < ‖z‖
          · rw [polyMollifier3D_eq_zero_of_norm_gt hh_pos hz, zero_mul, zero_mul]
          · push Not at hz
            have hdist : dist (x - z) x < r₂ := by
              rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
            exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using (huc₂ hdist).le)
              (polyMollifier3D_nonneg hh_pos z)
      _ = ε := by rw [integral_mul_const, h1, one_mul]
  -- Bound ‖ibpTestLp η_w - ibpTestLp η_h‖ ≤ 4 C_φ ε vol → contradiction!
  set diffLp : H1Ambient L :=
    ibpTestLp L η_w hηw_c1 k - ibpTestLp L η_h (hηh_c2.of_le (by norm_num)) k
  have hvol_eq : (μBox3 L Set.univ).toReal = L ^ 3 := by
    rw [Measure.restrict_apply_univ]
    have hmp := measurePreserving_boxCoordEquiv b3
    have hpre : volume (boxSetND b3 L) = volume (boxCube 3 L) := by
      rw [← preimage_boxCoordEquiv_boxSetND b3 L]
      exact (hmp.measure_preimage (measurableSet_boxSetND b3 L).nullMeasurableSet).symm
    rw [hpre, volume_boxCube 3 hL.le, ENNReal.toReal_ofReal (by positivity)]
  have hnorm_diff_sq : ‖diffLp‖ ^ 2 ≤ (4 * C_φ * ε * vol) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    have hpt : ∀ᵐ x ∂(μBox3 L), ⟪diffLp x, diffLp x⟫ ≤ (4 * C_φ * ε) ^ 2 := by
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L),
        Lp.coeFn_sub (ibpTestLp L η_w hηw_c1 k)
          (ibpTestLp L η_h (hηh_c2.of_le (by norm_num)) k),
        (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hηw_c1 k)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_ibpTestVec (hηh_c2.of_le (by norm_num)) k)).coeFn_toLp]
        with x hx hsub h1 h2
      have hxC := boxSetND_subset_closedBox3 L hx
      have hφ_x : |φ x| ≤ C_φ := by
        have h' := hMφ x hxC; rw [Real.norm_eq_abs] at h'
        have := le_max_left Mφ 0; have := le_max_left (max Mφ 0) (max Mdφ 0)
        dsimp only [C_φ]; linarith
      have hdφ_x : |gradVec φ x k| ≤ C_φ := by
        have h' := hMdφ x hxC; rw [Real.norm_eq_abs] at h'
        have := le_max_left Mdφ 0; have := le_max_right (max Mφ 0) (max Mdφ 0)
        dsimp only [C_φ]; linarith
      have hv_diff : |η_w x - η_h x| ≤ C_φ * ε := by
        dsimp only [η_w, η_h]
        have h1' : φ x * g_k x - φ x * g_kh x = φ x * (g_k x - g_kh x) := by ring
        rw [h1', abs_mul, abs_sub_comm]
        exact mul_le_mul hφ_x (hgk_approx x) (abs_nonneg _) hCφ_pos.le
      have hgv_diff : |gradVec η_w x k - gradVec η_h x k| ≤ 2 * C_φ * ε := by
        have hgm1 := gradVec_mul_ks (hφ.of_le (by norm_num)) hgk_cd x k
        have hgm2 := gradVec_mul_ks (hφ.of_le (by norm_num)) (hgkh_c2.of_le (by norm_num)) x k
        dsimp only [η_w, η_h] at hgm1 hgm2 ⊢
        rw [hgm1, hgm2]
        have hsp : (gradVec φ x k * g_k x + φ x * gradVec g_k x k) -
            (gradVec φ x k * g_kh x + φ x * gradVec g_kh x k) =
            gradVec φ x k * (g_k x - g_kh x) + φ x * (gradVec g_k x k - gradVec g_kh x k) := by
          ring
        rw [hsp]
        calc |gradVec φ x k * (g_k x - g_kh x) + φ x * (gradVec g_k x k - gradVec g_kh x k)|
            ≤ |gradVec φ x k * (g_k x - g_kh x)| + |φ x * (gradVec g_k x k - gradVec g_kh x k)| :=
              abs_add_le _ _
          _ = |gradVec φ x k| * |g_kh x - g_k x| +
                |φ x| * |gradVec g_kh x k - gradVec g_k x k| := by
              rw [abs_mul, abs_mul, abs_sub_comm (g_k x), abs_sub_comm (gradVec g_k x k)]
          _ ≤ C_φ * ε + C_φ * ε := add_le_add
              (mul_le_mul hdφ_x (hgk_approx x) (abs_nonneg _) hCφ_pos.le)
              (mul_le_mul hφ_x (hdgk_approx x) (abs_nonneg _) hCφ_pos.le)
          _ = 2 * C_φ * ε := by ring
      have hdx : diffLp x = ibpTestVec η_w k x - ibpTestVec η_h k x := by
        dsimp only [diffLp]; rw [hsub, Pi.sub_apply]
        change (memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hηw_c1 k)).toLp _ x -
          (memLp_two_μBox3_of_continuous L
            (continuous_ibpTestVec (hηh_c2.of_le (by norm_num)) k)).toLp _ x = _
        rw [h1, h2]
      rw [hdx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h1_4 : (1 : Fin 4) = Fin.succ 0 := rfl
      have h2_4 : (2 : Fin 4) = Fin.succ 1 := rfl
      have h3_4 : (3 : Fin 4) = Fin.succ 2 := rfl
      have hs0 : (η_w x - η_h x) ^ 2 ≤ (C_φ * ε) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv_diff 2
      have hs1 : (gradVec η_w x k - gradVec η_h x k) ^ 2 ≤ (2 * C_φ * ε) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hgv_diff 2
      simp only [ibpTestVec, WithLp.ofLp_sub, Pi.sub_apply,
        Real.norm_eq_abs, sq_abs, h1_4, h2_4, h3_4]
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
        simp [Fin.succ] at hs1 ⊢ <;> nlinarith only [hs0, hs1, sq_nonneg (C_φ * ε)]
    have hle := integral_mono_ae (MeasureTheory.L2.integrable_inner diffLp diffLp)
      (integrable_const ((4 * C_φ * ε) ^ 2)) hpt
    rw [integral_const, smul_eq_mul, Measure.real_def, hvol_eq] at hle
    have hrhs : L ^ 3 * (4 * C_φ * ε) ^ 2 = (4 * C_φ * ε * vol) ^ 2 := by
      dsimp only [vol]; rw [mul_pow (4 * C_φ * ε), Real.sq_sqrt (pow_nonneg hL.le 3)]; ring
    linarith
  have hnorm_diff : ‖diffLp‖ ≤ 4 * C_φ * ε * vol := by
    nlinarith [norm_nonneg diffLp, mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * C_φ * ε) hvol_pos.le]
  have hI_le : I ≤ ‖u.1‖ * (4 * C_φ * ε * vol) := by
    dsimp only [I]
    have hsub : ⟪u.1, ibpTestLp L η_w hηw_c1 k⟫ = ⟪u.1, diffLp⟫ := by
      dsimp only [diffLp]; rw [inner_sub_right, hηh_zero, sub_zero]
    rw [hsub]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hnorm_diff (norm_nonneg u.1))
  have hlt : ‖u.1‖ * (4 * C_φ * ε * vol) < I := by
    have h1 : ‖u.1‖ * (4 * C_φ * ε * vol) ≤ (‖u.1‖ + 1) * (4 * C_φ * ε * vol) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : (‖u.1‖ + 1) * (4 * C_φ * ε * vol) = I / 2 := by
      dsimp only [ε]
      field_simp [(by positivity : ‖u.1‖ + 1 ≠ 0), hvol_pos.ne', hCφ_pos.ne']; ring
    linarith
  linarith

/-- **Weak `H¹` Liouville Pairing Identity under Wedge Collar (ZERO Collar on `{x 1 = -L/2}` and
`{x 2 = -L/2}`!):**
For ANY `C²` conductivity `γ` with `0 < c_min ≤ γ ≤ C_max`, `∂₁ γ = 0` on `{x 1 = -L/2}`,
`∂₂ γ = 0` on `{x 2 = -L/2}`, and `HasWedgeCollar L δ γ` (`0 < δ < L / 2`), and ANY `φ ∈ C²`
satisfying `VanishesFiveUnmeasuredFaces3D L φ`, the weak `H¹` Dirichlet lift `U` and its Liouville
transform `u = √γ U` satisfy
`∫_{Q_L} (∇u · ∇φ + q_γ u φ) = weakAnisoDtNPairing γ g φ`! -/
theorem weak_liouville_pairing_H1_wedge_collar {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hnd₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0)
    (hcol : HasWedgeCollar L δ γ)
    (g : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hfive : VanishesFiveUnmeasuredFaces3D L φ) :
    let hγpos : ∀ x, 0 < γ x := fun x => lt_of_lt_of_le hc_min (hbnd x).1
    let s : R3 → ℝ := fun x => Real.sqrt (γ x)
    let hs : ContDiff ℝ 2 s := by
      rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ.contDiffAt (hγpos z).ne'
    let U := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) g
    let u := h1MulSmooth L hs U
    (∫ x in boxSetND b3 L,
        ∑ k : Fin 3, (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) +
      (∫ x in boxSetND b3 L,
        liouvillePotentialR γ x * (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) =
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ.continuous)
        (isAnisoElliptic_isoMat3 hbnd) g (embH1 L hL φ (hφ.of_le (by norm_num))) := by
  intro hγpos s hs U u
  have hspos : ∀ x, 0 < s x := fun x => Real.sqrt_pos.mpr (hγpos x)
  have hs1 : ContDiff ℝ 1 s := hs.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  let ψ : R3 → ℝ := fun x => (s x)⁻¹ * φ x
  have hsinv : ContDiff ℝ 2 (fun x => (s x)⁻¹) := by
    rw [contDiff_iff_contDiffAt]; intro z
    exact (contDiffAt_inv ℝ (hspos z).ne').comp z hs.contDiffAt
  have hψ : ContDiff ℝ 2 ψ := hsinv.mul hφ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hψφ_bdry : VanishesBoxBdryR L (fun x => ψ x - φ x) := fun j y hy => by
    have h4face : ∀ (s' : ℝ),
        ((j = 0 ∧ |s'| = L / 2) ∨ (j = 1 ∧ s' = L / 2) ∨ (j = 2 ∧ s' = L / 2)) →
        ψ (boxPoint b3 j s' y) - φ (boxPoint b3 j s' y) = 0 := fun s' hjs => by
      have hge1 : -L / 2 ≤ boxPoint b3 j s' y 1 := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · rw [show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl, boxPoint_e3_apply_succAbove]
          exact (hy 0 (Set.mem_univ _)).1.le
        · rw [boxPoint_e3_apply_same]
          rcases hjs with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
          · simp at h
          · linarith
          · simp at h
        · rw [show (1 : Fin 3) = (2 : Fin 3).succAbove 1 from rfl, boxPoint_e3_apply_succAbove]
          exact (hy 1 (Set.mem_univ _)).1.le
      have hge2 : -L / 2 ≤ boxPoint b3 j s' y 2 := by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · rw [show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl, boxPoint_e3_apply_succAbove]
          exact (hy 1 (Set.mem_univ _)).1.le
        · rw [show (2 : Fin 3) = (1 : Fin 3).succAbove 1 from rfl, boxPoint_e3_apply_succAbove]
          exact (hy 1 (Set.mem_univ _)).1.le
        · rw [boxPoint_e3_apply_same]
          rcases hjs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
          · simp at h
          · simp at h
          · linarith
      have hγ1 : γ (boxPoint b3 j s' y) = 1 := by
        refine hcol _ hge1 hge2 ?_
        rcases hjs with ⟨rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; rw [boxPoint_e3_apply_same, hab]; linarith
        · right; left; rw [boxPoint_e3_apply_same]; linarith
        · right; right; rw [boxPoint_e3_apply_same]; linarith
      dsimp only [ψ, s]; rw [hγ1, Real.sqrt_one, inv_one, one_mul, sub_self]
    have hy_icc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) :=
      fun i => Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · exact ⟨h4face (L / 2) (Or.inl ⟨rfl, abs_of_pos (half_pos hL)⟩),
        h4face (-L / 2) (Or.inl ⟨rfl, by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]⟩)⟩
    · refine ⟨h4face (L / 2) (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
      dsimp only [ψ]; rw [(hfive.2.1 y hy_icc).2]; ring
    · refine ⟨h4face (L / 2) (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
      dsimp only [ψ]; rw [(hfive.2.2 y hy_icc).2]; ring
  have hψφ_H10 : embH1 L hL ψ hψ1 - embH1 L hL φ hφ1 ∈ H10Box3 L hL := by
    rw [← embH1_sub hL hψ1 hφ1]
    exact embH1_mem_H10Box3 hL (hψ.sub hφ) hψφ_bdry
  have hdtn_eq : weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) g (embH1 L hL φ hφ1) =
      h1AnisoBilin L (isoMat3 γ) U (embH1 L hL ψ hψ1) := by
    unfold weakAnisoDtNPairing
    have h0 := weakAnisoDirichletLift_harmonic hL hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd) g _ hψφ_H10
    rw [h1AnisoBilin_sub_right hc_min (continuous_isoMat3 hγ.continuous)
      (isAnisoElliptic_isoMat3 hbnd)] at h0
    linarith
  have hbilin_eq : h1AnisoBilin L (isoMat3 γ) U (embH1 L hL ψ hψ1) =
      ∫ x in boxSetND b3 L, ∑ k : Fin 3,
        γ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec ψ x k := by
    unfold h1AnisoBilin
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hψ1)).coeFn_toLp] with x hx
    change dotProduct (fun i : Fin 3 => (U.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
      ((isoMat3 γ x).mulVec (fun j : Fin 3 =>
        ((memLp_two_μBox3_of_continuous L (continuous_jet4 hψ1)).toLp (jet4 ψ) x) j.succ)) = _
    rw [hx]
    simp only [dotProduct, Matrix.mulVec, isoMat3, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, jet4, WithLp.ofLp_toLp, Fin.cases_succ]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hgrad_ψ : ∀ (x : R3) (k : Fin 3),
      gradVec ψ x k = (s x)⁻¹ * gradVec φ x k - (s x)⁻¹ ^ 2 * gradVec s x k * φ x := fun x k => by
    have hd_inv : gradVec (fun z => (s z)⁻¹) x k = -(s x)⁻¹ ^ 2 * gradVec s x k := by
      unfold gradVec
      have h1 := (hs1.differentiable one_ne_zero x).hasFDerivAt
      have h2 := (hasDerivAt_inv (hspos x).ne').comp_hasFDerivAt x h1
      change fderiv ℝ ((fun y => y⁻¹) ∘ s) x (EuclideanSpace.single k 1) = _
      rw [h2.fderiv, smul_apply, smul_eq_mul]; ring
    have hmul := gradVec_mul_ks (hsinv.of_le (by norm_num)) hφ1 x k
    rw [hd_inv] at hmul; dsimp only [ψ]; linarith
  have hibp_k : ∀ k : Fin 3,
      ∫ x in boxSetND b3 L,
        ((U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * (φ x * gradVec s x k) +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k)) =
      -(∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k) := by
    intro k
    have hdsk : ContDiff ℝ 1 (fun z => gradVec s z k) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
        (contDiff_succ_iff_fderiv.mp hs).2.2
    let η : R3 → ℝ := fun z => φ z * gradVec s z k
    have hη_c1 : ContDiff ℝ 1 η := hφ1.mul hdsk
    have h0 := h1_ibp_wedge_collar_ks hL hδ hδL hc_min hγ hbnd hnd₁ hnd₂ hcol U hφ hfive k
    have hi1 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x) (boxSetND b3 L) volume :=
      (memLp_h1_coord_ks L U k.succ).integrable_mul
        (memLp_two_μBox3_of_continuous L hη_c1.continuous)
    have hi2 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))
        (boxSetND b3 L) volume :=
      (memLp_h1_coord_ks L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        ((continuous_gradVec_coord_h1 hφ1 k).mul hdsk.continuous))
    have hi12 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))
        (boxSetND b3 L) volume := hi1.add hi2
    have hi3 : IntegrableOn
        (fun x => (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
          (φ x * gradVec (fun z => gradVec s z k) x k)) (boxSetND b3 L) volume :=
      (memLp_h1_coord_ks L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        (hφ.continuous.mul (continuous_gradVec_coord_h1 hdsk k)))
    have hsplit : ∫ x in boxSetND b3 L,
        ((U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec η x k +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x) =
        (∫ x in boxSetND b3 L,
          ((U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * η x +
            (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))) +
        (∫ x in boxSetND b3 L,
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            (φ x * gradVec (fun z => gradVec s z k) x k)) := by
      rw [← integral_add hi12 hi3]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
      have hgm := gradVec_mul_ks hφ1 hdsk x k
      dsimp only [η] at hgm ⊢; rw [hgm]; ring
    dsimp only at h0; rw [hsplit] at h0
    have hrhs_eq : ∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (φ x * gradVec (fun z => gradVec s z k) x k) =
        ∫ x in boxSetND b3 L,
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun _ _ => by ring
    rw [hrhs_eq] at h0; linarith
  rw [hdtn_eq, hbilin_eq]
  have hint_u_grad : IntegrableOn (fun x => ∑ k : Fin 3,
      (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ => (memLp_h1_coord_ks L u k.succ).integrable_mul
      (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hφ1 k))
  have hint_U_bilin : IntegrableOn (fun x => ∑ k : Fin 3,
      γ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec ψ x k) (boxSetND b3 L) volume :=
    integrable_finsetSum _ fun k _ =>
      ((memLp_h1_coord_ks L U k.succ).integrable_mul (memLp_two_μBox3_of_continuous L
        (hγ.continuous.mul (continuous_gradVec_coord_h1 hψ1 k)))).congr
          (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
  have hdiff_grad : (∫ x in boxSetND b3 L, ∑ k : Fin 3,
        (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
      (∫ x in boxSetND b3 L, ∑ k : Fin 3,
        γ x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec ψ x k) =
      ∑ k : Fin 3, ∫ x in boxSetND b3 L,
        ((U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * (φ x * gradVec s x k) +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k)) := by
    rw [← integral_sub hint_u_grad hint_U_bilin]
    have hint_k : ∀ k : Fin 3, IntegrableOn (fun x =>
        (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * (φ x * gradVec s x k) +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * (gradVec φ x k * gradVec s x k))
        (boxSetND b3 L) volume := fun k =>
      ((memLp_h1_coord_ks L U k.succ).integrable_mul (memLp_two_μBox3_of_continuous L
        (hφ.continuous.mul (continuous_gradVec_coord_h1 hs1 k)))).add
      ((memLp_h1_coord_ks L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        ((continuous_gradVec_coord_h1 hφ1 k).mul (continuous_gradVec_coord_h1 hs1 k))))
    rw [← integral_finsetSum _ fun k _ => hint_k k]
    refine integral_congr_ae ?_
    filter_upwards [h1MulSmooth_coeFn_ae L hs U] with x hux
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have huk : (u.1 x : EuclideanSpace ℝ (Fin 4)) k.succ =
        s x * (U.1 x : EuclideanSpace ℝ (Fin 4)) k.succ +
          (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec s x k := by
      change ((h1MulSmooth L hs U).1 : R3 → EuclideanSpace ℝ (Fin 4)) x k.succ = _
      rw [hux]; simp [jet4Mul]
    rw [huk, hgrad_ψ x k]
    have hs2 : γ x = s x ^ 2 := (Real.sq_sqrt (hγpos x).le).symm
    have hne : s x ≠ 0 := (hspos x).ne'
    rw [hs2]; field_simp [hne]; ring
  have hpot_eq : ∫ x in boxSetND b3 L,
      liouvillePotentialR γ x * (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x =
      ∑ k : Fin 3, ∫ x in boxSetND b3 L,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k := by
    have hdsk_c : ∀ k : Fin 3, Continuous (fun x => gradVec (fun z => gradVec s z k) x k) :=
      fun k => continuous_gradVec_coord_h1
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k (1 : ℝ))).contDiff.comp
          (contDiff_succ_iff_fderiv.mp hs).2.2) k
    have hint_k : ∀ k : Fin 3, IntegrableOn (fun x =>
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k)
        (boxSetND b3 L) volume := fun k =>
      ((memLp_h1_coord_ks L U 0).integrable_mul (memLp_two_μBox3_of_continuous L
        (hφ.continuous.mul (hdsk_c k)))).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    rw [← integral_finsetSum _ fun k _ => hint_k k]
    refine integral_congr_ae ?_
    filter_upwards [h1MulSmooth_coeFn_ae L hs U] with x hux
    have hu0 : (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        s x * (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((h1MulSmooth L hs U).1 : R3 → EuclideanSpace ℝ (Fin 4)) x 0 = _
      rw [hux]; simp [jet4Mul]
    rw [hu0]; unfold liouvillePotentialR
    have hne : s x ≠ 0 := (hspos x).ne'
    have hsum_f : ∑ k : Fin 3,
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x * gradVec (fun z => gradVec s z k) x k =
        (U.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x *
          ∑ k : Fin 3, gradVec (fun z => gradVec s z k) x k := by rw [← Finset.mul_sum]
    rw [hsum_f]
    change ((∑ k : Fin 3, gradVec (fun z => gradVec s z k) x k) / s x) *
      (s x * (U.1 x : EuclideanSpace ℝ (Fin 4)) 0) * φ x = _
    field_simp [hne]
  simp_rw [hibp_k, Finset.sum_neg_distrib] at hdiff_grad
  linarith

/-- **Wedge-Collar Forward Weak `H¹` Liouville Lifting Package (Single-Face Data, Zero Collar on
`{x 1 = -L/2}` and `{x 2 = -L/2}`):**
Given an antisymmetrized forward quasimode `v₁ ∈ C²` vanishing on `{x 1 = -L/2}` and `{x 2 = -L/2}`,
produces `w = u₂_w - u₁_w ∈ H¹₀(Q_L)` (even when `γ₁ ≠ γ₂` on `{x 1 = -L/2}` and `{x 2 = -L/2}`!)
and `F ∈ L²(Q_L)` satisfying the weak single-face Poisson identity, the `L²` approximation bound,
and the a.e. identity `F + q₂ w = (q₁ - q₂) u₁_w`. -/
theorem wedge_forward_lift_approx_L2_3D {L δ c_min C_max M η₁ : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min) (_hM : 0 ≤ M)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hnd1₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₁ x (b3 1) = 0)
    (hnd2₁ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₁ x (b3 2) = 0)
    (hcol₁ : HasWedgeCollar L δ γ₁)
    (hnd1₂ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₂ x (b3 1) = 0)
    (hnd2₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₂ x (b3 2) = 0)
    (hcol₂ : HasWedgeCollar L δ γ₂)
    (hq₁_le : ∀ x ∈ closedBox3 L, ‖liouvillePotentialReal γ₁ x‖ ≤ M)
    (hq₂_le : ∀ x ∈ closedBox3 L, ‖liouvillePotentialReal γ₂ x‖ ≤ M)
    (hdtn : HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂)
    {v₁ : R3 → ℂ} (hv₁ : ContDiff ℝ 2 v₁)
    (hv₁_f1 : ∀ x : R3, x 1 = -L / 2 → v₁ x = 0)
    (hv₁_f2 : ∀ x : R3, x 2 = -L / 2 → v₁ x = 0)
    (hres : ∫ x in boxSetND e3 L, ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2 ≤ η₁) :
    ∃ (w_re w_im : H1Box3 L) (F_re F_im : Lp ℝ 2 (μBox3 L)) (u₁_re u₁_im : H1Box3 L),
      w_re ∈ H10Box3 L hL ∧ w_im ∈ H10Box3 L hL ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
        (∫ x in boxSetND e3 L,
            ∑ i : Fin 3, (w_re.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND e3 L, (F_re : R3 → ℝ) x * φ x) ∧
      (∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
        (∫ x in boxSetND e3 L,
            ∑ i : Fin 3, (w_im.1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
          ∫ x in boxSetND e3 L, (F_im : R3 → ℝ) x * φ x) ∧
      (∫ x in boxSetND e3 L,
          ‖((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) - v₁ x‖ ^ 2 ≤
        C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2)) * η₁) ∧
      (∀ᵐ x ∂(μBox3 L),
        ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) +
          liouvillePotentialReal γ₂ x *
            ((((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) =
        (liouvillePotentialReal γ₁ x - liouvillePotentialReal γ₂ x) *
          ((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
            Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ))) := by
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  let s₁ : R3 → ℝ := fun x => Real.sqrt (γ₁ x)
  let s₂ : R3 → ℝ := fun x => Real.sqrt (γ₂ x)
  have hs₁ : ContDiff ℝ 2 s₁ := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ₁.contDiffAt (hγ₁pos z).ne'
  have hs₂ : ContDiff ℝ 2 s₂ := by
    rw [contDiff_iff_contDiffAt]; intro z; exact ContDiffAt.sqrt hγ₂.contDiffAt (hγ₂pos z).ne'
  let u₁ : R3 → ℂ := fun x => (realCondSqrt γ₁ x)⁻¹ * v₁ x
  have hu₁ : ContDiff ℝ 2 u₁ :=
    ((contDiff_realCondSqrt hγ₁ hγ₁pos).inv fun x => realCondSqrt_ne_zero hγ₁pos x).mul hv₁
  let g_re : R3 → ℝ := fun x => (u₁ x).re
  let g_im : R3 → ℝ := fun x => (u₁ x).im
  have hg_re : ContDiff ℝ 2 g_re := Complex.reCLM.contDiff.comp hu₁
  have hg_im : ContDiff ℝ 2 g_im := Complex.imCLM.contDiff.comp hu₁
  have hgre_f1 : ∀ x : R3, x 1 = -L / 2 → g_re x = 0 := fun x hx => by
    dsimp only [g_re, u₁]; rw [hv₁_f1 x hx, mul_zero, Complex.zero_re]
  have hgre_f2 : ∀ x : R3, x 2 = -L / 2 → g_re x = 0 := fun x hx => by
    dsimp only [g_re, u₁]; rw [hv₁_f2 x hx, mul_zero, Complex.zero_re]
  have hgim_f1 : ∀ x : R3, x 1 = -L / 2 → g_im x = 0 := fun x hx => by
    dsimp only [g_im, u₁]; rw [hv₁_f1 x hx, mul_zero, Complex.zero_im]
  have hgim_f2 : ∀ x : R3, x 2 = -L / 2 → g_im x = 0 := fun x hx => by
    dsimp only [g_im, u₁]; rw [hv₁_f2 x hx, mul_zero, Complex.zero_im]
  let G_re := embH1 L hL g_re (hg_re.of_le (by norm_num))
  let G_im := embH1 L hL g_im (hg_im.of_le (by norm_num))
  let U₁_re := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) G_re
  let U₁_im := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) G_im
  let U₂_re := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G_re
  let U₂_im := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₂) G_im
  let u₁_re := h1MulSmooth L hs₁ U₁_re
  let u₁_im := h1MulSmooth L hs₁ U₁_im
  let u₂_re := h1MulSmooth L hs₂ U₂_re
  let u₂_im := h1MulSmooth L hs₂ U₂_im
  let w_re := u₂_re - u₁_re
  let w_im := u₂_im - u₁_im
  have hw_H10 : ∀ {g : R3 → ℝ} (hg : ContDiff ℝ 2 g),
      (∀ x : R3, x 1 = -L / 2 → g x = 0) → (∀ x : R3, x 2 = -L / 2 → g x = 0) →
      h1MulSmooth L hs₂ (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
        (isAnisoElliptic_isoMat3 hbnd₂) (embH1 L hL g (hg.of_le (by norm_num)))) -
      h1MulSmooth L hs₁ (weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
        (isAnisoElliptic_isoMat3 hbnd₁) (embH1 L hL g (hg.of_le (by norm_num)))) ∈
        H10Box3 L hL := by
    intro g hg hgf1 hgf2
    let G := embH1 L hL g (hg.of_le (by norm_num))
    let U₁ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₁.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) G
    let U₂ := weakAnisoDirichletLift hL hc_min (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₂) G
    have h1 : h1MulSmooth L hs₁ (U₁ - G) ∈ H10Box3 L hL :=
      h1MulSmooth_mem_H10 hL hs₁ (weakAnisoDirichletLift_sub_mem hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁) G)
    have h2 : h1MulSmooth L hs₂ (U₂ - G) ∈ H10Box3 L hL :=
      h1MulSmooth_mem_H10 hL hs₂ (weakAnisoDirichletLift_sub_mem hL hc_min
        (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂) G)
    have hbdry : VanishesBoxBdryR L (fun x => s₂ x * g x - s₁ x * g x) := fun j y hy => by
      have h4face : ∀ (s' : ℝ),
          ((j = 0 ∧ |s'| = L / 2) ∨ (j = 1 ∧ s' = L / 2) ∨ (j = 2 ∧ s' = L / 2)) →
          s₂ (boxPoint e3 j s' y) * g (boxPoint e3 j s' y) -
            s₁ (boxPoint e3 j s' y) * g (boxPoint e3 j s' y) = 0 := fun s' hjs => by
        have hge1 : -L / 2 ≤ boxPoint e3 j s' y 1 := by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · rw [show (1 : Fin 3) = (0 : Fin 3).succAbove 0 from rfl, boxPoint_e3_apply_succAbove]
            exact (hy 0 (Set.mem_univ _)).1.le
          · rw [boxPoint_e3_apply_same]
            rcases hjs with ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩
            · simp at h
            · linarith
            · simp at h
          · rw [show (1 : Fin 3) = (2 : Fin 3).succAbove 1 from rfl, boxPoint_e3_apply_succAbove]
            exact (hy 1 (Set.mem_univ _)).1.le
        have hge2 : -L / 2 ≤ boxPoint e3 j s' y 2 := by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
          · rw [show (2 : Fin 3) = (0 : Fin 3).succAbove 1 from rfl, boxPoint_e3_apply_succAbove]
            exact (hy 1 (Set.mem_univ _)).1.le
          · rw [show (2 : Fin 3) = (1 : Fin 3).succAbove 1 from rfl, boxPoint_e3_apply_succAbove]
            exact (hy 1 (Set.mem_univ _)).1.le
          · rw [boxPoint_e3_apply_same]
            rcases hjs with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, rfl⟩
            · simp at h
            · simp at h
            · linarith
        have hcond : L / 2 - δ ≤ |boxPoint e3 j s' y 0| ∨
            L / 2 - δ ≤ boxPoint e3 j s' y 1 ∨ L / 2 - δ ≤ boxPoint e3 j s' y 2 := by
          rcases hjs with ⟨rfl, hab⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · left; rw [boxPoint_e3_apply_same, hab]; linarith
          · right; left; rw [boxPoint_e3_apply_same]; linarith
          · right; right; rw [boxPoint_e3_apply_same]; linarith
        dsimp only [s₁, s₂]
        rw [hcol₁ _ hge1 hge2 hcond, hcol₂ _ hge1 hge2 hcond]; ring
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · exact ⟨h4face (L / 2) (Or.inl ⟨rfl, abs_of_pos (half_pos hL)⟩),
          h4face (-L / 2) (Or.inl ⟨rfl, by rw [neg_div, abs_neg, abs_of_pos (half_pos hL)]⟩)⟩
      · refine ⟨h4face (L / 2) (Or.inr (Or.inl ⟨rfl, rfl⟩)), ?_⟩
        dsimp only; rw [hgf1 _ (by rw [boxPoint_e3_apply_same])]; ring
      · refine ⟨h4face (L / 2) (Or.inr (Or.inr ⟨rfl, rfl⟩)), ?_⟩
        dsimp only; rw [hgf2 _ (by rw [boxPoint_e3_apply_same])]; ring
    have h3 : h1MulSmooth L hs₂ G - h1MulSmooth L hs₁ G ∈ H10Box3 L hL := by
      rw [h1MulSmooth_embH1 hL hs₁ (hg.of_le (by norm_num)),
        h1MulSmooth_embH1 hL hs₂ (hg.of_le (by norm_num)), ← embH1_sub]
      exact embH1_mem_H10Box3 hL ((hs₂.mul hg).sub (hs₁.mul hg)) hbdry
    have heq : h1MulSmooth L hs₂ U₂ - h1MulSmooth L hs₁ U₁ =
        h1MulSmooth L hs₂ (U₂ - G) - h1MulSmooth L hs₁ (U₁ - G) +
          (h1MulSmooth L hs₂ G - h1MulSmooth L hs₁ G) := by
      rw [h1MulSmooth_sub, h1MulSmooth_sub]; abel
    rw [heq]
    exact (H10Box3 L hL).add_mem ((H10Box3 L hL).sub_mem h2 h1) h3
  have hqR_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialR γ) := fun {γ} hγ hγp => by
    have h1 : ∀ x, liouvillePotentialR γ x = (liouvillePotentialReal γ x).re := fun x => by
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.ofReal_re]
    rw [funext h1]
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
    exact Complex.continuous_re.comp (hl.div hsc.continuous (realCondSqrt_ne_zero hγp))
  have hqR_le : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      (∀ x ∈ closedBox3 L, ‖liouvillePotentialReal γ x‖ ≤ M) →
      ∀ x ∈ closedBox3 L, |liouvillePotentialR γ x| ≤ M :=
    fun {γ} hγ hγp hle x hx => by
      have h := hle x hx
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.norm_real, Real.norm_eq_abs] at h
      exact h
  have hmem_F : ∀ (a b : H1Box3 L),
      MemLp (fun x => liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
        liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μBox3 L) :=
      fun a b => by
    have hmul : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγp : ∀ x, 0 < γ x),
        (∀ x ∈ closedBox3 L, ‖liouvillePotentialReal γ x‖ ≤ M) → ∀ (v : H1Box3 L),
        MemLp (fun x => liouvillePotentialR γ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μBox3 L)
        := fun {γ} hγ hγp hle v => by
      refine ((memLp_h1_coord_ks L v 0).norm.const_mul M).mono'
        ((hqR_cont hγ hγp).aestronglyMeasurable.mul
          (memLp_h1_coord_ks L v 0).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_boxSetND b3 L)] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (hqR_le hγ hγp hle x (boxSetND_subset_closedBox3 L hx)) (abs_nonneg _)
    exact (hmul hγ₁ hγ₁pos hq₁_le a).sub (hmul hγ₂ hγ₂pos hq₂_le b)
  let F_re : Lp ℝ 2 (μBox3 L) := (hmem_F u₁_re u₂_re).toLp _
  let F_im : Lp ℝ 2 (μBox3 L) := (hmem_F u₁_im u₂_im).toLp _
  have hweak_gen : ∀ {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
      (_hgf1 : ∀ x : R3, x 1 = -L / 2 → g x = 0) (_hgf2 : ∀ x : R3, x 2 = -L / 2 → g x = 0)
      (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesFiveUnmeasuredFaces3D L φ →
      let G := embH1 L hL g (hg.of_le (by norm_num))
      let a := h1MulSmooth L hs₁ (weakAnisoDirichletLift hL hc_min
        (continuous_isoMat3 hγ₁.continuous) (isAnisoElliptic_isoMat3 hbnd₁) G)
      let b := h1MulSmooth L hs₂ (weakAnisoDirichletLift hL hc_min
        (continuous_isoMat3 hγ₂.continuous) (isAnisoElliptic_isoMat3 hbnd₂) G)
      (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, ((b - a).1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        ∫ x in boxSetND e3 L, ((hmem_F a b).toLp _ : R3 → ℝ) x * φ x := by
    intro g hg hgf1 hgf2 φ hφ hfive G a b
    have h1 := weak_liouville_pairing_H1_wedge_collar hL hδ hδL hc_min hγ₁ hbnd₁ hnd1₁ hnd2₁
      hcol₁ G hφ hfive
    have h2 := weak_liouville_pairing_H1_wedge_collar hL hδ hδL hc_min hγ₂ hbnd₂ hnd1₂ hnd2₂
      hcol₂ G hφ hfive
    have heq_dtn := hdtn g φ hg hφ hgf1 hgf2 hfive
    have hsub_eq : (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (b.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
        (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (a.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) =
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) := by
      dsimp only [a, b, G, s₁, s₂] at h1 h2 heq_dtn ⊢; linarith
    have hint_g : ∀ (v : H1Box3 L), Integrable (fun x =>
        ∑ k : Fin 3, (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) (μBox3 L) := by
      intro v
      have hk : ∀ k : Fin 3, Integrable (fun x =>
          (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) (μBox3 L) := fun k =>
        (memLp_h1_coord_ks L v k.succ).integrable_mul
          (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 (hφ.of_le (by norm_num)) k))
      have heq : (fun x => ∑ k : Fin 3,
            (v.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) =
          fun x => ((v.1 x : EuclideanSpace ℝ (Fin 4)) (0 : Fin 3).succ * gradVec φ x 0 +
            (v.1 x : EuclideanSpace ℝ (Fin 4)) (1 : Fin 3).succ * gradVec φ x 1) +
            (v.1 x : EuclideanSpace ℝ (Fin 4)) (2 : Fin 3).succ * gradVec φ x 2 :=
        funext fun x => by rw [Fin.sum_univ_three]
      rw [heq]; exact ((hk 0).add (hk 1)).add (hk 2)
    have hint_p : ∀ {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hγp : ∀ x, 0 < γ x),
        ∀ (v : H1Box3 L),
        Integrable (fun x => liouvillePotentialR γ x * (v.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x)
          (μBox3 L) := fun {γ} hγ hγp v =>
      ((memLp_h1_coord_ks L v 0).integrable_mul
        (memLp_two_μBox3_of_continuous L ((hqR_cont hγ hγp).mul hφ.continuous))).congr
          (Filter.Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have hlhs : (∫ x in boxSetND e3 L,
          ∑ i : Fin 3, ((b - a).1 x : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec φ x i) =
        (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (b.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) -
        (∫ x in boxSetND e3 L,
          ∑ k : Fin 3, (a.1 x : EuclideanSpace ℝ (Fin 4)) k.succ * gradVec φ x k) := by
      rw [← integral_sub (hint_g b) (hint_g a)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub b.1 a.1] with x hx
      have hx' : ((b - a).1 : R3 → EuclideanSpace ℝ (Fin 4)) x = b.1 x - a.1 x := hx
      rw [hx', ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((b.1 x k.succ - a.1 x k.succ) * gradVec φ x k) = _; ring
    have hrhs : (∫ x in boxSetND e3 L, ((hmem_F a b).toLp _ : R3 → ℝ) x * φ x) =
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₁ x * (a.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) -
        (∫ x in boxSetND e3 L,
          liouvillePotentialR γ₂ x * (b.1 x : EuclideanSpace ℝ (Fin 4)) 0 * φ x) := by
      rw [← integral_sub (hint_p hγ₁ hγ₁pos a) (hint_p hγ₂ hγ₂pos b)]
      refine integral_congr_ae ?_
      filter_upwards [(hmem_F a b).coeFn_toLp] with x hx
      rw [hx]; ring
    rw [hlhs, hrhs, hsub_eq]
  refine ⟨w_re, w_im, F_re, F_im, u₁_re, u₁_im, hw_H10 hg_re hgre_f1 hgre_f2,
    hw_H10 hg_im hgim_f1 hgim_f2,
    fun φ hφ hf => hweak_gen hg_re hgre_f1 hgre_f2 φ hφ hf,
    fun φ hφ hf => hweak_gen hg_im hgim_f1 hgim_f2 φ hφ hf, ?_, ?_⟩
  · have hv₁_re : ContDiff ℝ 1 (fun x => (v₁ x).re) :=
      Complex.reCLM.contDiff.comp (hv₁.of_le (by norm_num))
    have hv₁_im : ContDiff ℝ 1 (fun x => (v₁ x).im) :=
      Complex.imCLM.contDiff.comp (hv₁.of_le (by norm_num))
    have hs1_mul_re : (fun x => s₁ x * g_re x) = fun x => (v₁ x).re := funext fun x => by
      have hmul : ((s₁ x : ℝ) : ℂ) * u₁ x = v₁ x := by
        dsimp only [u₁, s₁]; unfold realCondSqrt
        have hne : ((Real.sqrt (γ₁ x) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₁pos x)).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      simpa [g_re] using congrArg Complex.re hmul
    have hs1_mul_im : (fun x => s₁ x * g_im x) = fun x => (v₁ x).im := funext fun x => by
      have hmul : ((s₁ x : ℝ) : ℂ) * u₁ x = v₁ x := by
        dsimp only [u₁, s₁]; unfold realCondSqrt
        have hne : ((Real.sqrt (γ₁ x) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hγ₁pos x)).ne'
        rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      simpa [g_im] using congrArg Complex.im hmul
    have hdiff_re : u₁_re - embH1 L hL (fun x => (v₁ x).re) hv₁_re =
        h1MulSmooth L hs₁ (U₁_re - G_re) := by
      rw [h1MulSmooth_sub, h1MulSmooth_embH1 hL hs₁ (hg_re.of_le (by norm_num))]
      congr 1; apply Subtype.ext; apply Lp.ext
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_re.of_le (by norm_num))))).coeFn_toLp]
        with x h1 h2
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).toLp _ x) =
        ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_re.of_le (by norm_num))))).toLp _ x)
      rw [h1, h2, hs1_mul_re]
    have hdiff_im : u₁_im - embH1 L hL (fun x => (v₁ x).im) hv₁_im =
        h1MulSmooth L hs₁ (U₁_im - G_im) := by
      rw [h1MulSmooth_sub, h1MulSmooth_embH1 hL hs₁ (hg_im.of_le (by norm_num))]
      congr 1; apply Subtype.ext; apply Lp.ext
      filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_im.of_le (by norm_num))))).coeFn_toLp]
        with x h1 h2
      change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).toLp _ x) =
        ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 ((hs₁.of_le (by norm_num)).mul (hg_im.of_le (by norm_num))))).toLp _ x)
      rw [h1, h2, hs1_mul_im]
    have hL2_eq : ∫ x in boxSetND e3 L,
          ‖((((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
              Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) - v₁ x‖ ^ 2 =
        h1ValNormSq L (u₁_re - embH1 L hL (fun x => (v₁ x).re) hv₁_re) +
          h1ValNormSq L (u₁_im - embH1 L hL (fun x => (v₁ x).im) hv₁_im) := by
      rw [h1ValNormSq_eq_int_ks, h1ValNormSq_eq_int_ks]
      have hi1 :=
        (memLp_h1_coord_ks L (u₁_re - embH1 L hL (fun x => (v₁ x).re) hv₁_re) 0).integrable_sq
      have hi2 :=
        (memLp_h1_coord_ks L (u₁_im - embH1 L hL (fun x => (v₁ x).im) hv₁_im) 0).integrable_sq
      rw [← integral_add hi1 hi2]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u₁_re.1 (embH1 L hL (fun x => (v₁ x).re) hv₁_re).1,
        Lp.coeFn_sub u₁_im.1 (embH1 L hL (fun x => (v₁ x).im) hv₁_im).1,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).coeFn_toLp,
        (memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).coeFn_toLp] with x hr hi hvr hvi
      have hre_x : ((u₁_re - embH1 L hL (fun z => (v₁ z).re) hv₁_re).1 x :
          EuclideanSpace ℝ (Fin 4)) 0 = (u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (v₁ x).re := by
        change ((u₁_re.1 - (embH1 L hL (fun z => (v₁ z).re) hv₁_re).1) x :
          EuclideanSpace ℝ (Fin 4)) 0 = _
        rw [hr, Pi.sub_apply]
        change (u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
          ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_re)).toLp (jet4 _) x 0) = _
        rw [hvr]; simp [jet4]
      have him_x : ((u₁_im - embH1 L hL (fun z => (v₁ z).im) hv₁_im).1 x :
          EuclideanSpace ℝ (Fin 4)) 0 = (u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (v₁ x).im := by
        change ((u₁_im.1 - (embH1 L hL (fun z => (v₁ z).im) hv₁_im).1) x :
          EuclideanSpace ℝ (Fin 4)) 0 = _
        rw [hi, Pi.sub_apply]
        change (u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 -
          ((memLp_two_μBox3_of_continuous L (continuous_jet4 hv₁_im)).toLp (jet4 _) x 0) = _
        rw [hvi]; simp [jet4]
      rw [hre_x, him_x, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    have hdiv_res : ∫ x in boxSetND e3 L,
        ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2 ≤ C_max * η₁ := by
      have hliouv : ∀ x : R3, divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x =
          -(realCondSqrt γ₁ x * (-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x)) :=
        fun x => by
        have h1 := divAnisoOpND_isoMat3_liouville hγ₁ hγ₁pos hv₁ x
        linear_combination h1
      have hpt : ∀ x ∈ boxSetND e3 L,
          ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2 ≤
            C_max * ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2 := fun x _ => by
        rw [hliouv x, norm_neg, norm_mul, mul_pow]
        have hsq : ‖realCondSqrt γ₁ x‖ ^ 2 = γ₁ x := by
          unfold realCondSqrt
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (hγ₁pos x).le]
        rw [hsq]
        exact mul_le_mul_of_nonneg_right (hbnd₁ x).2 (sq_nonneg _)
      have hq₁_c : Continuous (liouvillePotentialReal γ₁) := by
        have hsc := contDiff_realCondSqrt hγ₁ hγ₁pos
        have hl : Continuous (laplacian (realCondSqrt γ₁)) := by
          rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ₁))]
          exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
        exact hl.div hsc.continuous (realCondSqrt_ne_zero hγ₁pos)
      have hlap_v1_c : Continuous (laplacian v₁) := by
        rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₁)]
        exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hv₁
      have hr_c : Continuous (fun x => -laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x) :=
        hlap_v1_c.neg.add (hq₁_c.mul hv₁.continuous)
      have hl_c : Continuous (fun x => ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2) := by
        rw [show (fun x => ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2) =
            fun x => ‖-(realCondSqrt γ₁ x * (-laplacian v₁ x +
              liouvillePotentialReal γ₁ x * v₁ x))‖ ^ 2 from funext fun x => by rw [hliouv x]]
        exact (((contDiff_realCondSqrt hγ₁ hγ₁pos).continuous.mul hr_c).neg.norm).pow 2
      have hi_r : IntegrableOn (fun x =>
          C_max * ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2)
          (boxSetND e3 L) volume :=
        (integrableOn_box3_R_ksu (L := L) (g := fun x =>
          ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2) (hr_c.norm.pow 2)).const_mul _
      calc ∫ x in boxSetND e3 L, ‖divAnisoOpND e3 (anisoRealToC (isoMat3 γ₁)) u₁ x‖ ^ 2
          ≤ ∫ x in boxSetND e3 L,
              C_max * ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2 :=
            setIntegral_mono_on (integrableOn_box3_R_ksu (L := L) hl_c) hi_r
              (measurableSet_boxSetND e3 L) hpt
        _ = C_max * (∫ x in boxSetND e3 L,
              ‖-laplacian v₁ x + liouvillePotentialReal γ₁ x * v₁ x‖ ^ 2) := integral_const_mul _ _
        _ ≤ C_max * η₁ := mul_le_mul_of_nonneg_left hres hCmax.le
    have hA₁ : ∀ i j : Fin 3, ContDiff ℝ 2 (fun x => isoMat3 γ₁ x i j) := fun i j => by
      unfold isoMat3; by_cases h : i = j <;> simp [h, hγ₁, contDiff_const]
    have hap := aniso_box_H1_apriori_est_weak_C hL hc_min hA₁ (isAnisoElliptic_isoMat3 hbnd₁) hu₁
    have hgrad_le : h1GradNormSq L (U₁_re - G_re) + h1GradNormSq L (U₁_im - G_im) ≤
        (L ^ 2 / (12 * c_min ^ 2)) * (C_max * η₁) :=
      hap.trans (mul_le_mul_of_nonneg_left hdiv_res (by positivity))
    have hval_re := (h1ValNormSq_h1MulSmooth_sqrt_le_ks hγ₁ hγ₁pos (fun x => (hbnd₁ x).2)
      (U₁_re - G_re)).trans (mul_le_mul_of_nonneg_left (h10_poincare_ineq hL
        (weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁) G_re)) hCmax.le)
    have hval_im := (h1ValNormSq_h1MulSmooth_sqrt_le_ks hγ₁ hγ₁pos (fun x => (hbnd₁ x).2)
      (U₁_im - G_im)).trans (mul_le_mul_of_nonneg_left (h10_poincare_ineq hL
        (weakAnisoDirichletLift_sub_mem hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁) G_im)) hCmax.le)
    rw [hL2_eq, hdiff_re, hdiff_im]
    calc h1ValNormSq L (h1MulSmooth L hs₁ (U₁_re - G_re)) +
          h1ValNormSq L (h1MulSmooth L hs₁ (U₁_im - G_im))
        ≤ C_max * (L ^ 2 / 12 * h1GradNormSq L (U₁_re - G_re)) +
          C_max * (L ^ 2 / 12 * h1GradNormSq L (U₁_im - G_im)) := add_le_add hval_re hval_im
      _ = C_max * (L ^ 2 / 12) *
            (h1GradNormSq L (U₁_re - G_re) + h1GradNormSq L (U₁_im - G_im)) := by ring
      _ ≤ C_max * (L ^ 2 / 12) * ((L ^ 2 / (12 * c_min ^ 2)) * (C_max * η₁)) :=
            mul_le_mul_of_nonneg_left hgrad_le (by positivity)
      _ = C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2)) * η₁ := by ring
  · filter_upwards [(hmem_F u₁_re u₂_re).coeFn_toLp, (hmem_F u₁_im u₂_im).coeFn_toLp,
      Lp.coeFn_sub u₂_re.1 u₁_re.1, Lp.coeFn_sub u₂_im.1 u₁_im.1] with x hFr hFi hwr hwi
    change ((((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)) +
        liouvillePotentialReal γ₂ x *
          ((((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
            Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)) = _
    have hwr0 : (w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (u₂_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((u₂_re.1 - u₁_re.1) x : EuclideanSpace ℝ (Fin 4)) 0 = _; rw [hwr, Pi.sub_apply]; rfl
    have hwi0 : (w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (u₂_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 - (u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 := by
      change ((u₂_im.1 - u₁_im.1) x : EuclideanSpace ℝ (Fin 4)) 0 = _; rw [hwi, Pi.sub_apply]; rfl
    rw [hFr, hFi, hwr0, hwi0, liouvillePotentialReal_eq_ofReal_R hγ₁ hγ₁pos x,
      liouvillePotentialReal_eq_ofReal_R hγ₂ hγ₂pos x]
    push_cast; ring

end WedgeDualCGOAndAntisym


section WedgeGnomonicInversion

/-- Gnomonic denominator `D(y) = √(1 + y₁² + y₂²)` for `y = (t, u₁, u₂) ∈ ℝ³`. -/
private def ksuGnomDen (y : R3) : ℝ :=
  Real.sqrt (1 + y 1 ^ 2 + y 2 ^ 2)

/-- Gnomonic radial scale `s(y) = e^{y₀} / √(1 + y₁² + y₂²) > 0`. -/
private def ksuGnomScale (y : R3) : ℝ :=
  Real.exp (y 0) / ksuGnomDen y

/-- Gnomonic-log-radial diffeomorphism `Ψ_a : ℝ³ → {x ∈ ℝ³ | x 0 < a}`:
`Ψ_a(t, u₁, u₂) = (a - s, s u₁, s u₂)` with `s = e^t / √(1 + u₁² + u₂²)`.
Maps `t` to `ln ‖x - x_*‖` and makes both `p(Ψ_a(t, u))` and `ψ(Ψ_a(t, u))` STRICTLY independent
of `t`! -/
private def ksuGnomonic (a : ℝ) (y : R3) : R3 :=
  mkR3 (a - ksuGnomScale y) (ksuGnomScale y * y 1) (ksuGnomScale y * y 2)

/-- Explicit inverse `Ψ_a⁻¹ : {x ∈ ℝ³ | x 0 < a} → ℝ³`. -/
private def ksuGnomonicInv (a : ℝ) (x : R3) : R3 :=
  mkR3 (Real.log (Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
    (x 1 / (a - x 0)) (x 2 / (a - x 0))

private lemma ksuGnomDen_pos (y : R3) : 0 < ksuGnomDen y :=
  Real.sqrt_pos.mpr (by positivity)

private lemma ksuGnomDen_sq (y : R3) : ksuGnomDen y ^ 2 = 1 + y 1 ^ 2 + y 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma ksuGnomScale_pos (y : R3) : 0 < ksuGnomScale y :=
  div_pos (Real.exp_pos _) (ksuGnomDen_pos y)

private lemma ksuGnomonic_apply_0 (a : ℝ) (y : R3) :
    ksuGnomonic a y 0 = a - ksuGnomScale y := by
  unfold ksuGnomonic; simp [mkR3_apply_0]

private lemma ksuGnomonic_apply_1 (a : ℝ) (y : R3) :
    ksuGnomonic a y 1 = ksuGnomScale y * y 1 := by
  unfold ksuGnomonic; simp [mkR3_apply_1]

private lemma ksuGnomonic_apply_2 (a : ℝ) (y : R3) :
    ksuGnomonic a y 2 = ksuGnomScale y * y 2 := by
  unfold ksuGnomonic; simp [mkR3_apply_2]

private lemma ksuGnomonic_first_lt (a : ℝ) (y : R3) : ksuGnomonic a y 0 < a := by
  rw [ksuGnomonic_apply_0]; linarith [ksuGnomScale_pos y]

private lemma ksuGnomonicInv_ksuGnomonic (a : ℝ) (y : R3) :
    ksuGnomonicInv a (ksuGnomonic a y) = y := by
  have hs := ksuGnomScale_pos y
  have hD := ksuGnomDen_pos y
  have hD2 := ksuGnomDen_sq y
  have hrad : (a - ksuGnomonic a y 0) ^ 2 + ksuGnomonic a y 1 ^ 2 + ksuGnomonic a y 2 ^ 2 =
      Real.exp (y 0) ^ 2 := by
    rw [ksuGnomonic_apply_0, ksuGnomonic_apply_1, ksuGnomonic_apply_2]
    have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
    rw [h1]; unfold ksuGnomScale
    calc (Real.exp (y 0) / ksuGnomDen y) ^ 2 +
            (Real.exp (y 0) / ksuGnomDen y * y 1) ^ 2 +
            (Real.exp (y 0) / ksuGnomDen y * y 2) ^ 2
        = Real.exp (y 0) ^ 2 * (1 + y 1 ^ 2 + y 2 ^ 2) / ksuGnomDen y ^ 2 := by ring
      _ = Real.exp (y 0) ^ 2 * ksuGnomDen y ^ 2 / ksuGnomDen y ^ 2 := by rw [hD2]
      _ = Real.exp (y 0) ^ 2 := by field_simp [hD.ne']
  ext i
  fin_cases i
  · change ksuGnomonicInv a (ksuGnomonic a y) 0 = y 0
    unfold ksuGnomonicInv
    rw [mkR3_apply_0, hrad, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]
  · change ksuGnomonicInv a (ksuGnomonic a y) 1 = y 1
    unfold ksuGnomonicInv
    rw [mkR3_apply_1, ksuGnomonic_apply_0, ksuGnomonic_apply_1]
    have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
    rw [h1]; field_simp [hs.ne']
  · change ksuGnomonicInv a (ksuGnomonic a y) 2 = y 2
    unfold ksuGnomonicInv
    rw [mkR3_apply_2, ksuGnomonic_apply_0, ksuGnomonic_apply_2]
    have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
    rw [h1]; field_simp [hs.ne']

private lemma ksuGnomonic_injective (a : ℝ) : Function.Injective (ksuGnomonic a) :=
  Function.LeftInverse.injective (ksuGnomonicInv_ksuGnomonic a)

private lemma ksuGnomonic_ksuGnomonicInv {a : ℝ} {x : R3} (hx : x 0 < a) :
    ksuGnomonic a (ksuGnomonicInv a x) = x := by
  have hd : 0 < a - x 0 := sub_pos.mpr hx
  have hr_pos : 0 < Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hscale : ksuGnomScale (ksuGnomonicInv a x) = a - x 0 := by
    unfold ksuGnomScale ksuGnomDen ksuGnomonicInv
    rw [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, Real.exp_log hr_pos]
    have h1 : 1 + (x 1 / (a - x 0)) ^ 2 + (x 2 / (a - x 0)) ^ 2 =
        ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) / (a - x 0) ^ 2 := by
      field_simp [hd.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hd.le]
    field_simp [hd.ne', hr_pos.ne']
  ext i
  fin_cases i
  · change ksuGnomonic a (ksuGnomonicInv a x) 0 = x 0
    rw [ksuGnomonic_apply_0, hscale]; ring
  · change ksuGnomonic a (ksuGnomonicInv a x) 1 = x 1
    rw [ksuGnomonic_apply_1, hscale]
    unfold ksuGnomonicInv; rw [mkR3_apply_1]; field_simp [hd.ne']
  · change ksuGnomonic a (ksuGnomonicInv a x) 2 = x 2
    rw [ksuGnomonic_apply_2, hscale]
    unfold ksuGnomonicInv; rw [mkR3_apply_2]; field_simp [hd.ne']

private lemma ksuGnomonic_image_univ (a : ℝ) :
    ksuGnomonic a '' Set.univ = {x : R3 | x 0 < a} := by
  ext x; constructor
  · rintro ⟨y, _, rfl⟩; exact ksuGnomonic_first_lt a y
  · intro hx; exact ⟨ksuGnomonicInv a x, Set.mem_univ _, ksuGnomonic_ksuGnomonicInv hx⟩

/-- Continuous linear map on `R3` induced by a `3 × 3` real matrix. -/
private def matCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) : R3 →L[ℝ] R3 :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap).comp
    ((Matrix.toLin' M).toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toContinuousLinearMap)

private lemma matCLM3_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (v : R3) (i : Fin 3) :
    matCLM3 M v i = ∑ j : Fin 3, M i j * v j := by
  unfold matCLM3
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private lemma det_matCLM3 (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (matCLM3 M).det = M.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix e3.toBasis]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply]
  have hrepr : ∀ w : R3, e3.toBasis.repr w i = w i := fun w => by
    change (e3.repr w) i = w i
    rw [e3.repr_apply_apply w i]; simp [e3, EuclideanSpace.inner_single_left]
  rw [hrepr, ContinuousLinearMap.coe_coe, matCLM3_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Exact `3 × 3` Jacobian matrix of `ksuGnomonic a` at `y`. -/
private def ksuGnomMat (y : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := ksuGnomScale y
  let D2 := 1 + y 1 ^ 2 + y 2 ^ 2
  ![![-s, s * y 1 / D2, s * y 2 / D2],
    ![s * y 1, s * (1 - y 1 ^ 2 / D2), -s * y 1 * y 2 / D2],
    ![s * y 2, -s * y 1 * y 2 / D2, s * (1 - y 2 ^ 2 / D2)]]

private lemma abs_det_matCLM3_ksuGnomMat (y : R3) :
    |(matCLM3 (ksuGnomMat y)).det| = ksuGnomScale y ^ 3 := by
  rw [det_matCLM3, Matrix.det_fin_three]
  set s := ksuGnomScale y
  set D2 : ℝ := 1 + y 1 ^ 2 + y 2 ^ 2
  have hD2 : D2 ≠ 0 := by positivity
  have hdet :
      ksuGnomMat y 0 0 * ksuGnomMat y 1 1 * ksuGnomMat y 2 2 -
      ksuGnomMat y 0 0 * ksuGnomMat y 1 2 * ksuGnomMat y 2 1 -
      ksuGnomMat y 0 1 * ksuGnomMat y 1 0 * ksuGnomMat y 2 2 +
      ksuGnomMat y 0 1 * ksuGnomMat y 1 2 * ksuGnomMat y 2 0 +
      ksuGnomMat y 0 2 * ksuGnomMat y 1 0 * ksuGnomMat y 2 1 -
      ksuGnomMat y 0 2 * ksuGnomMat y 1 1 * ksuGnomMat y 2 0 = -s ^ 3 := by
    dsimp only [ksuGnomMat, s, D2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    field_simp [hD2]
    ring
  rw [hdet, abs_neg, abs_of_pos (pow_pos (ksuGnomScale_pos y) 3)]

private lemma hasFDerivAt_ksuGnomonic (a : ℝ) (y : R3) :
    HasFDerivAt (ksuGnomonic a) (matCLM3 (ksuGnomMat y)) y := by
  set p0 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
  set p1 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)
  set p2 : R3 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)
  have hD2_pos : 0 < 1 + y 1 ^ 2 + y 2 ^ 2 := by positivity
  have hD_pos : 0 < ksuGnomDen y := ksuGnomDen_pos y
  have hD2_fd : HasFDerivAt (fun z : R3 => 1 + z 1 ^ 2 + z 2 ^ 2)
      ((2 * y 1) • p1 + (2 * y 2) • p2) y := by
    have h1 := ((hasFDerivAt_const (1 : ℝ) y).add
      ((p1.hasFDerivAt (x := y)).pow 2)).add ((p2.hasFDerivAt (x := y)).pow 2)
    refine h1.congr_fderiv ?_
    ext v; simp [p1, p2]
  have hD_fd : HasFDerivAt ksuGnomDen
      ((y 1 / ksuGnomDen y) • p1 + (y 2 / ksuGnomDen y) • p2) y := by
    have h1 := (Real.hasDerivAt_sqrt hD2_pos.ne').comp_hasFDerivAt y hD2_fd
    refine h1.congr_fderiv ?_
    ext v; simp [p1, p2, ksuGnomDen]; field_simp [hD_pos.ne']
  have hexp_fd : HasFDerivAt (fun z : R3 => Real.exp (z 0)) (Real.exp (y 0) • p0) y := by
    have h1 := (Real.hasDerivAt_exp (y 0)).comp_hasFDerivAt y (p0.hasFDerivAt (x := y))
    refine h1.congr_fderiv ?_
    ext v; simp [p0]
  have hDinv_fd : HasFDerivAt (fun z : R3 => (ksuGnomDen z)⁻¹)
      (-(ksuGnomDen y ^ 2)⁻¹ • ((y 1 / ksuGnomDen y) • p1 + (y 2 / ksuGnomDen y) • p2)) y :=
    (hasDerivAt_inv hD_pos.ne').comp_hasFDerivAt y hD_fd
  have hs_fd : HasFDerivAt ksuGnomScale
      (ksuGnomScale y • p0 - (ksuGnomScale y * y 1 / (1 + y 1 ^ 2 + y 2 ^ 2)) • p1 -
        (ksuGnomScale y * y 2 / (1 + y 1 ^ 2 + y 2 ^ 2)) • p2) y := by
    have hfun : ksuGnomScale = fun z => Real.exp (z 0) * (ksuGnomDen z)⁻¹ :=
      funext fun z => div_eq_mul_inv _ _
    rw [hfun]
    have h1 := hexp_fd.mul hDinv_fd
    refine h1.congr_fderiv ?_
    ext v
    have hD2 := ksuGnomDen_sq y
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, p0, p1, p2, PiLp.proj_apply]
    rw [← hD2]; field_simp [hD_pos.ne']; ring
  have hf0 : HasFDerivAt (fun z => ksuGnomonic a z 0)
      (∑ j : Fin 3, ksuGnomMat y 0 j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    have h0 : (fun z => ksuGnomonic a z 0) = fun z => a - ksuGnomScale z :=
      funext (ksuGnomonic_apply_0 a)
    rw [h0]
    refine ((hasFDerivAt_const a y).sub hs_fd).congr_fderiv ?_
    ext v; rw [Fin.sum_univ_three]
    simp only [ksuGnomMat, sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul,
      p0, p1, p2, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hf1 : HasFDerivAt (fun z => ksuGnomonic a z 1)
      (∑ j : Fin 3, ksuGnomMat y 1 j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    have h1 : (fun z => ksuGnomonic a z 1) = fun z => ksuGnomScale z * z 1 :=
      funext (ksuGnomonic_apply_1 a)
    rw [h1]
    refine (hs_fd.mul (p1.hasFDerivAt (x := y))).congr_fderiv ?_
    ext v; rw [Fin.sum_univ_three]
    simp only [ksuGnomMat, sub_apply, add_apply, smul_apply, smul_eq_mul,
      p0, p1, p2, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hf2 : HasFDerivAt (fun z => ksuGnomonic a z 2)
      (∑ j : Fin 3, ksuGnomMat y 2 j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    have h2 : (fun z => ksuGnomonic a z 2) = fun z => ksuGnomScale z * z 2 :=
      funext (ksuGnomonic_apply_2 a)
    rw [h2]
    refine (hs_fd.mul (p2.hasFDerivAt (x := y))).congr_fderiv ?_
    ext v; rw [Fin.sum_univ_three]
    simp only [ksuGnomMat, sub_apply, add_apply, smul_apply, smul_eq_mul,
      p0, p1, p2, PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hpi : HasFDerivAt (fun z => (ksuGnomonic a z).ofLp)
      (ContinuousLinearMap.pi fun i : Fin 3 =>
        ∑ j : Fin 3, ksuGnomMat y i j • EuclideanSpace.proj (𝕜 := ℝ) j) y := by
    rw [hasFDerivAt_pi]; intro i
    fin_cases i
    · exact hf0
    · exact hf1
    · exact hf2
  have hcomp := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp y hpi
  refine hcomp.congr_fderiv ?_
  ext v i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, matCLM3_apply]
  change (∑ j : Fin 3, ksuGnomMat y i j • EuclideanSpace.proj (𝕜 := ℝ) j) v = _
  simp only [sum_apply, smul_apply, smul_eq_mul, PiLp.proj_apply]

private lemma continuous_ksuGnomonic (a : ℝ) : Continuous (ksuGnomonic a) :=
  continuous_iff_continuousAt.mpr fun y => (hasFDerivAt_ksuGnomonic a y).continuousAt

/-- Pullback of `ksuLogR`, `ksuP`, `ksuPsi` under `ksuGnomonic a` on `{|x 0| < m}`. -/
private def ksuGnomPsi (c s : ℝ) (u : Rd 2) : ℝ :=
  Real.pi / 2 - Real.arctan ((c * u 0 + s * u 1) / Real.sqrt (1 + (-s * u 0 + c * u 1) ^ 2))

private lemma ksuGnomonic_pullbacks {a m c s : ℝ} (hm : 0 < m) (hma : m < a)
    {y : R3} (hx : |ksuGnomonic a y 0| < m) :
    ksuLogR hm hma (ksuGnomonic a y) = y 0 ∧
    ksuP hm hma c s (ksuGnomonic a y) = -s * y 1 + c * y 2 ∧
    ksuPsi hm hma c s (ksuGnomonic a y) =
      ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) := by
  have hs := ksuGnomScale_pos y
  have hD := ksuGnomDen_pos y
  have hD2 := ksuGnomDen_sq y
  have hy0 : ksuNegY0 hm hma (ksuGnomonic a y) = ksuGnomScale y := by
    rw [ksuNegY0_eq_of_abs_le hm hma hx.le, ksuGnomonic_apply_0]; ring
  have hyp : ksuYp c s (ksuGnomonic a y) = ksuGnomScale y * (c * y 1 + s * y 2) := by
    unfold ksuYp; rw [ksuGnomonic_apply_1, ksuGnomonic_apply_2]; ring
  have hyq : ksuYq c s (ksuGnomonic a y) = ksuGnomScale y * (-s * y 1 + c * y 2) := by
    unfold ksuYq; rw [ksuGnomonic_apply_1, ksuGnomonic_apply_2]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold ksuLogR ksuRSq
    rw [hy0, ksuGnomonic_apply_1, ksuGnomonic_apply_2]
    have hsq : ksuGnomScale y ^ 2 + (ksuGnomScale y * y 1) ^ 2 + (ksuGnomScale y * y 2) ^ 2 =
        Real.exp (y 0) ^ 2 := by
      unfold ksuGnomScale
      calc (Real.exp (y 0) / ksuGnomDen y) ^ 2 + (Real.exp (y 0) / ksuGnomDen y * y 1) ^ 2 +
              (Real.exp (y 0) / ksuGnomDen y * y 2) ^ 2
          = Real.exp (y 0) ^ 2 * (1 + y 1 ^ 2 + y 2 ^ 2) / ksuGnomDen y ^ 2 := by ring
        _ = Real.exp (y 0) ^ 2 * ksuGnomDen y ^ 2 / ksuGnomDen y ^ 2 := by rw [hD2]
        _ = Real.exp (y 0) ^ 2 := by field_simp [hD.ne']
    rw [hsq, Real.log_pow, Nat.cast_ofNat, Real.log_exp]; ring
  · unfold ksuP; rw [hyq, hy0]; field_simp [hs.ne']
  · unfold ksuPsi ksuRPerp ksuRPerpSq ksuGnomPsi
    rw [hyp, hy0, hyq]
    have h1 : ksuGnomScale y ^ 2 + (ksuGnomScale y * (-s * y 1 + c * y 2)) ^ 2 =
        ksuGnomScale y ^ 2 * (1 + (-s * y 1 + c * y 2) ^ 2) := by ring
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
    have h2 : ksuGnomScale y * (c * y 1 + s * y 2) /
        (ksuGnomScale y * Real.sqrt (1 + (-s * y 1 + c * y 2) ^ 2)) =
        (c * y 1 + s * y 2) / Real.sqrt (1 + (-s * y 1 + c * y 2) ^ 2) :=
      mul_div_mul_left _ _ hs.ne'
    rw [h2]; simp

/-- Measure-preserving splitting `R3 ≃ᵐ ℝ × Rd 2` separating `t = y 0` from `u = (y 1, y 2)`. -/
private def r3SplitEquiv : R3 ≃ᵐ ℝ × Rd 2 :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

private lemma measurePreserving_r3SplitEquiv :
    MeasurePreserving r3SplitEquiv (volume : Measure R3)
      ((volume : Measure ℝ).prod (volume : Measure (Rd 2))) := by
  unfold r3SplitEquiv
  have h1 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
      (volume : Measure R3) (volume : Measure (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have h2 : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
      (volume : Measure (Fin 3 → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))
      ((volume : Measure ℝ).prod (volume : Measure (Rd 2))) :=
    (MeasurePreserving.id volume).prod (PiLp.volume_preserving_toLp (Fin 2))
  exact h3.comp (h2.comp h1)

private lemma r3SplitEquiv_symm_apply (p : ℝ × Rd 2) :
    r3SplitEquiv.symm p = mkR3 p.1 (p.2 0) (p.2 1) := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl

private lemma integral_r3_eq_iterated_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : R3 → E} (hf : Integrable f volume) :
    ∫ y : R3, f y = ∫ u : Rd 2, ∫ t : ℝ, f (mkR3 t (u 0) (u 1)) := by
  have h1 : ∫ y : R3, f y = ∫ p : ℝ × Rd 2, f (r3SplitEquiv.symm p)
      ∂((volume : Measure ℝ).prod (volume : Measure (Rd 2))) :=
    (measurePreserving_r3SplitEquiv.symm.integral_comp' (g := f)).symm
  rw [h1]
  have hf_p : Integrable (fun p : ℝ × Rd 2 => f (r3SplitEquiv.symm p))
      ((volume : Measure ℝ).prod (volume : Measure (Rd 2))) :=
    (measurePreserving_r3SplitEquiv.symm.integrable_comp_emb
      r3SplitEquiv.symm.measurableEmbedding).mpr hf
  rw [MeasureTheory.integral_prod_symm _ hf_p]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only; rw [r3SplitEquiv_symm_apply]

/-- **2D Continuous Compactly-Supported Fourier Injectivity:**
If `g : Rd 2 → ℝ` is continuous and vanishes outside `closedBall 0 U₀`, and
`∫ u, g u * exp(-i ξ (-s u₀ + c u₁)) = 0` for all `c² + s² = 1` and `ξ : ℝ`, then `g = 0`. -/
private lemma fourier_2d_slice_injective {U₀ : ℝ} {g : Rd 2 → ℝ} (hg : Continuous g)
    (hsupp : ∀ u : Rd 2, U₀ < ‖u‖ → g u = 0)
    (hzero : ∀ c s ξ : ℝ, c ^ 2 + s ^ 2 = 1 →
      ∫ u : Rd 2, (g u : ℂ) * Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) =
        0) :
    ∀ u : Rd 2, g u = 0 := by
  let gc : Rd 2 → ℂ := fun u => (g u : ℂ)
  have hgc : Continuous gc := Complex.continuous_ofReal.comp hg
  have hcs : HasCompactSupport gc :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Rd 2) U₀)
      fun u hu => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      exact hu (by dsimp only [gc]; rw [hsupp u hgt, Complex.ofReal_zero])
  have hint : Integrable gc volume := hgc.integrable_of_hasCompactSupport hcs
  have hL2 : MemLp gc 2 volume := hgc.memLp_of_hasCompactSupport hcs
  have hF0 : ∀ η : Rd 2, 𝓕 gc η = 0 := by
    intro η
    rw [Real.fourier_eq']
    by_cases hη : η = 0
    · subst hη
      have h1 := hzero 1 0 0 (by norm_num)
      convert h1 using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp [gc]
    · have hηn : 0 < ‖η‖ := norm_pos_iff.mpr hη
      set c : ℝ := η 1 / ‖η‖
      set s : ℝ := -η 0 / ‖η‖
      set ξ : ℝ := 2 * Real.pi * ‖η‖
      have hnorm2 : η 0 ^ 2 + η 1 ^ 2 = ‖η‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      have hcs_eq : c ^ 2 + s ^ 2 = 1 := by
        dsimp only [c, s]; field_simp [hηn.ne']; linarith only [hnorm2]
      have h1 := hzero c s ξ hcs_eq
      convert h1 using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      have hinner : ⟪u, η⟫ = u 0 * η 0 + u 1 * η 1 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
        simp [mul_comm]
      have hexp : ((-2 * Real.pi * ⟪u, η⟫ : ℝ) : ℂ) * Complex.I =
          -Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ) := by
        rw [hinner]; dsimp only [c, s, ξ]
        have hr : -2 * Real.pi * (u 0 * η 0 + u 1 * η 1) =
            -(2 * Real.pi * ‖η‖ * (-(-η 0 / ‖η‖) * u 0 + η 1 / ‖η‖ * u 1)) := by
          field_simp [hηn.ne']
        calc ((-2 * Real.pi * (u 0 * η 0 + u 1 * η 1) : ℝ) : ℂ) * Complex.I
            = ((-(2 * Real.pi * ‖η‖ * (-(-η 0 / ‖η‖) * u 0 + η 1 / ‖η‖ * u 1)) : ℝ) : ℂ) *
                Complex.I := by rw [hr]
          _ = _ := by push_cast; ring
      dsimp only
      rw [smul_eq_mul, hexp, mul_comm]
  have hLp_F0 : (𝓕 (hL2.toLp gc) : Lp ℂ 2 (volume : Measure (Rd 2))) = 0 := by
    apply Lp.ext
    filter_upwards [fourier_ae_eq_L2_Rd hint hL2,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Rd 2)))] with η h1 h2
    rw [← h1, hF0 η, h2]; rfl
  have hLp0 : hL2.toLp gc = 0 := by
    apply (Lp.fourierTransformₗᵢ (Rd 2) ℂ).injective
    rw [map_zero]; exact hLp_F0
  have hae0 : gc =ᵐ[volume] (0 : Rd 2 → ℂ) := by
    filter_upwards [hL2.coeFn_toLp, Lp.ext_iff.mp hLp0,
      Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure (Rd 2)))] with u h1 h2 h3
    rw [← h1, h2, h3]
  have heq0 : gc = 0 := (hgc.ae_eq_iff_eq volume continuous_zero).mp hae0
  intro u
  have h := congrFun heq0 u
  exact Complex.ofReal_eq_zero.mp h

private lemma integral_finset_sum_ksu {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have hft : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : ∀ (u : Finset ι), (∀ i ∈ u, Integrable (f i) μ) →
        Integrable (fun x => ∑ i ∈ u, f i x) μ := by
      intro u
      induction u using Finset.induction_on with
      | empty => intro _; simp only [Finset.sum_empty]; exact integrable_zero _ _ _
      | @insert b u hb ihu =>
        intro hu
        have h1 := (hu b (Finset.mem_insert_self b u)).add
          (ihu fun i hi => hu i (Finset.mem_insert_of_mem hi))
        refine h1.congr (Filter.Eventually.of_forall fun x => ?_)
        change f b x + ∑ i ∈ u, f i x = ∑ i ∈ insert b u, f i x
        exact (Finset.sum_insert (f := fun i => f i x) hb).symm
    have hsum_t := hsum_int t hft
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x :=
      funext fun x => Finset.sum_insert ha
    rw [heq, integral_add hfa hsum_t, ih hft, Finset.sum_insert ha]

/-- **1D Continuous Compactly-Supported Moment Injectivity (Weierstrass):**
If `f : ℝ → ℝ` is continuous, vanishes outside `[-T₀, T₀]`, and `∫ t, f t * t^n = 0` for all
`n : ℕ`, then `f = 0`. -/
private lemma moment_1d_injective {T₀ : ℝ} (hT₀ : 0 < T₀) {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ t : ℝ, T₀ < |t| → f t = 0)
    (hmom : ∀ n : ℕ, ∫ t : ℝ, f t * t ^ n = 0) :
    ∀ t : ℝ, f t = 0 := by
  have hset_eq : ∀ g : ℝ → ℝ, (∫ t : ℝ, f t * g t) = ∫ t in Set.Icc (-T₀) T₀, f t * g t := by
    intro g
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T₀) T₀)
      (f := fun t => f t * g t) fun t ht => ?_).symm
    have hgt : T₀ < |t| := by
      rw [Set.mem_Icc] at ht; push Not at ht
      by_cases h1 : -T₀ ≤ t
      · rw [abs_of_nonneg (by linarith [ht h1])]; exact ht h1
      · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
    rw [hsupp t hgt, zero_mul]
  have hpoly : ∀ P : Polynomial ℝ, ∫ t in Set.Icc (-T₀) T₀, f t * P.eval t = 0 := by
    intro P
    rw [← hset_eq]
    have hcs : ∀ k : ℕ, HasCompactSupport (fun t : ℝ => f t * (P.coeff k * t ^ k)) := fun k =>
      HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T₀) (b := T₀))
        fun t ht => by
        by_contra hnot
        have hgt : T₀ < |t| := by
          rw [Set.mem_Icc] at hnot; push Not at hnot
          by_cases h1 : -T₀ ≤ t
          · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
          · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
        exact ht (by dsimp only; rw [hsupp t hgt, zero_mul])
    have heval : (fun t : ℝ => f t * P.eval t) =
        fun t => ∑ k ∈ Finset.range (P.natDegree + 1), f t * (P.coeff k * t ^ k) :=
      funext fun t => by
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    rw [heval, integral_finset_sum_ksu (Finset.range (P.natDegree + 1))
      (f := fun k t => f t * (P.coeff k * t ^ k)) fun k _ =>
      (hf.mul (continuous_const.mul (continuous_pow k))).integrable_of_hasCompactSupport (hcs k)]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hpull : (fun t : ℝ => f t * (P.coeff k * t ^ k)) = fun t => P.coeff k * (f t * t ^ k) :=
      funext fun t => by ring
    rw [hpull, integral_const_mul, hmom k, mul_zero]
  have hsq0 : ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 = 0 := by
    have hnn : 0 ≤ ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _
    apply le_antisymm _ hnn
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    have hMf_nn : 0 ≤ ∫ t in Set.Icc (-T₀) T₀, |f t| :=
      setIntegral_nonneg measurableSet_Icc fun _ _ => abs_nonneg _
    set M_f : ℝ := (∫ t in Set.Icc (-T₀) T₀, |f t|) + 1
    have hMf_pos : 0 < M_f := by linarith only [hMf_nn]
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-T₀) T₀ f hf.continuousOn
      (ε / M_f) (div_pos hε hMf_pos)
    have hsub : ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 =
        ∫ t in Set.Icc (-T₀) T₀, f t * (f t - P.eval t) := by
      have hi1 : IntegrableOn (fun t => f t * f t) (Set.Icc (-T₀) T₀) volume :=
        (hf.mul hf).continuousOn.integrableOn_compact isCompact_Icc
      have hi2 : IntegrableOn (fun t => f t * P.eval t) (Set.Icc (-T₀) T₀) volume :=
        (hf.mul P.continuous).continuousOn.integrableOn_compact isCompact_Icc
      have h1 : ∫ t in Set.Icc (-T₀) T₀, f t * (f t - P.eval t) =
          (∫ t in Set.Icc (-T₀) T₀, f t * f t) - ∫ t in Set.Icc (-T₀) T₀, f t * P.eval t := by
        rw [← integral_sub hi1 hi2]
        exact setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
      rw [h1, hpoly P, sub_zero]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ => by ring
    rw [hsub]
    have hi_l : IntegrableOn (fun t => f t * (f t - P.eval t)) (Set.Icc (-T₀) T₀) volume :=
      (hf.mul (hf.sub P.continuous)).continuousOn.integrableOn_compact isCompact_Icc
    have hi_r : IntegrableOn (fun t => (ε / M_f) * |f t|) (Set.Icc (-T₀) T₀) volume :=
      (hf.abs.continuousOn.integrableOn_compact isCompact_Icc).const_mul _
    calc ∫ t in Set.Icc (-T₀) T₀, f t * (f t - P.eval t)
        ≤ ∫ t in Set.Icc (-T₀) T₀, (ε / M_f) * |f t| :=
          setIntegral_mono_on hi_l hi_r measurableSet_Icc fun t ht => by
            have h1 : f t * (f t - P.eval t) ≤ |f t * (f t - P.eval t)| := le_abs_self _
            rw [abs_mul, abs_sub_comm] at h1
            have h2 := (hP t ht).le
            calc f t * (f t - P.eval t) ≤ |f t| * |P.eval t - f t| := h1
              _ ≤ |f t| * (ε / M_f) := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
              _ = (ε / M_f) * |f t| := mul_comm _ _
      _ = (ε / M_f) * (∫ t in Set.Icc (-T₀) T₀, |f t|) := integral_const_mul _ _
      _ ≤ (ε / M_f) * M_f := mul_le_mul_of_nonneg_left (by dsimp only [M_f]; linarith)
            (div_pos hε hMf_pos).le
      _ = ε := div_mul_cancel₀ ε hMf_pos.ne'
  have hsq_full : ∫ t : ℝ, (f t) ^ 2 = 0 := by
    have h1 := hset_eq f
    have h2 : ∫ t : ℝ, (f t) ^ 2 = ∫ t in Set.Icc (-T₀) T₀, (f t) ^ 2 := by
      have h3 : (fun t => (f t) ^ 2) = fun t => f t * f t := funext fun t => sq _
      rw [h3, hset_eq f]
    rw [h2, hsq0]
  have hcs2 : HasCompactSupport (fun t : ℝ => (f t) ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T₀) (b := T₀))
      fun t ht => by
      by_contra hnot
      have hgt : T₀ < |t| := by
        rw [Set.mem_Icc] at hnot; push Not at hnot
        by_cases h1 : -T₀ ≤ t
        · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
        · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
      exact ht (by dsimp only; rw [hsupp t hgt]; simp)
  have hae0 : (fun t : ℝ => (f t) ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      ((hf.pow 2).integrable_of_hasCompactSupport hcs2)).mp hsq_full
  have heq0 : (fun t : ℝ => (f t) ^ 2) = 0 :=
    ((hf.pow 2).ae_eq_iff_eq volume continuous_zero).mp hae0
  intro t
  have h := congrFun heq0 t
  exact sq_eq_zero_iff.mp h

/-- **Gnomonic Holomorphic-Moment × Transverse-Fourier Inversion Theorem:**
If `g : R3 → ℝ` is continuous, supported inside `closedBall 0 R` (`2 R < L < 2 m < 2 a`), and
`∫_{Q_L} g(x) (a - x 0)⁻¹ z(x)^n exp(-i ξ p(x)) = 0` for all `n : ℕ`, `c² + s² = 1`, `ξ : ℝ`,
then `g = 0` everywhere on `ℝ³`! -/
private lemma ksu_gnomonic_moment_fourier_injective {R L a m : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    (hm : 0 < m) (hmL : L / 2 < m) (hma : m < a) {g : R3 → ℝ} (hg : Continuous g)
    (hsupp : ∀ x : R3, R < ‖x‖ → g x = 0)
    (hdata : ∀ (n : ℕ) (c s ξ : ℝ), c ^ 2 + s ^ 2 = 1 →
      ∫ x in boxSetND e3 L, (g x : ℂ) * (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ)) = 0) :
    ∀ x : R3, g x = 0 := by
  have haR : 0 < a - R := by linarith
  -- Define pulled-back real density F(t, u) = g(Ψ_a(t, u)) * e^{2t} / (1 + u₀² + u₁²)
  let F : ℝ → Rd 2 → ℝ := fun t u =>
    g (ksuGnomonic a (mkR3 t (u 0) (u 1))) * (Real.exp (2 * t) / (1 + u 0 ^ 2 + u 1 ^ 2))
  -- Compact support bounds T₀, U₀ for F
  set T₀ : ℝ := max (|Real.log (a - R)|) (|Real.log (a + R)|) + 1
  set U₀ : ℝ := 2 * R / (a - R) + 1
  have hT₀_pos : 0 < T₀ := by positivity
  have hU₀_pos : 0 < U₀ := by positivity
  have hF_supp_t : ∀ (t : ℝ) (u : Rd 2), T₀ < |t| → F t u = 0 := by
    intro t u ht
    dsimp only [F]
    suffices hgt : R < ‖ksuGnomonic a (mkR3 t (u 0) (u 1))‖ by rw [hsupp _ hgt, zero_mul]
    by_contra hle; push Not at hle
    set x := ksuGnomonic a (mkR3 t (u 0) (u 1))
    have hnorm_disp : Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) = Real.exp t := by
      have hinv := congrArg (fun z : R3 => z 0) (ksuGnomonicInv_ksuGnomonic a (mkR3 t (u 0) (u 1)))
      unfold ksuGnomonicInv at hinv
      rw [mkR3_apply_0, mkR3_apply_0] at hinv
      have hpos : 0 < Real.sqrt ((a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2) :=
        Real.sqrt_pos.mpr (by have := ksuGnomonic_first_lt a (mkR3 t (u 0) (u 1)); positivity)
      rw [← Real.exp_log hpos, hinv]
    have hx_sub : ‖x - mkR3 a 0 0‖ = Real.exp t := by
      rw [← hnorm_disp]
      have hsq : ‖x - mkR3 a 0 0‖ ^ 2 = (a - x 0) ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, sub_zero,
          Real.norm_eq_abs, sq_abs]; ring
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    have ha_norm : ‖mkR3 a 0 0‖ = a := by
      have hsq : ‖mkR3 a 0 0‖ ^ 2 = a ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, Real.norm_eq_abs, sq_abs]
      nlinarith only [hsq, norm_nonneg (mkR3 a 0 0), hm, hma]
    have hlo : a - R ≤ Real.exp t := by
      have h2 := norm_sub_norm_le (mkR3 a 0 0) x
      rw [norm_sub_rev, ha_norm, hx_sub] at h2; linarith only [h2, hle]
    have hhi : Real.exp t ≤ a + R := by
      have h2 := norm_sub_le x (mkR3 a 0 0)
      rw [ha_norm, hx_sub] at h2; linarith only [h2, hle]
    have hlt1 : Real.log (a - R) ≤ t := by
      have h := Real.log_le_log haR hlo; rwa [Real.log_exp] at h
    have hlt2 : t ≤ Real.log (a + R) := by
      have h := Real.log_le_log (Real.exp_pos t) hhi; rwa [Real.log_exp] at h
    have habs : |t| ≤ max (|Real.log (a - R)|) (|Real.log (a + R)|) := by
      rw [abs_le]; constructor
      · have h1 : -|Real.log (a - R)| ≤ Real.log (a - R) := neg_abs_le _
        linarith only [h1, hlt1, le_max_left (|Real.log (a - R)|) (|Real.log (a + R)|)]
      · have h2 : Real.log (a + R) ≤ |Real.log (a + R)| := le_abs_self _
        linarith only [h2, hlt2, le_max_right (|Real.log (a - R)|) (|Real.log (a + R)|)]
    dsimp only [T₀] at ht; linarith only [habs, ht]
  have hF_supp_u : ∀ (t : ℝ) (u : Rd 2), U₀ < ‖u‖ → F t u = 0 := by
    intro t u hu
    dsimp only [F]
    suffices hgt : R < ‖ksuGnomonic a (mkR3 t (u 0) (u 1))‖ by rw [hsupp _ hgt, zero_mul]
    by_contra hle; push Not at hle
    set x := ksuGnomonic a (mkR3 t (u 0) (u 1))
    have hx_coord : ∀ j : Fin 3, |x j| ≤ R := fun j =>
      (PiLp.norm_apply_le x j).trans hle
    have hden : a - R ≤ a - x 0 := by
      have h0 := (abs_le.mp (hx_coord 0)).2; linarith only [h0]
    have hu0 : u 0 = x 1 / (a - x 0) := by
      have hinv := congrArg (fun z : R3 => z 1) (ksuGnomonicInv_ksuGnomonic a (mkR3 t (u 0) (u 1)))
      unfold ksuGnomonicInv at hinv
      rw [mkR3_apply_1, mkR3_apply_1] at hinv; exact hinv.symm
    have hu1 : u 1 = x 2 / (a - x 0) := by
      have hinv := congrArg (fun z : R3 => z 2) (ksuGnomonicInv_ksuGnomonic a (mkR3 t (u 0) (u 1)))
      unfold ksuGnomonicInv at hinv
      rw [mkR3_apply_2, mkR3_apply_2] at hinv; exact hinv.symm
    have hden_pos : 0 < a - x 0 := lt_of_lt_of_le haR hden
    have h0_le : |u 0| ≤ R / (a - R) := by
      rw [hu0, abs_div, abs_of_pos hden_pos]
      exact div_le_div₀ hR.le (hx_coord 1) haR hden
    have h1_le : |u 1| ≤ R / (a - R) := by
      rw [hu1, abs_div, abs_of_pos hden_pos]
      exact div_le_div₀ hR.le (hx_coord 2) haR hden
    have hun : ‖u‖ ≤ 2 * R / (a - R) := by
      have hsq : ‖u‖ ^ 2 ≤ (2 * R / (a - R)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        have s0 : u 0 ^ 2 ≤ (R / (a - R)) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0_le 2
        have s1 : u 1 ^ 2 ≤ (R / (a - R)) ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1_le 2
        have h4 : (2 * R / (a - R)) ^ 2 = 4 * (R / (a - R)) ^ 2 := by ring
        rw [h4]; nlinarith only [s0, s1, sq_nonneg (R / (a - R))]
      have h2r_nn : 0 ≤ 2 * R / (a - R) := div_nonneg (by linarith only [hR]) haR.le
      nlinarith only [hsq, norm_nonneg u, h2r_nn]
    dsimp only [U₀] at hu; linarith only [hun, hu]
  have hF_cont : Continuous (fun p : ℝ × Rd 2 => F p.1 p.2) := by
    have hmk : Continuous (fun p : ℝ × Rd 2 => mkR3 p.1 (p.2 0) (p.2 1)) := by
      have h1 : (fun p : ℝ × Rd 2 => mkR3 p.1 (p.2 0) (p.2 1)) =
          (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm ∘
          fun p : ℝ × Rd 2 => ![p.1, p.2 0, p.2 1] := by
        ext p i; fin_cases i <;> simp [mkR3]
      rw [h1]
      refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
      rw [continuous_pi_iff]; intro i
      fin_cases i
      · exact continuous_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
    have hden_c : Continuous (fun p : ℝ × Rd 2 => 1 + p.2 0 ^ 2 + p.2 1 ^ 2) :=
      (continuous_const.add (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        continuous_snd).pow 2)).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd).pow 2)
    exact (hg.comp ((continuous_ksuGnomonic a).comp hmk)).mul
      ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).div hden_c
        fun p => by positivity)
  -- Pull back hdata via integral_image_eq_integral_abs_det_fderiv_smul + r3SplitEquiv!
  have hdata_pull : ∀ (n : ℕ) (c s ξ : ℝ), c ^ 2 + s ^ 2 = 1 →
      ∫ u : Rd 2,
        (∫ t : ℝ, (F t u : ℂ) * ((t : ℂ) - Complex.I * (ksuGnomPsi c s u : ℂ)) ^ n) *
          Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) = 0 := by
    intro n c s ξ hcs
    let G_x : R3 → ℂ := fun x => (g x : ℂ) * (((a - x 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s x ^ n *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s x : ℂ))
    have hHa_eq : ∫ x in {x : R3 | x 0 < a}, G_x x = 0 := by
      have hsub : boxSetND e3 L ⊆ {x : R3 | x 0 < a} := fun x hx => by
        have h0 := (mem_boxSetND_e3_iff.mp hx 0).2
        change x 0 < a; linarith only [h0, hmL, hma]
      have hzero_out : ∀ x ∈ {x : R3 | x 0 < a}, x ∉ boxSetND e3 L → G_x x = 0 := fun x _ hnot => by
        have hgt : R < ‖x‖ := by
          by_contra hle; push Not at hle
          exact hnot (closedBall_subset_boxSetND hRL e3
            (by rwa [Metric.mem_closedBall, dist_zero_right]))
        dsimp only [G_x]; rw [hsupp x hgt, Complex.ofReal_zero]; ring
      have hopen_ha : NullMeasurableSet {x : R3 | x 0 < a} volume :=
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
          continuous_const).measurableSet.nullMeasurableSet
      rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hopen_ha hsub
        (Filter.Eventually.of_forall fun x hx => hzero_out x hx.1 hx.2)]
      exact hdata n c s ξ hcs
    have hcov : ∫ y : R3, |(matCLM3 (ksuGnomMat y)).det| • G_x (ksuGnomonic a y) = 0 := by
      have h1 := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure R3))
        MeasurableSet.univ (fun y _ => (hasFDerivAt_ksuGnomonic a y).hasFDerivWithinAt)
        (ksuGnomonic_injective a).injOn G_x
      rw [ksuGnomonic_image_univ, setIntegral_univ] at h1
      rw [← h1, hHa_eq]
    -- Show pulled-back integrand agrees pointwise with F(t, u) * (t - i ψ(u))^n * exp(-i ξ p(u))
    let H_y : R3 → ℂ := fun y =>
      (F (y 0) (WithLp.toLp 2 ![y 1, y 2]) : ℂ) *
        ((y 0 : ℂ) - Complex.I * (ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) : ℂ)) ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * y 1 + c * y 2 : ℝ) : ℂ))
    have hH_eq : ∀ y : R3, |(matCLM3 (ksuGnomMat y)).det| • G_x (ksuGnomonic a y) = H_y y := by
      intro y
      rw [abs_det_matCLM3_ksuGnomMat, Complex.real_smul]
      by_cases hRle : ‖ksuGnomonic a y‖ ≤ R
      · have hx0 : |ksuGnomonic a y 0| < m :=
          lt_of_le_of_lt ((PiLp.norm_apply_le _ 0).trans hRle) (by linarith)
        obtain ⟨hlog, hp, hpsi⟩ := ksuGnomonic_pullbacks hm hma (c := c) (s := s) hx0
        have hmk : mkR3 (y 0) ((WithLp.toLp 2 ![y 1, y 2]) 0)
            ((WithLp.toLp 2 ![y 1, y 2]) 1) = y := by
          ext i; fin_cases i <;> simp [mkR3, WithLp.ofLp_toLp]
        have hs := ksuGnomScale_pos y
        have hD2 := ksuGnomDen_sq y
        have hjac : ksuGnomScale y ^ 3 * (a - ksuGnomonic a y 0)⁻¹ =
            Real.exp (2 * y 0) / (1 + y 1 ^ 2 + y 2 ^ 2) := by
          rw [ksuGnomonic_apply_0]
          have h1 : a - (a - ksuGnomScale y) = ksuGnomScale y := by ring
          rw [h1]; unfold ksuGnomScale
          have h2 : Real.exp (y 0) ^ 2 = Real.exp (2 * y 0) := by
            rw [← Real.exp_nat_mul]; simp
          rw [← hD2, ← h2]
          field_simp [(ksuGnomDen_pos y).ne', (Real.exp_pos (y 0)).ne']
        dsimp only [G_x, H_y, F]
        rw [hmk]; unfold ksuZ
        rw [hlog, hp, hpsi]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcast : ((ksuGnomScale y ^ 3 : ℝ) : ℂ) *
            ((g (ksuGnomonic a y) : ℂ) * (((a - ksuGnomonic a y 0)⁻¹ : ℝ) : ℂ)) =
            ((g (ksuGnomonic a y) * (Real.exp (2 * y 0) / (1 + y 1 ^ 2 + y 2 ^ 2)) : ℝ) : ℂ) := by
          rw [← hjac]; push_cast; ring
        calc ((ksuGnomScale y ^ 3 : ℝ) : ℂ) *
              ((g (ksuGnomonic a y) : ℂ) * (((a - ksuGnomonic a y 0)⁻¹ : ℝ) : ℂ) *
                ((y 0 : ℂ) - Complex.I * (ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) : ℂ)) ^ n *
                Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * y 1 + c * y 2 : ℝ) : ℂ)))
            = (((ksuGnomScale y ^ 3 : ℝ) : ℂ) *
                ((g (ksuGnomonic a y) : ℂ) * (((a - ksuGnomonic a y 0)⁻¹ : ℝ) : ℂ))) *
                ((y 0 : ℂ) - Complex.I * (ksuGnomPsi c s (WithLp.toLp 2 ![y 1, y 2]) : ℂ)) ^ n *
                Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * y 1 + c * y 2 : ℝ) : ℂ)) := by ring
          _ = _ := by rw [hcast]
      · push Not at hRle
        have hmk : mkR3 (y 0) ((WithLp.toLp 2 ![y 1, y 2]) 0)
            ((WithLp.toLp 2 ![y 1, y 2]) 1) = y := by
          ext i; fin_cases i <;> simp [mkR3, WithLp.ofLp_toLp]
        dsimp only [G_x, H_y, F]; rw [hmk, hsupp _ hRle, zero_mul, Complex.ofReal_zero]; ring
    have hH_cont : Continuous H_y := by
      have hu_c : Continuous (fun y : R3 => (WithLp.toLp 2 ![y 1, y 2] : Rd 2)) := by
        refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).symm.continuous.comp ?_
        rw [continuous_pi_iff]; intro i; fin_cases i
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
        · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
      have hpsi_c : Continuous (ksuGnomPsi c s) := by
        unfold ksuGnomPsi
        have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
        have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
        exact continuous_const.sub (Real.continuous_arctan.comp
          (((continuous_const.mul h0).add (continuous_const.mul h1)).div
            (Real.continuous_sqrt.comp (continuous_const.add
              (((continuous_const.mul h0).add (continuous_const.mul h1)).pow 2)))
            fun u => (Real.sqrt_pos.mpr (by positivity)).ne'))
      have hF_y : Continuous (fun y : R3 => F (y 0) (WithLp.toLp 2 ![y 1, y 2])) :=
        hF_cont.comp ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.prodMk hu_c)
      exact ((Complex.continuous_ofReal.comp hF_y).mul
        (((Complex.continuous_ofReal.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp (hpsi_c.comp hu_c)))).pow n)).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).add
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))))
    have hH_cs : HasCompactSupport H_y := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : R3) (T₀ + U₀)) fun y hy => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have h1 : |y 0| ≤ T₀ → ‖(WithLp.toLp 2 ![y 1, y 2] : Rd 2)‖ ≤ U₀ → False := fun ht hu => by
        have hsq : ‖y‖ ^ 2 ≤ (T₀ + U₀) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
          have husq : ‖(WithLp.toLp 2 ![y 1, y 2] : Rd 2)‖ ^ 2 = y 1 ^ 2 + y 2 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [Real.norm_eq_abs, sq_abs]
          have htu : y 0 ^ 2 ≤ T₀ ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
          have hu2 : y 1 ^ 2 + y 2 ^ 2 ≤ U₀ ^ 2 := by
            rw [← husq]; exact pow_le_pow_left₀ (norm_nonneg _) hu 2
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith only [htu, hu2, hT₀_pos, hU₀_pos]
        nlinarith only [hsq, hgt, norm_nonneg y, hT₀_pos, hU₀_pos]
      by_cases ht : T₀ < |y 0|
      · exact hy (by dsimp only [H_y]; rw [hF_supp_t _ _ ht, Complex.ofReal_zero]; ring)
      · push Not at ht
        have hu : U₀ < ‖(WithLp.toLp 2 ![y 1, y 2] : Rd 2)‖ := by
          by_contra hule; push Not at hule; exact h1 ht hule
        exact hy (by dsimp only [H_y]; rw [hF_supp_u _ _ hu, Complex.ofReal_zero]; ring)
    have hH_int : Integrable H_y volume := hH_cont.integrable_of_hasCompactSupport hH_cs
    have hsplit := integral_r3_eq_iterated_prod hH_int
    have hzero_H : ∫ y : R3, H_y y = 0 := by
      rw [← hcov]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => (hH_eq y).symm)
    rw [hzero_H] at hsplit
    rw [hsplit]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    have heq_t : ∀ t : ℝ, H_y (mkR3 t (u 0) (u 1)) =
        ((F t u : ℂ) * ((t : ℂ) - Complex.I * (ksuGnomPsi c s u : ℂ)) ^ n) *
          Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) := fun t => by
      dsimp only [H_y]
      have hu2 : (WithLp.toLp 2 ![mkR3 t (u 0) (u 1) 1, mkR3 t (u 0) (u 1) 2] : Rd 2) = u := by
        ext i; fin_cases i <;> simp [mkR3, WithLp.ofLp_toLp]
      rw [hu2, mkR3_apply_0, mkR3_apply_1, mkR3_apply_2]
    simp_rw [heq_t]
    exact (integral_mul_const _ _).symm
  -- Strong induction on n : ℕ showing ∀ u : Rd 2, ∫ t : ℝ, F t u * t ^ n = 0!
  have hmom_all : ∀ (n : ℕ) (u : Rd 2), ∫ t : ℝ, F t u * t ^ n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      let M_n : Rd 2 → ℝ := fun u => ∫ t : ℝ, F t u * t ^ n
      have hMn_cont : Continuous M_n := by
        have hIcc : ∀ u : Rd 2, M_n u = ∫ t in Set.Icc (-T₀) T₀, F t u * t ^ n := fun u => by
          dsimp only [M_n]
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T₀) T₀)
            (f := fun t => F t u * t ^ n) fun t ht => ?_).symm
          have hgt : T₀ < |t| := by
            rw [Set.mem_Icc] at ht; push Not at ht
            by_cases h1 : -T₀ ≤ t
            · rw [abs_of_nonneg (by linarith [ht h1])]; exact ht h1
            · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
          rw [hF_supp_t t u hgt, zero_mul]
        rw [funext hIcc]
        -- Continuous parametric integral over compact [-T₀, T₀]
        have hcomp_K : IsCompact (Set.Icc (-T₀) T₀ ×ˢ Metric.closedBall (0 : Rd 2) U₀) :=
          isCompact_Icc.prod (isCompact_closedBall 0 U₀)
        obtain ⟨B, hB⟩ := hcomp_K.exists_bound_of_continuousOn
          ((hF_cont.mul ((continuous_pow n).comp continuous_fst)).continuousOn)
        set B_nn : ℝ := max B 0
        refine continuous_of_dominated (bound := fun _ : ℝ => B_nn) ?_ ?_ ?_ ?_
        · intro u
          exact ((hF_cont.comp (continuous_id.prodMk continuous_const)).mul
            (continuous_pow n)).aestronglyMeasurable
        · intro u
          refine (ae_restrict_mem measurableSet_Icc).mono fun t ht => ?_
          by_cases hu : ‖u‖ ≤ U₀
          · have hmem : (t, u) ∈ Set.Icc (-T₀) T₀ ×ˢ Metric.closedBall (0 : Rd 2) U₀ :=
              ⟨ht, by rwa [Metric.mem_closedBall, dist_zero_right]⟩
            exact (hB (t, u) hmem).trans (le_max_left _ _)
          · push Not at hu
            rw [hF_supp_u t u hu, zero_mul, norm_zero]; exact le_max_right _ _
        · exact continuous_const.continuousOn.integrableOn_compact isCompact_Icc
        · refine Filter.Eventually.of_forall fun t => ?_
          exact (hF_cont.comp (continuous_const.prodMk continuous_id)).mul continuous_const
      have hMn_supp : ∀ u : Rd 2, U₀ < ‖u‖ → M_n u = 0 := fun u hu => by
        dsimp only [M_n]; simp_rw [hF_supp_u _ u hu, zero_mul]; exact integral_zero _ _
      have hMn_slice : ∀ c s ξ : ℝ, c ^ 2 + s ^ 2 = 1 →
          ∫ u : Rd 2, (M_n u : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * ((-s * u 0 + c * u 1 : ℝ) : ℂ)) = 0 := by
        intro c s ξ hcs
        have h1 := hdata_pull n c s ξ hcs
        rw [← h1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
        dsimp only
        congr 1
        have hexp : ∀ t : ℝ, (F t u : ℂ) * ((t : ℂ) - Complex.I * (ksuGnomPsi c s u : ℂ)) ^ n =
            ∑ k ∈ Finset.range (n + 1),
              ((n.choose k : ℂ) * (-Complex.I * (ksuGnomPsi c s u : ℂ)) ^ (n - k)) *
                ((F t u * t ^ k : ℝ) : ℂ) := fun t => by
          rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hneg : -(Complex.I * (ksuGnomPsi c s u : ℂ)) =
              -Complex.I * (ksuGnomPsi c s u : ℂ) := by ring
          rw [hneg]; push_cast; ring
        simp_rw [hexp]
        have hint_k : ∀ k ∈ Finset.range (n + 1), Integrable (fun t : ℝ =>
            ((n.choose k : ℂ) * (-Complex.I * (ksuGnomPsi c s u : ℂ)) ^ (n - k)) *
              ((F t u * t ^ k : ℝ) : ℂ)) volume := fun k _ => by
          have hc_k : Continuous (fun t : ℝ => F t u * t ^ k) :=
            (hF_cont.comp (continuous_id.prodMk continuous_const)).mul (continuous_pow k)
          have hcs_k : HasCompactSupport (fun t : ℝ => F t u * t ^ k) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T₀) (b := T₀))
              fun t ht => by
              by_contra hnot
              have hgt : T₀ < |t| := by
                rw [Set.mem_Icc] at hnot; push Not at hnot
                by_cases h1 : -T₀ ≤ t
                · rw [abs_of_nonneg (by linarith [hnot h1])]; exact hnot h1
                · push Not at h1; rw [abs_of_neg (by linarith)]; linarith
              exact ht (by dsimp only; rw [hF_supp_t t u hgt, zero_mul])
          exact ((Complex.continuous_ofReal.comp hc_k).integrable_of_hasCompactSupport
            (hcs_k.comp_left Complex.ofReal_zero)).const_mul _
        rw [integral_finset_sum_ksu _ hint_k, Finset.sum_range_succ]
        have hlt_zero : ∑ k ∈ Finset.range n, ∫ t : ℝ,
            ((n.choose k : ℂ) * (-Complex.I * (ksuGnomPsi c s u : ℂ)) ^ (n - k)) *
              ((F t u * t ^ k : ℝ) : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun k hk => ?_
          rw [integral_const_mul, integral_complex_ofReal, ih k (Finset.mem_range.mp hk) u,
            Complex.ofReal_zero, mul_zero]
        rw [hlt_zero, zero_add, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one]
        simp_rw [one_mul]
        rw [integral_complex_ofReal]
      exact fourier_2d_slice_injective hMn_cont hMn_supp hMn_slice
  -- Weierstrass in t for each fixed u : Rd 2 gives F t u = 0 everywhere!
  have hF_zero : ∀ (t : ℝ) (u : Rd 2), F t u = 0 := fun t u =>
    moment_1d_injective hT₀_pos (hF_cont.comp (continuous_id.prodMk continuous_const))
      (fun τ hτ => hF_supp_t τ u hτ) (fun n => hmom_all n u) t
  -- Pull back to g x = 0 for all x : R3!
  intro x
  by_cases hx : ‖x‖ ≤ R
  · have hx0 : x 0 < a := lt_of_le_of_lt ((le_abs_self _).trans ((PiLp.norm_apply_le x 0).trans hx))
      (by linarith)
    set y := ksuGnomonicInv a x
    set t := y 0
    set u : Rd 2 := WithLp.toLp 2 ![y 1, y 2]
    have hmk : mkR3 t (u 0) (u 1) = y := by
      ext i; fin_cases i <;> simp [mkR3, u, t, WithLp.ofLp_toLp]
    have hF0 := hF_zero t u
    dsimp only [F] at hF0
    rw [hmk, ksuGnomonic_ksuGnomonicInv hx0] at hF0
    have hpos : 0 < Real.exp (2 * t) / (1 + u 0 ^ 2 + u 1 ^ 2) := by positivity
    exact (mul_eq_zero.mp hF0).resolve_right hpos.ne'
  · push Not at hx; exact hsupp x hx

end WedgeGnomonicInversion

/-! ## Section 4: Hybrid Single-Face No-Collar 3D Calderón Uniqueness -/

section KenigSaloHybridUniqueness3D

private lemma sq_le_two_mul_sq_add_two_mul_sq {a b c : ℝ} (hc0 : 0 ≤ c) (h : c ≤ a + b) :
    c ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  have h1 : c ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hc0 h 2
  nlinarith only [h1, sq_nonneg (a - b)]

private lemma integrableOn_box3_C_ksu {L : ℝ} {g : R3 → ℂ} (hg : Continuous g) :
    IntegrableOn g (boxSetND e3 L) volume :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBox3 L)).mono_set
    (boxSetND_subset_closedBox3 L)

private lemma L2_norm_sq_eq_setIntegral_box3 {L' : ℝ} (f : Lp ℂ 2 (μBox3 L')) :
    ‖f‖ ^ 2 = ∫ x in boxSetND e3 L', ‖(f : R3 → ℂ) x‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : inner ℂ f f = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [← h1, L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only; rw [inner_self_eq_norm_sq_to_K]; simp

private lemma norm_setIntegral_mul_le_boxCube {L : ℝ} {f g : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    ‖∫ y in boxCube 2 L, f y * g y‖ ≤
      Real.sqrt (∫ y in boxCube 2 L, ‖f y‖ ^ 2) * Real.sqrt (∫ y in boxCube 2 L, ‖g y‖ ^ 2) := by
  have hmem : ∀ {h : (Fin 2 → ℝ) → ℂ}, Continuous h →
      MemLp h 2 (volume.restrict (boxCube 2 L)) := fun {h} hh => by
    have hsq : IntegrableOn (fun y => ‖h y‖ ^ 2) (boxCube 2 L) volume :=
      integrableOn_boxCubeR_ksu L (hh.norm.pow 2)
    exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mpr hsq
  have hf_m := hmem hf
  have hg_m := hmem hg
  have hcs_real : ∫ y in boxCube 2 L, ‖f y‖ * ‖g y‖ ≤
      Real.sqrt (∫ y in boxCube 2 L, ‖f y‖ ^ 2) * Real.sqrt (∫ y in boxCube 2 L, ‖g y‖ ^ 2) := by
    let fl := hf_m.norm.toLp (fun y => ‖f y‖)
    let gl := hg_m.norm.toLp (fun y => ‖g y‖)
    have hinner : inner ℝ fl gl = ∫ y in boxCube 2 L, ‖f y‖ * ‖g y‖ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_m.norm.coeFn_toLp, hg_m.norm.coeFn_toLp] with y h1 h2
      rw [h1, h2]; simp [mul_comm]
    have hnf : ‖fl‖ ^ 2 = ∫ y in boxCube 2 L, ‖f y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf_m.norm.coeFn_toLp] with y h1; rw [h1]; simp [sq]
    have hng : ‖gl‖ ^ 2 = ∫ y in boxCube 2 L, ‖g y‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg_m.norm.coeFn_toLp] with y h1; rw [h1]; simp [sq]
    have hcs := abs_real_inner_le_norm fl gl
    rw [hinner] at hcs
    have hnf' : ‖fl‖ = Real.sqrt (∫ y in boxCube 2 L, ‖f y‖ ^ 2) := by
      rw [← hnf, Real.sqrt_sq (norm_nonneg _)]
    have hng' : ‖gl‖ = Real.sqrt (∫ y in boxCube 2 L, ‖g y‖ ^ 2) := by
      rw [← hng, Real.sqrt_sq (norm_nonneg _)]
    rw [hnf', hng'] at hcs
    exact (le_abs_self _).trans hcs
  calc ‖∫ y in boxCube 2 L, f y * g y‖
      ≤ ∫ y in boxCube 2 L, ‖f y * g y‖ := norm_integral_le_integral_norm _
    _ = ∫ y in boxCube 2 L, ‖f y‖ * ‖g y‖ :=
        setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => norm_mul _ _
    _ ≤ _ := hcs_real

private lemma norm_setIntegral_mul_le_box3_L2 {L : ℝ} {f g : R3 → ℂ}
    (hf : MemLp f 2 (μBox3 L)) (hg : MemLp g 2 (μBox3 L)) :
    ‖∫ x in boxSetND e3 L, f x * g x‖ ≤
      Real.sqrt (∫ x in boxSetND e3 L, ‖f x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖g x‖ ^ 2) := by
  let fl := hf.norm.toLp (fun x => ‖f x‖)
  let gl := hg.norm.toLp (fun x => ‖g x‖)
  have hinner : inner ℝ fl gl = ∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖ := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  have hnf : ‖fl‖ ^ 2 = ∫ x in boxSetND e3 L, ‖f x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp] with x h1; rw [h1]; simp [sq]
  have hng : ‖gl‖ ^ 2 = ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.norm.coeFn_toLp] with x h1; rw [h1]; simp [sq]
  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm fl gl)
  rw [hinner, ← Real.sqrt_sq (norm_nonneg fl), ← Real.sqrt_sq (norm_nonneg gl), hnf, hng] at hcs
  calc ‖∫ x in boxSetND e3 L, f x * g x‖
      ≤ ∫ x in boxSetND e3 L, ‖f x * g x‖ := norm_integral_le_integral_norm _
    _ = ∫ x in boxSetND e3 L, ‖f x‖ * ‖g x‖ :=
        setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => norm_mul _ _
    _ ≤ _ := hcs

private lemma volume_coord_eq_zero (j : Fin 3) (c : ℝ) :
    volume ({y : R3 | y j = c} : Set R3) = 0 := by
  let ker : Submodule ℝ R3 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap
  have hne : ker ≠ ⊤ := by
    intro htop
    have hmem : e3 j ∈ ker := by rw [htop]; trivial
    have h0 : (e3 j) j = 0 := hmem
    rw [e3_apply] at h0; simp at h0
  have hker0 : volume (ker : Set R3) = 0 := Measure.addHaar_submodule volume ker hne
  have hpre : ({y : R3 | y j = c} : Set R3) =
      (fun y : R3 => y + (-c) • e3 j) ⁻¹' (ker : Set R3) := by
    ext y
    change y j = c ↔ (y + (-c) • e3 j) j = 0
    simp only [PiLp.add_apply, PiLp.smul_apply, e3_apply, ↓reduceIte, smul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  have hker_m : MeasurableSet (ker : Set R3) :=
    (Submodule.isClosed_of_finiteDimensional ker).measurableSet
  rw [hpre, (measurePreserving_add_right volume ((-c) • e3 j)).measure_preimage
    hker_m.nullMeasurableSet, hker0]

/-- Exact `ℤ/2 × ℤ/2` 4-quadrant change of variables: folding the product of two antisymmetrized
functions `wedgeAntisym L g₁ * wedgeAntisym L g₂` against an even kernel `F` supported in
`{|y 0| < L / 2}` onto the doubled cube `Q_{2L}` with exact factor `1`. -/
private lemma wedge_quadrant_sum_eq_doubled_box {L : ℝ} (hL : 0 < L)
    {F g₁ g₂ : R3 → ℂ} (hF : Continuous F) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hF_s1 : ∀ y : R3, F (reflSign1 y) = F y)
    (hF_s2 : ∀ y : R3, F (reflSign2 y) = F y)
    (hF_x0 : ∀ y : R3, L / 2 ≤ |y 0| → F y = 0) :
    ∫ x in boxSetND e3 L, F (x + wedgeShift L) * wedgeAntisym L g₁ x * wedgeAntisym L g₂ x =
      ∫ y in boxSetND e3 (2 * L),
        F y * g₁ y * (g₂ y - g₂ (reflSign1 y) - g₂ (reflSign2 y) + g₂ (reflSign12 y)) := by
  have hF_s12 : ∀ y : R3, F (reflSign12 y) = F y := fun y => by
    have h : reflSign12 y = reflSign1 (reflSign2 y) := by
      ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
    rw [h, hF_s1, hF_s2]
  have hs12_1 : ∀ y : R3, reflSign12 (reflSign1 y) = reflSign2 y := fun y => by
    ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
  have hs12_2 : ∀ y : R3, reflSign12 (reflSign2 y) = reflSign1 y := fun y => by
    ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
  have hs2_1 : ∀ y : R3, reflSign2 (reflSign1 y) = reflSign12 y := fun y => by
    ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
  have hs1_2 : ∀ y : R3, reflSign1 (reflSign2 y) = reflSign12 y := fun y => by
    ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
  let H₂ : R3 → ℂ := fun y => g₂ y - g₂ (reflSign1 y) - g₂ (reflSign2 y) + g₂ (reflSign12 y)
  have hH₂_s1 : ∀ y : R3, H₂ (reflSign1 y) = -H₂ y := fun y => by
    dsimp only [H₂]; rw [reflSign1_involutive, hs2_1, hs12_1]; ring
  have hH₂_s2 : ∀ y : R3, H₂ (reflSign2 y) = -H₂ y := fun y => by
    dsimp only [H₂]; rw [hs1_2, reflSign2_involutive, hs12_2]; ring
  have hH₂_s12 : ∀ y : R3, H₂ (reflSign12 y) = H₂ y := fun y => by
    have h1 : reflSign1 (reflSign12 y) = reflSign2 y := by
      ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
    have h2 : reflSign2 (reflSign12 y) = reflSign1 y := by
      ext k; fin_cases k <;> simp [reflSign12, reflSign1, reflSign2]
    dsimp only [H₂]; rw [h1, h2, reflSign12_involutive]; ring
  let K : R3 → ℂ := fun y => F y * g₁ y * H₂ y
  have hR1c : Continuous reflSign1 := (contDiff_reflSign1 (n := 1)).continuous
  have hR2c : Continuous reflSign2 := (contDiff_reflSign2 (n := 1)).continuous
  have hR12c : Continuous reflSign12 := (contDiff_reflSign12 (n := 1)).continuous
  have hH₂_c : Continuous H₂ :=
    ((hg₂.sub (hg₂.comp hR1c)).sub (hg₂.comp hR2c)).add (hg₂.comp hR12c)
  have hK_c : Continuous K := (hF.mul hg₁).mul hH₂_c
  have hsh_c : Continuous (fun x : R3 => x + wedgeShift L) := continuous_id.add continuous_const
  have hsplit : ∀ x : R3,
      F (x + wedgeShift L) * wedgeAntisym L g₁ x * wedgeAntisym L g₂ x =
        K (x + wedgeShift L) + K (reflSign1 (x + wedgeShift L)) +
          K (reflSign2 (x + wedgeShift L)) + K (reflSign12 (x + wedgeShift L)) := fun x => by
    set y := x + wedgeShift L
    change F y * (g₁ y - g₁ (reflSign1 y) - g₁ (reflSign2 y) + g₁ (reflSign12 y)) * H₂ y = _
    dsimp only [K]
    rw [hF_s1 y, hF_s2 y, hF_s12 y, hH₂_s1 y, hH₂_s2 y, hH₂_s12 y]; ring
  have hi0 : IntegrableOn (fun x => K (x + wedgeShift L)) (boxSetND e3 L) volume :=
    integrableOn_box3_C_ksu (L := L) (hK_c.comp hsh_c)
  have hi1 : IntegrableOn (fun x => K (reflSign1 (x + wedgeShift L))) (boxSetND e3 L) volume :=
    integrableOn_box3_C_ksu (L := L) (hK_c.comp (hR1c.comp hsh_c))
  have hi2 : IntegrableOn (fun x => K (reflSign2 (x + wedgeShift L))) (boxSetND e3 L) volume :=
    integrableOn_box3_C_ksu (L := L) (hK_c.comp (hR2c.comp hsh_c))
  have hi12 : IntegrableOn (fun x => K (reflSign12 (x + wedgeShift L))) (boxSetND e3 L) volume :=
    integrableOn_box3_C_ksu (L := L) (hK_c.comp (hR12c.comp hsh_c))
  have hi01 : IntegrableOn (fun x => K (x + wedgeShift L) +
      K (reflSign1 (x + wedgeShift L))) (boxSetND e3 L) volume := hi0.add hi1
  have hi012 : IntegrableOn (fun x => K (x + wedgeShift L) +
      K (reflSign1 (x + wedgeShift L)) +
      K (reflSign2 (x + wedgeShift L))) (boxSetND e3 L) volume := hi01.add hi2
  have hlhs_sum : ∫ x in boxSetND e3 L,
        F (x + wedgeShift L) * wedgeAntisym L g₁ x * wedgeAntisym L g₂ x =
      (∫ x in boxSetND e3 L, K (x + wedgeShift L)) +
      (∫ x in boxSetND e3 L, K (reflSign1 (x + wedgeShift L))) +
      (∫ x in boxSetND e3 L, K (reflSign2 (x + wedgeShift L))) +
      (∫ x in boxSetND e3 L, K (reflSign12 (x + wedgeShift L))) := by
    rw [setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => hsplit x,
      integral_add hi012 hi12, integral_add hi01 hi2, integral_add hi0 hi1]
  -- Quadrant image sets
  let Q00 : Set R3 := {y : R3 | y 0 ∈ Set.Ioc (-L / 2) (L / 2) ∧
    y 1 ∈ Set.Ioc 0 L ∧ y 2 ∈ Set.Ioc 0 L}
  let Q10 : Set R3 := {y : R3 | y 0 ∈ Set.Ioc (-L / 2) (L / 2) ∧
    y 1 ∈ Set.Ico (-L) 0 ∧ y 2 ∈ Set.Ioc 0 L}
  let Q01 : Set R3 := {y : R3 | y 0 ∈ Set.Ioc (-L / 2) (L / 2) ∧
    y 1 ∈ Set.Ioc 0 L ∧ y 2 ∈ Set.Ico (-L) 0}
  let Q11 : Set R3 := {y : R3 | y 0 ∈ Set.Ioc (-L / 2) (L / 2) ∧
    y 1 ∈ Set.Ico (-L) 0 ∧ y 2 ∈ Set.Ico (-L) 0}
  have hQ00_img : (fun x : R3 => x + wedgeShift L) '' boxSetND e3 L = Q00 := by
    ext y; simp only [Set.mem_image, Q00, Set.mem_ofPred_eq, Set.mem_Ioc, mem_boxSetND_e3_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      have hs0 : (x + wedgeShift L) 0 = x 0 := by simp [wedgeShift, mk3]
      have hs1 : (x + wedgeShift L) 1 = x 1 + L / 2 := by simp [wedgeShift, mk3]
      have hs2 : (x + wedgeShift L) 2 = x 2 + L / 2 := by simp [wedgeShift, mk3]
      rw [hs0, hs1, hs2]
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨y - wedgeShift L, fun k => ?_, sub_add_cancel y (wedgeShift L)⟩
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      · have hs0 : (y - wedgeShift L) 0 = y 0 := by simp [wedgeShift, mk3]
        rw [hs0]; exact h0
      · have hs1 : (y - wedgeShift L) 1 = y 1 - L / 2 := by simp [wedgeShift, mk3]
        rw [hs1]; constructor <;> linarith [h1.1, h1.2]
      · have hs2 : (y - wedgeShift L) 2 = y 2 - L / 2 := by simp [wedgeShift, mk3]
        rw [hs2]; constructor <;> linarith [h2.1, h2.2]
  have hQ10_img : (reflSign1 ∘ fun x : R3 => x + wedgeShift L) '' boxSetND e3 L = Q10 := by
    rw [Set.image_comp, hQ00_img]
    ext y; simp only [Set.mem_image, Q00, Q10, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ico]
    constructor
    · rintro ⟨z, ⟨h0, h1, h2⟩, rfl⟩
      rw [(reflSign1_apply z).1, (reflSign1_apply z).2.1, (reflSign1_apply z).2.2]
      exact ⟨h0, ⟨by linarith, by linarith⟩, h2⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨reflSign1 y, ?_, reflSign1_involutive y⟩
      rw [(reflSign1_apply y).1, (reflSign1_apply y).2.1, (reflSign1_apply y).2.2]
      exact ⟨h0, ⟨by linarith, by linarith⟩, h2⟩
  have hQ01_img : (reflSign2 ∘ fun x : R3 => x + wedgeShift L) '' boxSetND e3 L = Q01 := by
    rw [Set.image_comp, hQ00_img]
    ext y; simp only [Set.mem_image, Q00, Q01, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ico]
    constructor
    · rintro ⟨z, ⟨h0, h1, h2⟩, rfl⟩
      rw [(reflSign2_apply z).1, (reflSign2_apply z).2.1, (reflSign2_apply z).2.2]
      exact ⟨h0, h1, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨reflSign2 y, ?_, reflSign2_involutive y⟩
      rw [(reflSign2_apply y).1, (reflSign2_apply y).2.1, (reflSign2_apply y).2.2]
      exact ⟨h0, h1, ⟨by linarith, by linarith⟩⟩
  have hQ11_img : (reflSign12 ∘ fun x : R3 => x + wedgeShift L) '' boxSetND e3 L = Q11 := by
    rw [Set.image_comp, hQ00_img]
    ext y; simp only [Set.mem_image, Q00, Q11, Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ico]
    constructor
    · rintro ⟨z, ⟨h0, h1, h2⟩, rfl⟩
      rw [(reflSign12_apply z).1, (reflSign12_apply z).2.1, (reflSign12_apply z).2.2]
      exact ⟨h0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨reflSign12 y, ?_, reflSign12_involutive y⟩
      rw [(reflSign12_apply y).1, (reflSign12_apply y).2.1, (reflSign12_apply y).2.2]
      exact ⟨h0, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hmp0 := measurePreserving_add_right (volume : Measure R3) (wedgeShift L)
  have hemb0 := (MeasurableEquiv.addRight (wedgeShift L)).measurableEmbedding
  have hemb1 := reflSign1LIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hemb2 := reflSign2LIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hemb12 := reflSign12LIE.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hI0 : ∫ x in boxSetND e3 L, K (x + wedgeShift L) = ∫ y in Q00, K y := by
    rw [← hQ00_img]; exact (hmp0.setIntegral_image_emb hemb0 K (boxSetND e3 L)).symm
  have hI1 : ∫ x in boxSetND e3 L, K (reflSign1 (x + wedgeShift L)) = ∫ y in Q10, K y := by
    rw [← hQ10_img]
    exact ((reflSign1LIE.measurePreserving.comp hmp0).setIntegral_image_emb
      (hemb1.comp hemb0) K (boxSetND e3 L)).symm
  have hI2 : ∫ x in boxSetND e3 L, K (reflSign2 (x + wedgeShift L)) = ∫ y in Q01, K y := by
    rw [← hQ01_img]
    exact ((reflSign2LIE.measurePreserving.comp hmp0).setIntegral_image_emb
      (hemb2.comp hemb0) K (boxSetND e3 L)).symm
  have hI12 : ∫ x in boxSetND e3 L, K (reflSign12 (x + wedgeShift L)) = ∫ y in Q11, K y := by
    rw [← hQ11_img]
    exact ((reflSign12LIE.measurePreserving.comp hmp0).setIntegral_image_emb
      (hemb12.comp hemb0) K (boxSetND e3 L)).symm
  -- Measurability, integrability, pairwise disjointness of Q00..Q11
  have hm_Q : ∀ (I0 I1 I2 : Set ℝ), MeasurableSet I0 → MeasurableSet I1 → MeasurableSet I2 →
      MeasurableSet {y : R3 | y 0 ∈ I0 ∧ y 1 ∈ I1 ∧ y 2 ∈ I2} := fun I0 I1 I2 h0 h1 h2 =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable h0).inter
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable h1).inter
        ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable h2))
  have hmQ00 : MeasurableSet Q00 := hm_Q _ _ _ measurableSet_Ioc measurableSet_Ioc measurableSet_Ioc
  have hmQ10 : MeasurableSet Q10 := hm_Q _ _ _ measurableSet_Ioc measurableSet_Ico measurableSet_Ioc
  have hmQ01 : MeasurableSet Q01 := hm_Q _ _ _ measurableSet_Ioc measurableSet_Ioc measurableSet_Ico
  have hmQ11 : MeasurableSet Q11 := hm_Q _ _ _ measurableSet_Ioc measurableSet_Ico measurableSet_Ico
  have hsub_cb : ∀ S : Set R3, S ⊆ closedBox3 (2 * L) → IntegrableOn K S volume := fun S hS =>
    (hK_c.continuousOn.integrableOn_compact (isCompact_closedBox3 (2 * L))).mono_set hS
  have hQ00_cb : Q00 ⊆ closedBox3 (2 * L) := fun y ⟨h0, h1, h2⟩ => by
    rw [mem_closedBox3_iff]; intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
    · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have hQ10_cb : Q10 ⊆ closedBox3 (2 * L) := fun y ⟨h0, h1, h2⟩ => by
    rw [mem_closedBox3_iff]; intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
    · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have hQ01_cb : Q01 ⊆ closedBox3 (2 * L) := fun y ⟨h0, h1, h2⟩ => by
    rw [mem_closedBox3_iff]; intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
    · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have hQ11_cb : Q11 ⊆ closedBox3 (2 * L) := fun y ⟨h0, h1, h2⟩ => by
    rw [mem_closedBox3_iff]; intro k
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
    · rw [abs_le]; constructor <;> linarith [h1.1, h1.2]
    · rw [abs_le]; constructor <;> linarith [h2.1, h2.2]
  have hd01 : Disjoint Q00 Q10 := Set.disjoint_left.mpr fun y h1 h2 => by
    linarith [h1.2.1.1, h2.2.1.2]
  have hd02 : Disjoint (Q00 ∪ Q10) Q01 := Set.disjoint_left.mpr fun y h1 h2 => by
    rcases h1 with h1 | h1
    · linarith [h1.2.2.1, h2.2.2.2]
    · linarith [h1.2.1.2, h2.2.1.1]
  have hd03 : Disjoint (Q00 ∪ Q10 ∪ Q01) Q11 := Set.disjoint_left.mpr fun y h1 h2 => by
    rcases h1 with (h1 | h1) | h1
    · linarith [h1.2.1.1, h2.2.1.2]
    · linarith [h1.2.2.1, h2.2.2.2]
    · linarith [h1.2.1.1, h2.2.1.2]
  let U : Set R3 := Q00 ∪ Q10 ∪ Q01 ∪ Q11
  have hU_eq : (∫ y in Q00, K y) + (∫ y in Q10, K y) + (∫ y in Q01, K y) + (∫ y in Q11, K y) =
      ∫ y in U, K y := by
    rw [← setIntegral_union hd01 hmQ10 (hsub_cb Q00 hQ00_cb) (hsub_cb Q10 hQ10_cb),
      ← setIntegral_union hd02 hmQ01
        ((hsub_cb Q00 hQ00_cb).union (hsub_cb Q10 hQ10_cb)) (hsub_cb Q01 hQ01_cb),
      ← setIntegral_union hd03 hmQ11
        (((hsub_cb Q00 hQ00_cb).union (hsub_cb Q10 hQ10_cb)).union (hsub_cb Q01 hQ01_cb))
        (hsub_cb Q11 hQ11_cb)]
  -- Compare U with S_strip = {y ∈ Q_{2L} | -L/2 < y 0 ≤ L/2} up to 4 measure-zero hyperplanes
  let S_strip : Set R3 := {y : R3 | y ∈ boxSetND e3 (2 * L) ∧ y 0 ∈ Set.Ioc (-L / 2) (L / 2)}
  have hUS_ae : U =ᵐ[volume] S_strip := by
    let N4 : Set R3 := {y : R3 | y 1 = 0} ∪ {y : R3 | y 2 = 0} ∪
      {y : R3 | y 1 = -L} ∪ {y : R3 | y 2 = -L}
    have hN4_zero : volume N4 = 0 := by
      refine measure_mono_null (Set.Subset.refl N4) ?_
      simp only [N4, measure_union_null_iff]
      exact ⟨⟨⟨volume_coord_eq_zero 1 0, volume_coord_eq_zero 2 0⟩,
        volume_coord_eq_zero 1 (-L)⟩, volume_coord_eq_zero 2 (-L)⟩
    have hiff : ∀ y : R3, y ∉ N4 → (y ∈ U ↔ y ∈ S_strip) := fun y hnot => by
      simp only [N4, Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
      obtain ⟨⟨⟨hy1_0, hy2_0⟩, hy1_L⟩, hy2_L⟩ := hnot
      simp only [U, S_strip, Q00, Q10, Q01, Q11, Set.mem_union, Set.mem_ofPred_eq,
        Set.mem_Ioc, Set.mem_Ico, mem_boxSetND_e3_iff]
      constructor
      · intro hU
        have hbounds : (-L / 2 < y 0 ∧ y 0 ≤ L / 2) ∧ (-L ≤ y 1 ∧ y 1 ≤ L) ∧
            (-L ≤ y 2 ∧ y 2 ≤ L) := by
          rcases hU with ((⟨a, b, c⟩ | ⟨a, b, c⟩) | ⟨a, b, c⟩) | ⟨a, b, c⟩ <;>
            exact ⟨a, ⟨by linarith [b.1], by linarith [b.2]⟩,
              ⟨by linarith [c.1], by linarith [c.2]⟩⟩
        refine ⟨fun k => ?_, hbounds.1⟩
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
        · exact ⟨by linarith [hbounds.1.1], by linarith [hbounds.1.2]⟩
        · exact ⟨lt_of_le_of_ne (by linarith [hbounds.2.1.1]) (fun h => hy1_L (by linarith)),
            by linarith [hbounds.2.1.2]⟩
        · exact ⟨lt_of_le_of_ne (by linarith [hbounds.2.2.1]) (fun h => hy2_L (by linarith)),
            by linarith [hbounds.2.2.2]⟩
      · rintro ⟨hbox, h0⟩
        have h1 := hbox 1; have h2 := hbox 2
        rcases lt_or_gt_of_ne hy1_0 with h1lt | h1gt <;>
          rcases lt_or_gt_of_ne hy2_0 with h2lt | h2gt
        · right; exact ⟨h0, ⟨by linarith [h1.1], h1lt⟩, ⟨by linarith [h2.1], h2lt⟩⟩
        · left; left; right; exact ⟨h0, ⟨by linarith [h1.1], h1lt⟩, ⟨h2gt, by linarith [h2.2]⟩⟩
        · left; right; exact ⟨h0, ⟨h1gt, by linarith [h1.2]⟩, ⟨by linarith [h2.1], h2lt⟩⟩
        · left; left; left; exact ⟨h0, ⟨h1gt, by linarith [h1.2]⟩, ⟨h2gt, by linarith [h2.2]⟩⟩
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (fun y hy => by by_contra hnot; exact hy.2 ((hiff y hnot).mp hy.1))
        hN4_zero,
      measure_mono_null (fun y hy => by by_contra hnot; exact hy.2 ((hiff y hnot).mpr hy.1))
        hN4_zero⟩
  have hS_sub : S_strip ⊆ boxSetND e3 (2 * L) := fun _ hy => hy.1
  have hdiff_zero : ∀ y ∈ boxSetND e3 (2 * L) \ S_strip, K y = 0 := fun y ⟨hbox, hnot⟩ => by
    have h0 : L / 2 ≤ |y 0| := by
      have hnot0 : ¬ (y 0 ∈ Set.Ioc (-L / 2) (L / 2)) := fun h => hnot ⟨hbox, h⟩
      rw [Set.mem_Ioc] at hnot0; push Not at hnot0
      by_cases hle : -L / 2 < y 0
      · have hgt := hnot0 hle
        rw [abs_of_pos (by linarith)]; exact hgt.le
      · push Not at hle
        rw [abs_of_neg (by linarith)]; linarith
    dsimp only [K]; rw [hF_x0 y h0, zero_mul, zero_mul]
  rw [hlhs_sum, hI0, hI1, hI2, hI12, hU_eq, setIntegral_congr_set hUS_ae]
  exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
    (measurableSet_boxSetND e3 (2 * L)).nullMeasurableSet hS_sub
    (Filter.Eventually.of_forall hdiff_zero)).symm

/-- **3-Opposite-Face Wedge Boundary-Flux Bound:**
Because `v₂` vanishes identically on BOTH reflected no-collar faces `{x 1 = -L/2}` and
`{x 2 = -L/2}`, ONLY the single measured face `{x 0 = +L/2}` and the 3 opposite faces
`{x 0 = -L/2}`, `{x 1 = +L/2}`, `{x 2 = +L/2}` survive in `boxBoundaryFluxND e3 L wN v₂`! -/
private lemma wedge_boundary_flux_bound_3D {L a m c₀ τ : ℝ} (_hL : 0 < L) (hm : 0 < m)
    (hma : m < a) {wN v₂ : R3 → ℂ} (hwN : ContDiff ℝ 2 wN) (hbdry : VanishesOnBoxBdry3D L wN)
    (hv₂ : ContDiff ℝ 2 v₂)
    (hv₂_f1 : ∀ x : R3, x 1 = -L / 2 → v₂ x = 0)
    (hv₂_f2 : ∀ x : R3, x 2 = -L / 2 → v₂ x = 0) :
    ‖boxBoundaryFluxND e3 L wN v₂‖ ≤
      Real.sqrt (singleFaceBdryNormSq L wN) *
        Real.sqrt (∫ y in boxCube 2 L, ‖v₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) +
      3 * Real.sqrt (threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN) *
        Real.sqrt (threeOppositeFacesDualSq hm hma L c₀ τ v₂) := by
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  have hφ_c : Continuous φ_m := (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous
  have hface_wr : ∀ j : Fin 3, ∫ y in boxCube 2 L, boxFaceWronskian e3 L wN v₂ j y =
      (∫ y in boxCube 2 L, -(dirDeriv e3 j wN (boxPoint e3 j (L / 2) y) *
        v₂ (boxPoint e3 j (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y) *
        v₂ (boxPoint e3 j (-L / 2) y)) := fun j => by
    have hcongr : ∫ y in boxCube 2 L, boxFaceWronskian e3 L wN v₂ j y =
        ∫ y in boxCube 2 L,
          (-(dirDeriv e3 j wN (boxPoint e3 j (L / 2) y) * v₂ (boxPoint e3 j (L / 2) y)) +
            dirDeriv e3 j wN (boxPoint e3 j (-L / 2) y) * v₂ (boxPoint e3 j (-L / 2) y)) := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y hy => ?_
      have hyIcc : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) := fun i =>
        ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
      obtain ⟨hp, hm0⟩ := hbdry j y hyIcc
      unfold boxFaceWronskian; rw [hp, hm0]; ring
    rw [hcongr]
    have hsub2 : boxCube 2 L ⊆ Set.univ.pi fun _ : Fin 2 => Set.Icc (-L / 2) (L / 2) :=
      fun y hy i _ => ⟨(hy i (Set.mem_univ i)).1.le, (hy i (Set.mem_univ i)).2⟩
    have hi : ∀ s : ℝ, IntegrableOn (fun y =>
        dirDeriv e3 j wN (boxPoint e3 j s y) * v₂ (boxPoint e3 j s y)) (boxCube 2 L) volume :=
      fun s => ((((continuous_dirDeriv e3 j (hwN.of_le (by norm_num))).comp
        (continuous_boxPoint e3 j s)).mul (hv₂.continuous.comp
        (continuous_boxPoint e3 j s))).continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ => isCompact_Icc)).mono_set hsub2
    exact integral_add (hi (L / 2)).neg (hi (-L / 2))
  have hface_opp : ∀ (j : Fin 3) (s : ℝ),
      ‖∫ y in boxCube 2 L, dirDeriv e3 j wN (boxPoint e3 j s y) * v₂ (boxPoint e3 j s y)‖ ≤
        Real.sqrt (∫ y in boxCube 2 L,
          Real.exp (2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
            ‖dirDeriv e3 j wN (boxPoint e3 j s y)‖ ^ 2) *
        Real.sqrt (∫ y in boxCube 2 L,
          Real.exp (-2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
            ‖v₂ (boxPoint e3 j s y)‖ ^ 2) := fun j s => by
    let f : (Fin 2 → ℝ) → ℂ := fun y =>
      ((Real.exp (τ * φ_m (boxPoint e3 j s y + wedgeShift L)) : ℝ) : ℂ) *
        dirDeriv e3 j wN (boxPoint e3 j s y)
    let g : (Fin 2 → ℝ) → ℂ := fun y =>
      ((Real.exp (-τ * φ_m (boxPoint e3 j s y + wedgeShift L)) : ℝ) : ℂ) *
        v₂ (boxPoint e3 j s y)
    have hbp := continuous_boxPoint e3 j s
    have hbps : Continuous (fun y => boxPoint e3 j s y + wedgeShift L) := hbp.add continuous_const
    have hf_c : Continuous f :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const (y := τ)).mul (hφ_c.comp hbps)))).mul
        ((continuous_dirDeriv e3 j (hwN.of_le (by norm_num))).comp hbp)
    have hg_c : Continuous g :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        ((continuous_const (y := -τ)).mul (hφ_c.comp hbps)))).mul (hv₂.continuous.comp hbp)
    have hprod : ∫ y in boxCube 2 L, dirDeriv e3 j wN (boxPoint e3 j s y) * v₂ (boxPoint e3 j s y) =
        ∫ y in boxCube 2 L, f y * g y := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      dsimp only [f, g]
      have hc : ((Real.exp (τ * φ_m (boxPoint e3 j s y + wedgeShift L)) : ℝ) : ℂ) *
          ((Real.exp (-τ * φ_m (boxPoint e3 j s y + wedgeShift L)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add]
        have h0 : τ * φ_m (boxPoint e3 j s y + wedgeShift L) +
            -τ * φ_m (boxPoint e3 j s y + wedgeShift L) = 0 := by ring
        rw [h0, Real.exp_zero, Complex.ofReal_one]
      calc dirDeriv e3 j wN (boxPoint e3 j s y) * v₂ (boxPoint e3 j s y)
          = 1 * (dirDeriv e3 j wN (boxPoint e3 j s y) * v₂ (boxPoint e3 j s y)) := (one_mul _).symm
        _ = _ := by rw [← hc]; ring
    have hnf : ∫ y in boxCube 2 L, ‖f y‖ ^ 2 = ∫ y in boxCube 2 L,
        Real.exp (2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
          ‖dirDeriv e3 j wN (boxPoint e3 j s y)‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      dsimp only [f]; rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    have hng : ∫ y in boxCube 2 L, ‖g y‖ ^ 2 = ∫ y in boxCube 2 L,
        Real.exp (-2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
          ‖v₂ (boxPoint e3 j s y)‖ ^ 2 := by
      refine setIntegral_congr_fun (measurableSet_boxCube 2 L) fun y _ => ?_
      dsimp only [g]; rw [norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [hprod, ← hnf, ← hng]
    exact norm_setIntegral_mul_le_boxCube hf_c hg_c
  have hmeas_face : ‖∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
        v₂ (boxPoint e3 0 (L / 2) y))‖ ≤
      Real.sqrt (singleFaceBdryNormSq L wN) *
        Real.sqrt (∫ y in boxCube 2 L, ‖v₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) := by
    rw [integral_neg, norm_neg]
    exact norm_setIntegral_mul_le_boxCube
      ((continuous_dirDeriv e3 0 (hwN.of_le (by norm_num))).comp (continuous_boxPoint e3 0 (L / 2)))
      (hv₂.continuous.comp (continuous_boxPoint e3 0 (L / 2)))
  have h1m_zero : ∫ y in boxCube 2 L, dirDeriv e3 1 wN (boxPoint e3 1 (-L / 2) y) *
      v₂ (boxPoint e3 1 (-L / 2) y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y _ => by
      rw [hv₂_f1 _ (boxPoint_e3_apply_same 1 (-L / 2) y), mul_zero]
  have h2m_zero : ∫ y in boxCube 2 L, dirDeriv e3 2 wN (boxPoint e3 2 (-L / 2) y) *
      v₂ (boxPoint e3 2 (-L / 2) y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun y _ => by
      rw [hv₂_f2 _ (boxPoint_e3_apply_same 2 (-L / 2) y), mul_zero]
  have hnn_u : ∀ (j : Fin 3) (s : ℝ), 0 ≤ ∫ y in boxCube 2 L,
      Real.exp (2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
        ‖dirDeriv e3 j wN (boxPoint e3 j s y)‖ ^ 2 := fun _ _ =>
    setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hnn_d : ∀ (j : Fin 3) (s : ℝ), 0 ≤ ∫ y in boxCube 2 L,
      Real.exp (-2 * τ * φ_m (boxPoint e3 j s y + wedgeShift L)) *
        ‖v₂ (boxPoint e3 j s y)‖ ^ 2 := fun _ _ =>
    setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ =>
      mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  set U3 := threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN
  set D3 := threeOppositeFacesDualSq hm hma L c₀ τ v₂
  have h1_le : ∀ {a b : ℝ}, a ≤ U3 → b ≤ D3 →
      Real.sqrt a * Real.sqrt b ≤ Real.sqrt U3 * Real.sqrt D3 := fun ha hb =>
    mul_le_mul (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h0m : ‖∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
        v₂ (boxPoint e3 0 (-L / 2) y)‖ ≤ Real.sqrt U3 * Real.sqrt D3 :=
    (hface_opp 0 (-L / 2)).trans (h1_le
      (by dsimp only [U3]; unfold threeOppositeFacesWeightedSq
          linarith only [hnn_u 1 (L / 2), hnn_u 2 (L / 2)])
      (by dsimp only [D3]; unfold threeOppositeFacesDualSq
          linarith only [hnn_d 1 (L / 2), hnn_d 2 (L / 2)]))
  have h1p : ‖∫ y in boxCube 2 L, -(dirDeriv e3 1 wN (boxPoint e3 1 (L / 2) y) *
        v₂ (boxPoint e3 1 (L / 2) y))‖ ≤ Real.sqrt U3 * Real.sqrt D3 := by
    rw [integral_neg, norm_neg]
    exact (hface_opp 1 (L / 2)).trans (h1_le
      (by dsimp only [U3]; unfold threeOppositeFacesWeightedSq
          linarith only [hnn_u 0 (-L / 2), hnn_u 2 (L / 2)])
      (by dsimp only [D3]; unfold threeOppositeFacesDualSq
          linarith only [hnn_d 0 (-L / 2), hnn_d 2 (L / 2)]))
  have h2p : ‖∫ y in boxCube 2 L, -(dirDeriv e3 2 wN (boxPoint e3 2 (L / 2) y) *
        v₂ (boxPoint e3 2 (L / 2) y))‖ ≤ Real.sqrt U3 * Real.sqrt D3 := by
    rw [integral_neg, norm_neg]
    exact (hface_opp 2 (L / 2)).trans (h1_le
      (by dsimp only [U3]; unfold threeOppositeFacesWeightedSq
          linarith only [hnn_u 0 (-L / 2), hnn_u 1 (L / 2)])
      (by dsimp only [D3]; unfold threeOppositeFacesDualSq
          linarith only [hnn_d 0 (-L / 2), hnn_d 1 (L / 2)]))
  unfold boxBoundaryFluxND
  rw [Fin.sum_univ_three, hface_wr 0, hface_wr 1, hface_wr 2, h1m_zero, h2m_zero,
    add_zero, add_zero]
  have htri1 := norm_add_le
    ((∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
        v₂ (boxPoint e3 0 (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
        v₂ (boxPoint e3 0 (-L / 2) y)) +
      (∫ y in boxCube 2 L, -(dirDeriv e3 1 wN (boxPoint e3 1 (L / 2) y) *
        v₂ (boxPoint e3 1 (L / 2) y))))
    (∫ y in boxCube 2 L, -(dirDeriv e3 2 wN (boxPoint e3 2 (L / 2) y) *
      v₂ (boxPoint e3 2 (L / 2) y)))
  have htri2 := norm_add_le
    ((∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
        v₂ (boxPoint e3 0 (L / 2) y))) +
      (∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
        v₂ (boxPoint e3 0 (-L / 2) y)))
    (∫ y in boxCube 2 L, -(dirDeriv e3 1 wN (boxPoint e3 1 (L / 2) y) *
      v₂ (boxPoint e3 1 (L / 2) y)))
  have ht0 := norm_add_le
    (∫ y in boxCube 2 L, -(dirDeriv e3 0 wN (boxPoint e3 0 (L / 2) y) *
      v₂ (boxPoint e3 0 (L / 2) y)))
    (∫ y in boxCube 2 L, dirDeriv e3 0 wN (boxPoint e3 0 (-L / 2) y) *
      v₂ (boxPoint e3 0 (-L / 2) y))
  linarith only [htri1, htri2, ht0, hmeas_face, h0m, h1p, h2p]

/-- Helper (Step 5 of `wedge_single_face_moment_fourier_zero_nonzero_cs`): applies the shifted-pole
3-opposite-face KSU Carleman estimate to `wN_val` to obtain
`threeOppositeFacesWeightedSq ≤ C_unm / τ`. -/
private lemma wedge_moment_carleman_unm_bound
    {L a m c₀ M_q R_max T_max M_L1 E_max K_ap C₁ C_bulk C_unm τ η₁ δ_lap δ_val δ_sf : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hmL : L / 2 < m) (hma : m < a) (hc₀ : 0 < c₀)
    (hMq_pos : 0 < M_q) (hRmax_pos : 0 < R_max) (_hML1_pos : 0 < M_L1)
    (hEmax_pos : 0 < E_max) (hKap_pos : 0 < K_ap) (hC1_pos : 0 < C₁)
    (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ)
    (hR_le : ∀ z ∈ closedBox3 (4 * L), ksuR hm hma z ≤ R_max)
    (hT_le : ∀ z ∈ closedBox3 (4 * L), |ksuLogR hm hma z| ≤ T_max)
    (hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ∧
      -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ≤ 3 / 2)
    (hφ_ub : ∀ x ∈ closedBox3 L,
      Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (x + wedgeShift L)) ≤ E_max)
    (hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2)
    (hCbulk_eq : C_bulk = 128 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
      (M_L1 ^ 2 * (volume (boxSetND e3 (4 * L))).toReal + C₁))
    (hCunm_eq : C_unm = (6 * C_bulk + 17) / L)
    (hδl_1 : δ_lap ≤ 1 / (2 * R_max ^ 2 * E_max))
    (hδv_1 : δ_val ≤ 1 / (2 * (R_max ^ 2 * E_max) * (2 * M_q ^ 2)))
    (hη1_1 : η₁ ≤ 1 / (4 * M_q ^ 2 * R_max ^ 2 * E_max * K_ap))
    (hsf_1 : δ_sf ≤ 1 / (3 * (a - L / 2) * τ * E_max))
    {c s ξ : ℝ} {n : ℕ}
    (hLead1_bd : ∀ z ∈ closedBox3 (4 * L),
      ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ z‖ ≤ M_L1)
    {q₁ q₂ U₁ wN_val u₁_val : R3 → ℂ}
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x ∈ closedBox3 L, ‖q₁ x‖ ≤ M_q) (hq₂_le : ∀ x ∈ closedBox3 L, ‖q₂ x‖ ≤ M_q)
    (hU₁_cd : ContDiff ℝ 2 U₁)
    (hU₁_L2 : ∫ z in boxSetND e3 (4 * L),
      ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ ^ 2 ≤ C₁ / τ ^ 2)
    (hwN_cd : ContDiff ℝ 2 wN_val) (hwN_bdry : VanishesOnBoxBdry3D L wN_val)
    (hu1w_mem : MemLp u₁_val 2 (μBox3 L))
    (hwN_sf_le : singleFaceBdryNormSq L wN_val ≤ δ_sf)
    (hres_wN_diff : ∫ x in boxSetND e3 L,
      ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
      2 * δ_lap + 2 * M_q ^ 2 * δ_val)
    (hlift_err : ∫ x in boxSetND e3 L,
      ‖u₁_val x - wedgeAntisym L (fun y => ksuLead1 hm hma c s ξ n τ y + U₁ y) x‖ ^ 2 ≤
      K_ap * η₁) :
    threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤ C_unm / τ := by
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  set sL : R3 := wedgeShift L
  set V_4L : ℝ := (volume (boxSetND e3 (4 * L))).toReal
  let u₁_4L : R3 → ℂ := fun y => ksuLead1 hm hma c s ξ n τ y + U₁ y
  let v₁ : R3 → ℂ := wedgeAntisym L u₁_4L
  have hu₁_4L_cd : ContDiff ℝ 2 u₁_4L := (contDiff_ksuLead1 hm hma c s ξ n τ).add hU₁_cd
  have hv₁_cd : ContDiff ℝ 2 v₁ := contDiff_wedgeAntisym hu₁_4L_cd
  have hshift_mem4 : ∀ x ∈ closedBox3 L, x + sL ∈ closedBox3 (4 * L) := fun x hx => by
    rw [mem_closedBox3_iff] at hx ⊢; intro k
    have hk := hx k
    have hs0 : (x + sL) 0 = x 0 := by simp [sL, wedgeShift, mk3]
    have hs1 : (x + sL) 1 = x 1 + L / 2 := by simp [sL, wedgeShift, mk3]
    have hs2 : (x + sL) 2 = x 2 + L / 2 := by simp [sL, wedgeShift, mk3]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [hs0]; linarith
    · rw [hs1, abs_le]; rw [abs_le] at hk; constructor <;> linarith [hk.1, hk.2]
    · rw [hs2, abs_le]; rw [abs_le] at hk; constructor <;> linarith [hk.1, hk.2]
  have hR_le_sh : ∀ x ∈ closedBox3 L, ksuR hm hma (x + sL) ≤ R_max :=
    fun x hx => hR_le (x + sL) (hshift_mem4 x hx)
  have hcarl := wedge_carleman_estimate_3D_complex hL hm hmL hma hc₀ hτ_pos hRmax_pos
    hR_le_sh hφ_bd hτ_q hq₂_c (fun x hx => hq₂_le x (boxSetND_subset_closedBox3 L hx))
    hwN_cd hwN_bdry
  have hbulk_nn : 0 ≤ (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
      Real.exp (2 * τ * φ_m (x + sL)) * ‖wN_val x‖ ^ 2 / ksuR hm hma (x + sL) ^ 2) :=
    mul_nonneg (by positivity) (setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ =>
      div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (sq_nonneg _))
  have hmeas_le1 : 3 * (a - L / 2) * τ *
      wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤ 1 := by
    have hmf_le : wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤
        E_max * singleFaceBdryNormSq L wN_val := by
      unfold wedgeMeasuredFrontFaceWeightedSq singleFaceBdryNormSq
      have hbp := continuous_boxPoint e3 0 (L / 2)
      have hbps : Continuous (fun y => boxPoint e3 0 (L / 2) y + sL) := hbp.add continuous_const
      have hdc := ((continuous_dirDeriv e3 0 (hwN_cd.of_le (by norm_num))).comp hbp).norm.pow 2
      have hφ_c := (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous
      have hi_l : IntegrableOn (fun y =>
          Real.exp (2 * τ * φ_m (boxPoint e3 0 (L / 2) y + sL)) *
            ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2) (boxCube 2 L) volume :=
        integrableOn_boxCubeR_ksu L
          ((Real.continuous_exp.comp ((continuous_const (y := 2 * τ)).mul
            (hφ_c.comp hbps))).mul hdc)
      have hi_r : IntegrableOn
          (fun y => E_max * ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2)
          (boxCube 2 L) volume :=
        (integrableOn_boxCubeR_ksu L (g := fun y =>
          ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2) hdc).const_mul _
      calc _ ≤ ∫ y in boxCube 2 L, E_max * ‖dirDeriv e3 0 wN_val (boxPoint e3 0 (L / 2) y)‖ ^ 2 :=
            setIntegral_mono_on hi_l hi_r (measurableSet_boxCube 2 L) fun y hy => by
              refine mul_le_mul_of_nonneg_right (hφ_ub _ ?_) (sq_nonneg _)
              rw [mem_closedBox3_iff]; intro k
              refine Fin.succAboveCases (0 : Fin 3) ?_ ?_ k
              · rw [boxPoint_e3_apply_same, abs_of_pos (half_pos hL)]
              · intro r; rw [boxPoint_e3_apply_succAbove]
                have hr := hy r (Set.mem_univ r); rw [abs_le]
                exact ⟨by linarith [hr.1], hr.2⟩
        _ = E_max * singleFaceBdryNormSq L wN_val := integral_const_mul _ _
    have haL : 0 < a - L / 2 := by linarith
    have hsf_bd : singleFaceBdryNormSq L wN_val ≤ 1 / (3 * (a - L / 2) * τ * E_max) :=
      hwN_sf_le.trans hsf_1
    have hne : 3 * (a - L / 2) * τ * E_max ≠ 0 := by positivity
    calc 3 * (a - L / 2) * τ *
          wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val
        ≤ 3 * (a - L / 2) * τ * (E_max * (1 / (3 * (a - L / 2) * τ * E_max))) := by
          gcongr; exact hmf_le.trans (mul_le_mul_of_nonneg_left hsf_bd hEmax_pos.le)
      _ = (3 * (a - L / 2) * τ * E_max) / (3 * (a - L / 2) * τ * E_max) := by ring
      _ = 1 := div_self hne
  have hbulk_rhs : ∫ x in boxSetND e3 L,
      ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
        ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2 ≤ 3 * C_bulk + 8 := by
    have hlap_c : Continuous (laplacian wN_val) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 wN_val)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hwN_cd
    have hsh_c : Continuous (fun x : R3 => x + sL) := continuous_id.add continuous_const
    have hφ_c := (contDiff_ksuPhi hm hma (-1) (c₀ / τ) (n := 1)).continuous
    have hr_c := (contDiff_ksuR hm hma (n := 1)).continuous
    have hw_c : Continuous (fun x =>
        ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL))) :=
      ((hr_c.comp hsh_c).pow 2).mul
        (Real.continuous_exp.comp ((continuous_const (y := 2 * τ)).mul (hφ_c.comp hsh_c)))
    have hi_lhs := integrableOn_box3_R_ksu (L := L)
      (hw_c.mul ((hlap_c.neg.add (hq₂_c.mul hwN_cd.continuous)).norm.pow 2))
    have h_mA : MemLp (fun x => (-laplacian wN_val x + q₂ x * wN_val x) -
        (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) := by
      have h1 := memLp_two_μBox3_of_continuous L (hlap_c.neg.add (hq₂_c.mul hwN_cd.continuous))
      have h2 : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) :=
        (hu1w_mem.norm.const_mul (2 * M_q)).mono'
          ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul hu1w_mem.aestronglyMeasurable)
          ((ae_restrict_mem (measurableSet_boxSetND e3 L)).mono fun x hx => by
            have hxC := boxSetND_subset_closedBox3 L hx
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (by linarith [hq₁_le x hxC, hq₂_le x hxC])) (norm_nonneg _))
      exact h1.sub h2
    have h_mB : MemLp (fun x => u₁_val x - v₁ x) 2 (μBox3 L) :=
      hu1w_mem.sub (memLp_two_μBox3_of_continuous L hv₁_cd.continuous)
    have hi_A : Integrable (fun x => 3 * (R_max ^ 2 * E_max) *
        ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) (μBox3 L) :=
      ((memLp_two_iff_integrable_sq_norm h_mA.aestronglyMeasurable).mp h_mA).const_mul _
    have hi_B : Integrable (fun x => 3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) *
        ‖u₁_val x - v₁ x‖ ^ 2) (μBox3 L) :=
      ((memLp_two_iff_integrable_sq_norm h_mB.aestronglyMeasurable).mp h_mB).const_mul _
    have hi_C : Integrable (fun x => 3 * (ksuR hm hma (x + sL) ^ 2 *
        Real.exp (2 * τ * φ_m (x + sL)) * ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2)) (μBox3 L) :=
      (integrableOn_box3_R_ksu (L := L)
        (hw_c.mul (((hq₁_c.sub hq₂_c).mul hv₁_cd.continuous).norm.pow 2))).const_mul 3
    have hi_AB : Integrable (fun x =>
        3 * (R_max ^ 2 * E_max) *
          ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
        3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - v₁ x‖ ^ 2) (μBox3 L) :=
      hi_A.add hi_B
    have hi_ABC : Integrable (fun x =>
        3 * (R_max ^ 2 * E_max) *
          ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
        3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - v₁ x‖ ^ 2 +
        3 * (ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
          ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2)) (μBox3 L) := hi_AB.add hi_C
    have hpt_3 : ∀ x ∈ boxSetND e3 L,
        ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
          ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2 ≤
          3 * (R_max ^ 2 * E_max) *
            ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - v₁ x‖ ^ 2 +
          3 * (ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
            ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2) := fun x hx => by
      have hxC := boxSetND_subset_closedBox3 L hx
      have hdecomp : -laplacian wN_val x + q₂ x * wN_val x =
          ((-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x) +
          (q₁ x - q₂ x) * (u₁_val x - v₁ x) + (q₁ x - q₂ x) * v₁ x := by ring
      have htri : ‖-laplacian wN_val x + q₂ x * wN_val x‖ ≤
          ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ +
          ‖(q₁ x - q₂ x) * (u₁_val x - v₁ x)‖ + ‖(q₁ x - q₂ x) * v₁ x‖ := by
        calc ‖-laplacian wN_val x + q₂ x * wN_val x‖
            = ‖((-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x) +
                (q₁ x - q₂ x) * (u₁_val x - v₁ x) + (q₁ x - q₂ x) * v₁ x‖ := by
                conv_lhs => rw [hdecomp]
          _ ≤ ‖((-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x) +
                (q₁ x - q₂ x) * (u₁_val x - v₁ x)‖ + ‖(q₁ x - q₂ x) * v₁ x‖ := norm_add_le _ _
          _ ≤ _ := by gcongr; exact norm_add_le _ _
      have hsq3 : ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2 ≤
          3 * ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
          3 * ‖(q₁ x - q₂ x) * (u₁_val x - v₁ x)‖ ^ 2 + 3 * ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2 := by
        set aA := ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖
        set bB := ‖(q₁ x - q₂ x) * (u₁_val x - v₁ x)‖
        set cC := ‖(q₁ x - q₂ x) * v₁ x‖
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith only [hsq, sq_nonneg (aA - bB), sq_nonneg (bB - cC), sq_nonneg (cC - aA)]
      have hqB : ‖(q₁ x - q₂ x) * (u₁_val x - v₁ x)‖ ^ 2 ≤ 4 * M_q ^ 2 * ‖u₁_val x - v₁ x‖ ^ 2 := by
        rw [norm_mul, mul_pow]
        have hq0 : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
          (norm_sub_le (q₁ x) (q₂ x)).trans (by linarith only [hq₁_le x hxC, hq₂_le x hxC])
        calc ‖q₁ x - q₂ x‖ ^ 2 * ‖u₁_val x - v₁ x‖ ^ 2
            ≤ (2 * M_q) ^ 2 * ‖u₁_val x - v₁ x‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq0 2) (sq_nonneg _)
          _ = 4 * M_q ^ 2 * ‖u₁_val x - v₁ x‖ ^ 2 := by ring
      have hw_le : ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) ≤
          R_max ^ 2 * E_max :=
        mul_le_mul (pow_le_pow_left₀ (ksuR_pos hm hma _).le (hR_le_sh x hxC) 2)
          (hφ_ub x hxC) (Real.exp_pos _).le (sq_nonneg _)
      have hw_nn : 0 ≤ ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq3 hw_nn
      have h1 : ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
          (3 * ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) ≤
          3 * (R_max ^ 2 * E_max) *
            ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 := by
        calc _ ≤ (R_max ^ 2 * E_max) *
              (3 * ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hw_le (by positivity)
          _ = _ := by ring
      have h2 : ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
          (3 * ‖(q₁ x - q₂ x) * (u₁_val x - v₁ x)‖ ^ 2) ≤
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - v₁ x‖ ^ 2 := by
        calc _ ≤ (R_max ^ 2 * E_max) * (3 * (4 * M_q ^ 2 * ‖u₁_val x - v₁ x‖ ^ 2)) :=
              mul_le_mul hw_le (mul_le_mul_of_nonneg_left hqB (by norm_num))
                (by positivity) (by positivity)
          _ = _ := by ring
      linarith only [hmul, h1, h2]
    -- Bound Term C using 4-term antisymmetrization split + setIntegral_boxSetND_reflShift_le
    have hC_bd : ∫ x in boxSetND e3 L,
        ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
          ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2 ≤ C_bulk := by
      let W1 : R3 → ℝ := fun z =>
        32 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
          (M_L1 ^ 2 + ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ ^ 2)
      have hW1_c : Continuous W1 :=
        continuous_const.mul (continuous_const.add
          (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            ((continuous_const (y := -τ)).mul (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
            hU₁_cd.continuous).norm.pow 2))
      have hW1_nn : ∀ z : R3, 0 ≤ W1 z := fun _ => by positivity
      have hpt_C : ∀ x ∈ boxSetND e3 L,
          ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
            ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2 ≤
            W1 (x + sL) + W1 (reflSign1 (x + sL)) +
              W1 (reflSign2 (x + sL)) + W1 (reflSign12 (x + sL)) := fun x hx => by
        have hxC := boxSetND_subset_closedBox3 L hx
        have hq0 : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
          (norm_sub_le (q₁ x) (q₂ x)).trans (by linarith only [hq₁_le x hxC, hq₂_le x hxC])
        have hq2 : ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2 ≤ 4 * M_q ^ 2 * ‖v₁ x‖ ^ 2 := by
          rw [norm_mul, mul_pow]
          calc _ ≤ (2 * M_q) ^ 2 * ‖v₁ x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq0 2) (sq_nonneg _)
            _ = _ := by ring
        set y := x + sL
        have hv1_tri : ‖v₁ x‖ ≤
            ‖u₁_4L y‖ + ‖u₁_4L (reflSign1 y)‖ + ‖u₁_4L (reflSign2 y)‖ + ‖u₁_4L (reflSign12 y)‖ := by
          dsimp only [v₁, wedgeAntisym]
          calc _ ≤ ‖u₁_4L y - u₁_4L (reflSign1 y) - u₁_4L (reflSign2 y)‖ +
                ‖u₁_4L (reflSign12 y)‖ := norm_add_le _ _
            _ ≤ ‖u₁_4L y - u₁_4L (reflSign1 y)‖ + ‖u₁_4L (reflSign2 y)‖ +
                ‖u₁_4L (reflSign12 y)‖ := by gcongr; exact norm_sub_le _ _
            _ ≤ _ := by gcongr; exact norm_sub_le _ _
        have hv1_sq : ‖v₁ x‖ ^ 2 ≤ 4 * ‖u₁_4L y‖ ^ 2 + 4 * ‖u₁_4L (reflSign1 y)‖ ^ 2 +
            4 * ‖u₁_4L (reflSign2 y)‖ ^ 2 + 4 * ‖u₁_4L (reflSign12 y)‖ ^ 2 := by
          set a0 := ‖u₁_4L y‖; set a1 := ‖u₁_4L (reflSign1 y)‖
          set a2 := ‖u₁_4L (reflSign2 y)‖; set a3 := ‖u₁_4L (reflSign12 y)‖
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hv1_tri 2
          nlinarith only [hsq, sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
            sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
        have hsingle : ∀ z : R3, z ∈ closedBox3 (4 * L) →
            16 * M_q ^ 2 * (ksuR hm hma z ^ 2 * Real.exp (2 * τ * φ_m z) * ‖u₁_4L z‖ ^ 2) ≤
              W1 z := fun z hz => by
          have hφ_split : Real.exp (2 * τ * φ_m z) =
              Real.exp (c₀ * ksuLogR hm hma z ^ 2) * Real.exp (-τ * ksuLogR hm hma z) ^ 2 := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1
            dsimp only [φ_m]; unfold ksuPhi; push_cast; field_simp [hτ_pos.ne']; ring
          have hc0_le : Real.exp (c₀ * ksuLogR hm hma z ^ 2) ≤ Real.exp (c₀ * T_max ^ 2) := by
            apply Real.exp_le_exp.mpr
            have ht2 : ksuLogR hm hma z ^ 2 ≤ T_max ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hT_le z hz) 2
            exact mul_le_mul_of_nonneg_left ht2 hc₀.le
          have hsq_e : ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * u₁_4L z‖ ^ 2 ≤
              2 * M_L1 ^ 2 +
                2 * ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ ^ 2 := by
            have hadd : ((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * u₁_4L z =
                ((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ z +
                ((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z := by
              dsimp only [u₁_4L]; ring
            have htri_e : ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * u₁_4L z‖ ≤
                ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ z‖ +
                ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ := by
              rw [hadd]; exact norm_add_le _ _
            have h2 := sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri_e
            have hL1 := pow_le_pow_left₀ (norm_nonneg _) (hLead1_bd z hz) 2
            linarith only [h2, hL1]
          have hnorm_e : Real.exp (-τ * ksuLogR hm hma z) ^ 2 * ‖u₁_4L z‖ ^ 2 =
              ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * u₁_4L z‖ ^ 2 := by
            rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          calc 16 * M_q ^ 2 * (ksuR hm hma z ^ 2 * Real.exp (2 * τ * φ_m z) * ‖u₁_4L z‖ ^ 2)
              = 16 * M_q ^ 2 * (ksuR hm hma z ^ 2 * Real.exp (c₀ * ksuLogR hm hma z ^ 2) *
                  ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * u₁_4L z‖ ^ 2) := by
                rw [hφ_split, ← hnorm_e]; ring
            _ ≤ 16 * M_q ^ 2 * (R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
                  (2 * M_L1 ^ 2 +
                    2 * ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ ^ 2)) := by
                have hr2 : ksuR hm hma z ^ 2 ≤ R_max ^ 2 :=
                  pow_le_pow_left₀ (ksuR_pos hm hma z).le (hR_le z hz) 2
                gcongr
            _ = W1 z := by dsimp only [W1]; ring
        have hmem_refl : ∀ S : R3 → R3, (∀ k : Fin 3, |S y k| = |y k|) →
            S y ∈ closedBox3 (4 * L) := fun S hS => by
          rw [mem_closedBox3_iff]; intro k; rw [hS k]
          exact mem_closedBox3_iff.mp (hshift_mem4 x hxC) k
        have h0 := hsingle y (hshift_mem4 x hxC)
        have h1 := hsingle (reflSign1 y) (hmem_refl reflSign1 fun k => by
          fin_cases k <;> simp [reflSign1])
        have h2 := hsingle (reflSign2 y) (hmem_refl reflSign2 fun k => by
          fin_cases k <;> simp [reflSign2])
        have h12 := hsingle (reflSign12 y) (hmem_refl reflSign12 fun k => by
          fin_cases k <;> simp [reflSign12])
        have hr1 : ksuR hm hma (reflSign1 y) = ksuR hm hma y := by
          unfold ksuR; rw [ksuRSq_reflSign1]
        have hr2 : ksuR hm hma (reflSign2 y) = ksuR hm hma y := by
          unfold ksuR; rw [ksuRSq_reflSign2]
        have hr12 : ksuR hm hma (reflSign12 y) = ksuR hm hma y := by
          unfold ksuR; rw [ksuRSq_reflSign12]
        dsimp only [φ_m] at h1 h2 h12 ⊢
        rw [hr1, ksuPhi_reflSign1] at h1
        rw [hr2, ksuPhi_reflSign2] at h2
        rw [hr12, ksuPhi_reflSign12] at h12
        have hw_nn : 0 ≤ ksuR hm hma y ^ 2 *
            Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) y) := by positivity
        have hstep := mul_le_mul_of_nonneg_left
          (hq2.trans (mul_le_mul_of_nonneg_left hv1_sq (by positivity))) hw_nn
        linarith only [hstep, h0, h1, h2, h12]
      have hR1c : Continuous reflSign1 := (contDiff_reflSign1 (n := 1)).continuous
      have hR2c : Continuous reflSign2 := (contDiff_reflSign2 (n := 1)).continuous
      have hR12c : Continuous reflSign12 := (contDiff_reflSign12 (n := 1)).continuous
      have hi0 : IntegrableOn (fun x => W1 (x + sL)) (boxSetND e3 L) volume :=
        integrableOn_box3_R_ksu (L := L) (hW1_c.comp hsh_c)
      have hi1 : IntegrableOn (fun x => W1 (reflSign1 (x + sL))) (boxSetND e3 L) volume :=
        integrableOn_box3_R_ksu (L := L) (hW1_c.comp (hR1c.comp hsh_c))
      have hi2 : IntegrableOn (fun x => W1 (reflSign2 (x + sL))) (boxSetND e3 L) volume :=
        integrableOn_box3_R_ksu (L := L) (hW1_c.comp (hR2c.comp hsh_c))
      have hi12 : IntegrableOn (fun x => W1 (reflSign12 (x + sL))) (boxSetND e3 L) volume :=
        integrableOn_box3_R_ksu (L := L) (hW1_c.comp (hR12c.comp hsh_c))
      have hi01 : IntegrableOn (fun x => W1 (x + sL) + W1 (reflSign1 (x + sL)))
          (boxSetND e3 L) volume := hi0.add hi1
      have hi012 : IntegrableOn (fun x => W1 (x + sL) + W1 (reflSign1 (x + sL)) +
          W1 (reflSign2 (x + sL))) (boxSetND e3 L) volume := hi01.add hi2
      have hb0 := setIntegral_boxSetND_reflShift_le hL (LinearIsometryEquiv.refl ℝ R3)
        (fun _ => rfl) (fun _ _ => rfl) hW1_c hW1_nn
      have hb1 := setIntegral_boxSetND_reflShift_le hL reflSign1LIE
        (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign1LIE, reflSign1]) hW1_c hW1_nn
      have hb2 := setIntegral_boxSetND_reflShift_le hL reflSign2LIE
        (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign2LIE, reflSign2]) hW1_c hW1_nn
      have hb12 := setIntegral_boxSetND_reflShift_le hL reflSign12LIE
        (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign12LIE, reflSign12]) hW1_c hW1_nn
      have hW1_int : ∫ z in boxSetND e3 (4 * L), W1 z ≤ C_bulk / 4 := by
        have hi_c1 := integrableOn_box3_R_ksu (L := 4 * L) (continuous_const (y := M_L1 ^ 2))
        have hi_U1 := integrableOn_box3_R_ksu (L := 4 * L) (g := fun z =>
            ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ ^ 2)
          (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            ((continuous_const (y := -τ)).mul (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
            hU₁_cd.continuous).norm.pow 2)
        have hC1_le : C₁ / τ ^ 2 ≤ C₁ := div_le_self hC1_pos.le (by nlinarith only [hτ_ge1])
        calc ∫ z in boxSetND e3 (4 * L), W1 z
            = 32 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
                (M_L1 ^ 2 * V_4L + ∫ z in boxSetND e3 (4 * L),
                  ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ ^ 2) := by
              dsimp only [W1]
              rw [integral_const_mul, integral_add hi_c1 hi_U1, setIntegral_const, smul_eq_mul,
                Measure.real_def]; ring
          _ ≤ 32 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) * (M_L1 ^ 2 * V_4L + C₁) := by
              gcongr; exact hU₁_L2.trans hC1_le
          _ = C_bulk / 4 := by rw [hCbulk_eq]; ring
      change ∫ x in boxSetND e3 L, W1 (x + sL) ≤ _ at hb0
      change ∫ x in boxSetND e3 L, W1 (reflSign1 (x + sL)) ≤ _ at hb1
      change ∫ x in boxSetND e3 L, W1 (reflSign2 (x + sL)) ≤ _ at hb2
      change ∫ x in boxSetND e3 L, W1 (reflSign12 (x + sL)) ≤ _ at hb12
      calc ∫ x in boxSetND e3 L,
            ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
              ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2
          ≤ ∫ x in boxSetND e3 L, (W1 (x + sL) + W1 (reflSign1 (x + sL)) +
              W1 (reflSign2 (x + sL)) + W1 (reflSign12 (x + sL))) :=
            setIntegral_mono_on (integrableOn_box3_R_ksu (L := L)
              (hw_c.mul (((hq₁_c.sub hq₂_c).mul hv₁_cd.continuous).norm.pow 2)))
              (hi012.add hi12) (measurableSet_boxSetND e3 L) hpt_C
        _ = (∫ x in boxSetND e3 L, W1 (x + sL)) +
            (∫ x in boxSetND e3 L, W1 (reflSign1 (x + sL))) +
            (∫ x in boxSetND e3 L, W1 (reflSign2 (x + sL))) +
            (∫ x in boxSetND e3 L, W1 (reflSign12 (x + sL))) := by
            rw [integral_add hi012 hi12, integral_add hi01 hi2, integral_add hi0 hi1]
        _ ≤ C_bulk := by linarith only [hb0, hb1, hb2, hb12, hW1_int]
    have hA_bd : 3 * (R_max ^ 2 * E_max) * (2 * δ_lap + 2 * M_q ^ 2 * δ_val) ≤ 5 := by
      have ha : (R_max ^ 2 * E_max) * (2 * δ_lap) ≤ 1 := by
        calc _ ≤ (R_max ^ 2 * E_max) * (2 * (1 / (2 * R_max ^ 2 * E_max))) := by gcongr
          _ = 1 := by field_simp [hRmax_pos.ne', hEmax_pos.ne']
      have hb : (R_max ^ 2 * E_max) * (2 * M_q ^ 2 * δ_val) ≤ 1 / 2 := by
        calc _ ≤ (R_max ^ 2 * E_max) *
              (2 * M_q ^ 2 * (1 / (2 * (R_max ^ 2 * E_max) * (2 * M_q ^ 2)))) := by gcongr
          _ = 1 / 2 := by field_simp [hRmax_pos.ne', hEmax_pos.ne', hMq_pos.ne']
      linarith only [ha, hb]
    have hB_bd : 3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * (K_ap * η₁) ≤ 3 := by
      calc _ ≤ 3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) *
            (K_ap * (1 / (4 * M_q ^ 2 * R_max ^ 2 * E_max * K_ap))) := by gcongr
        _ = 3 := by field_simp [hRmax_pos.ne', hEmax_pos.ne', hMq_pos.ne', hKap_pos.ne']
    calc ∫ x in boxSetND e3 L,
          ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
            ‖-laplacian wN_val x + q₂ x * wN_val x‖ ^ 2
        ≤ ∫ x in boxSetND e3 L,
            (3 * (R_max ^ 2 * E_max) *
              ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 +
            3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * ‖u₁_val x - v₁ x‖ ^ 2 +
            3 * (ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
              ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2)) :=
          setIntegral_mono_on hi_lhs hi_ABC (measurableSet_boxSetND e3 L) hpt_3
      _ = 3 * (R_max ^ 2 * E_max) * (∫ x in boxSetND e3 L,
            ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) +
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) *
            (∫ x in boxSetND e3 L, ‖u₁_val x - v₁ x‖ ^ 2) +
          3 * (∫ x in boxSetND e3 L,
            ksuR hm hma (x + sL) ^ 2 * Real.exp (2 * τ * φ_m (x + sL)) *
              ‖(q₁ x - q₂ x) * v₁ x‖ ^ 2) := by
          rw [integral_add hi_AB hi_C, integral_add hi_A hi_B,
            integral_const_mul, integral_const_mul, integral_const_mul]
      _ ≤ 3 * (R_max ^ 2 * E_max) * (2 * δ_lap + 2 * M_q ^ 2 * δ_val) +
          3 * (R_max ^ 2 * E_max * (4 * M_q ^ 2)) * (K_ap * η₁) + 3 * C_bulk := by gcongr
      _ ≤ 3 * C_bulk + 8 := by linarith only [hA_bd, hB_bd]
  have hlo : L * τ * threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val ≤
      6 * C_bulk + 17 := by
    linarith only [hcarl, hbulk_nn, hbulk_rhs, hmeas_le1]
  rw [le_div_iff₀ hτ_pos]
  have hmul : L * (threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ wN_val * τ) ≤
      L * C_unm := by
    have hCeq : L * C_unm = 6 * C_bulk + 17 := by rw [hCunm_eq]; field_simp [hL.ne']
    rw [hCeq]; linarith only [hlo]
  exact le_of_mul_le_mul_left hmul hL

/-- Helper (Terms 1–3): Cauchy–Schwarz bounds for the three bulk error terms `≤ ε/8`, `≤ ε/8`,
and `≤ ε/16`. -/
private lemma wedge_moment_T123_bounds
    {L M_q K_ap B_w B_v2 η₁ η₂ δ_lap δ_val ε : ℝ}
    (_hL : 0 < L) (hMq_pos : 0 < M_q) (hKap_pos : 0 < K_ap)
    (hBw_pos : 0 < B_w) (hBv2_pos : 0 < B_v2) (hη2_pos : 0 < η₂) (hε : 0 < ε)
    (hBw_ge : ∀ (w_val : R3 → ℂ), (∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2) + 1 = B_w →
      ∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2 ≤ B_w)
    (hη2_eq : η₂ = (ε / (16 * Real.sqrt B_w)) ^ 2)
    (hη1_2 : η₁ ≤ (ε / (16 * (2 * M_q) * Real.sqrt B_v2)) ^ 2 / K_ap)
    (hδl_2 : δ_lap ≤ (ε / (32 * Real.sqrt B_v2)) ^ 2)
    (hδv_2 : δ_val ≤ (ε / (16 * Real.sqrt (η₂ + 1))) ^ 2)
    (hδv_3 : δ_val ≤ (ε / (32 * M_q * Real.sqrt B_v2)) ^ 2)
    {q₁ q₂ v₁ v₂ wN_val w_val u₁_val : R3 → ℂ}
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x ∈ closedBox3 L, ‖q₁ x‖ ≤ M_q) (hq₂_le : ∀ x ∈ closedBox3 L, ‖q₂ x‖ ≤ M_q)
    (hv₁_c : Continuous v₁) (hv₂_cd : ContDiff ℝ 2 v₂) (hwN_cd : ContDiff ℝ 2 wN_val)
    (hw_mem : MemLp w_val 2 (μBox3 L)) (hu1w_mem : MemLp u₁_val 2 (μBox3 L))
    (hw_Bw : (∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2) + 1 = B_w)
    (hv₂_res : ∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2 ≤ η₂)
    (hv₂_L2_le : ∫ x in boxSetND e3 L, ‖v₂ x‖ ^ 2 ≤ B_v2)
    (hwN_val_le : ∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2 ≤ δ_val)
    (hres_wN_diff : ∫ x in boxSetND e3 L,
      ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
      2 * δ_lap + 2 * M_q ^ 2 * δ_val)
    (hlift_err : ∫ x in boxSetND e3 L, ‖u₁_val x - v₁ x‖ ^ 2 ≤ K_ap * η₁) :
    ‖∫ x in boxSetND e3 L, wN_val x * (-laplacian v₂ x + q₂ x * v₂ x)‖ ≤ ε / 8 ∧
    ‖∫ x in boxSetND e3 L,
      ((-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x) * v₂ x‖ ≤ ε / 8 ∧
    ‖∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - v₁ x) * v₂ x‖ ≤ ε / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · have hlap2_c : Continuous (laplacian v₂) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₂)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hv₂_cd
    have hr2_c : Continuous (fun x => -laplacian v₂ x + q₂ x * v₂ x) :=
      hlap2_c.neg.add (hq₂_c.mul hv₂_cd.continuous)
    have hcs1 := norm_setIntegral_mul_le_box3_L2 (L := L)
      (memLp_two_μBox3_of_continuous L hwN_cd.continuous)
      (memLp_two_μBox3_of_continuous L hr2_c)
    have hwN_norm : Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x‖ ^ 2) ≤
        Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) + Real.sqrt B_w := by
      let fl := (memLp_two_μBox3_of_continuous L hwN_cd.continuous).toLp wN_val
      let gl := hw_mem.toLp w_val
      have htri := norm_add_le (fl - gl) gl
      rw [sub_add_cancel] at htri
      have hn1 : ‖fl‖ = Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg fl), L2_norm_sq_eq_setIntegral_box3]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [(memLp_two_μBox3_of_continuous L hwN_cd.continuous).coeFn_toLp]
          with x hx; rw [hx]
      have hn2 : ‖fl - gl‖ = Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) := by
        rw [← Real.sqrt_sq (norm_nonneg (fl - gl)), L2_norm_sq_eq_setIntegral_box3]
        congr 1; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub fl gl,
          (memLp_two_μBox3_of_continuous L hwN_cd.continuous).coeFn_toLp,
          hw_mem.coeFn_toLp] with x hs h1 h2
        have hs' : ((fl - gl : Lp ℂ 2 (μBox3 L)) : R3 → ℂ) x =
            (fl : R3 → ℂ) x - (gl : R3 → ℂ) x := hs
        rw [hs', h1, h2]
      have hn3 : ‖gl‖ ≤ Real.sqrt B_w := by
        rw [← Real.sqrt_sq (norm_nonneg gl), L2_norm_sq_eq_setIntegral_box3]
        apply Real.sqrt_le_sqrt
        have heq : ∫ x in boxSetND e3 L, ‖(gl : R3 → ℂ) x‖ ^ 2 =
            ∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hw_mem.coeFn_toLp] with x hx; rw [hx]
        rw [heq]; exact hBw_ge w_val hw_Bw
      rw [← hn1, ← hn2]; linarith only [htri, hn3]
    have ha : Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) *
        Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2) ≤ ε / 16 := by
      have h1 : Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) ≤
          ε / (16 * Real.sqrt (η₂ + 1)) := by
        calc _ ≤ Real.sqrt ((ε / (16 * Real.sqrt (η₂ + 1))) ^ 2) :=
              Real.sqrt_le_sqrt (hwN_val_le.trans hδv_2)
          _ = ε / (16 * Real.sqrt (η₂ + 1)) := Real.sqrt_sq (by positivity)
      have h2 : Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2) ≤
          Real.sqrt (η₂ + 1) := Real.sqrt_le_sqrt (by linarith only [hv₂_res])
      calc _ ≤ (ε / (16 * Real.sqrt (η₂ + 1))) * Real.sqrt (η₂ + 1) :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
        _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < η₂ + 1)).ne']
    have hb : Real.sqrt B_w *
        Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2) ≤ ε / 16 := by
      have h2 : Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2) ≤
          ε / (16 * Real.sqrt B_w) := by
        calc _ ≤ Real.sqrt η₂ := Real.sqrt_le_sqrt hv₂_res
          _ = ε / (16 * Real.sqrt B_w) := by rw [hη2_eq]; exact Real.sqrt_sq (by positivity)
      calc _ ≤ Real.sqrt B_w * (ε / (16 * Real.sqrt B_w)) :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr hBw_pos).ne']
    calc _ ≤ Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x‖ ^ 2) *
              Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2) := hcs1
      _ ≤ (Real.sqrt (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) + Real.sqrt B_w) *
            Real.sqrt (∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hwN_norm (Real.sqrt_nonneg _)
      _ ≤ ε / 16 + ε / 16 := by rw [add_mul]; linarith only [ha, hb]
      _ = ε / 8 := by ring
  · have hlap_c : Continuous (laplacian wN_val) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 wN_val)]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hwN_cd
    have h_mA : MemLp (fun x => (-laplacian wN_val x + q₂ x * wN_val x) -
        (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) := by
      have h1 := memLp_two_μBox3_of_continuous L (hlap_c.neg.add (hq₂_c.mul hwN_cd.continuous))
      have h2 : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) :=
        (hu1w_mem.norm.const_mul (2 * M_q)).mono'
          ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul hu1w_mem.aestronglyMeasurable)
          ((ae_restrict_mem (measurableSet_boxSetND e3 L)).mono fun x hx => by
            have hxC := boxSetND_subset_closedBox3 L hx
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right
              ((norm_sub_le _ _).trans (by linarith [hq₁_le x hxC, hq₂_le x hxC])) (norm_nonneg _))
      exact h1.sub h2
    have hcs := norm_setIntegral_mul_le_box3_L2 (L := L) h_mA
      (memLp_two_μBox3_of_continuous L hv₂_cd.continuous)
    have hrad : 2 * δ_lap + 2 * M_q ^ 2 * δ_val ≤ (ε / (8 * Real.sqrt B_v2)) ^ 2 := by
      have ha : 2 * δ_lap ≤ 2 * (ε / (32 * Real.sqrt B_v2)) ^ 2 := by linarith only [hδl_2]
      have hb : 2 * M_q ^ 2 * δ_val ≤ 2 * (ε / (32 * Real.sqrt B_v2)) ^ 2 := by
        calc 2 * M_q ^ 2 * δ_val ≤ 2 * M_q ^ 2 * (ε / (32 * M_q * Real.sqrt B_v2)) ^ 2 := by gcongr
          _ = 2 * (ε / (32 * Real.sqrt B_v2)) ^ 2 := by field_simp [hMq_pos.ne']
      have hc : 4 * (ε / (32 * Real.sqrt B_v2)) ^ 2 ≤ (ε / (8 * Real.sqrt B_v2)) ^ 2 := by
        have h16 : (ε / (8 * Real.sqrt B_v2)) ^ 2 = 16 * (ε / (32 * Real.sqrt B_v2)) ^ 2 := by ring
        rw [h16]; nlinarith only [sq_nonneg (ε / (32 * Real.sqrt B_v2))]
      linarith only [ha, hb, hc]
    calc _ ≤ Real.sqrt ((ε / (8 * Real.sqrt B_v2)) ^ 2) * Real.sqrt B_v2 :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hres_wN_diff.trans hrad))
            (Real.sqrt_le_sqrt hv₂_L2_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (ε / (8 * Real.sqrt B_v2)) * Real.sqrt B_v2 := by rw [Real.sqrt_sq (by positivity)]
      _ = ε / 8 := by field_simp [(Real.sqrt_pos.mpr hBv2_pos).ne']
  · have h_mB : MemLp (fun x => (q₁ x - q₂ x) * (u₁_val x - v₁ x)) 2 (μBox3 L) :=
      ((hu1w_mem.sub (memLp_two_μBox3_of_continuous L hv₁_c)).norm.const_mul (2 * M_q)).mono'
        ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul
          (hu1w_mem.aestronglyMeasurable.sub hv₁_c.aestronglyMeasurable))
        ((ae_restrict_mem (measurableSet_boxSetND e3 L)).mono fun x hx => by
          have hxC := boxSetND_subset_closedBox3 L hx
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (by linarith [hq₁_le x hxC, hq₂_le x hxC])) (norm_nonneg _))
    have hcs := norm_setIntegral_mul_le_box3_L2 (L := L) h_mB
      (memLp_two_μBox3_of_continuous L hv₂_cd.continuous)
    have hB_int : ∫ x in boxSetND e3 L, ‖(q₁ x - q₂ x) * (u₁_val x - v₁ x)‖ ^ 2 ≤
        (2 * M_q) ^ 2 * (K_ap * η₁) := by
      have hi_l := (memLp_two_iff_integrable_sq_norm h_mB.aestronglyMeasurable).mp h_mB
      have hi_r : Integrable (fun x => (2 * M_q) ^ 2 * ‖u₁_val x - v₁ x‖ ^ 2) (μBox3 L) :=
        ((memLp_two_iff_integrable_sq_norm
            (hu1w_mem.sub (memLp_two_μBox3_of_continuous L hv₁_c)).aestronglyMeasurable).mp
          (hu1w_mem.sub (memLp_two_μBox3_of_continuous L hv₁_c))).const_mul _
      calc _ ≤ ∫ x in boxSetND e3 L, (2 * M_q) ^ 2 * ‖u₁_val x - v₁ x‖ ^ 2 :=
            integral_mono_ae hi_l hi_r
              ((ae_restrict_mem (measurableSet_boxSetND e3 L)).mono fun x hx => by
                have hxC := boxSetND_subset_closedBox3 L hx
                dsimp only; rw [norm_mul, mul_pow]
                have hq0 : ‖q₁ x - q₂ x‖ ≤ 2 * M_q :=
                  (norm_sub_le (q₁ x) (q₂ x)).trans (by linarith only [hq₁_le x hxC, hq₂_le x hxC])
                exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq0 2)
                  (sq_nonneg _))
        _ = (2 * M_q) ^ 2 * ∫ x in boxSetND e3 L, ‖u₁_val x - v₁ x‖ ^ 2 := integral_const_mul _ _
        _ ≤ (2 * M_q) ^ 2 * (K_ap * η₁) := by gcongr
    have hη1_2' : K_ap * η₁ ≤ (ε / (16 * (2 * M_q) * Real.sqrt B_v2)) ^ 2 := by
      calc K_ap * η₁ ≤ K_ap * ((ε / (16 * (2 * M_q) * Real.sqrt B_v2)) ^ 2 / K_ap) := by gcongr
        _ = _ := by field_simp [hKap_pos.ne']
    have hrad : (2 * M_q) ^ 2 * (K_ap * η₁) ≤ (ε / (16 * Real.sqrt B_v2)) ^ 2 := by
      calc _ ≤ (2 * M_q) ^ 2 * (ε / (16 * (2 * M_q) * Real.sqrt B_v2)) ^ 2 := by gcongr
        _ = (ε / (16 * Real.sqrt B_v2)) ^ 2 := by field_simp [hMq_pos.ne']
    calc _ ≤ Real.sqrt ((ε / (16 * Real.sqrt B_v2)) ^ 2) * Real.sqrt B_v2 :=
          hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hB_int.trans hrad))
            (Real.sqrt_le_sqrt hv₂_L2_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      _ = (ε / (16 * Real.sqrt B_v2)) * Real.sqrt B_v2 := by rw [Real.sqrt_sq (by positivity)]
      _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr hBv2_pos).ne']

/-- Helper: reflection image bound `∫_{Q_{2L}} g(S y) ≤ ∫_{Q_{4L}} g(z)` for any coordinate-sign
isometry `S : R3 ≃ₗᵢ[ℝ] R3`. -/
private lemma setIntegral_box2L_refl_le_box4L {L : ℝ} (hL : 0 < L) (S : R3 ≃ₗᵢ[ℝ] R3)
    (hSabs : ∀ (z : R3) (k : Fin 3), |S z k| = |z k|)
    {g : R3 → ℝ} (hg : Continuous g) (hgnn : ∀ z : R3, 0 ≤ g z) :
    ∫ y in boxSetND e3 (2 * L), g (S y) ≤ ∫ z in boxSetND e3 (4 * L), g z := by
  have hemb := S.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have himg_sub : S '' boxSetND e3 (2 * L) ⊆ boxSetND e3 (4 * L) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mem_boxSetND_e3_iff] at hy ⊢; intro k
    have hk := hy k
    have hab : |S y k| ≤ L := by
      rw [hSabs y k, abs_le]; exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
    rw [abs_le] at hab; constructor <;> linarith [hab.1, hab.2]
  rw [← S.measurePreserving.setIntegral_image_emb hemb]
  exact setIntegral_mono_set (integrableOn_box3_R_ksu (L := 4 * L) hg)
    (Filter.Eventually.of_forall hgnn) (Filter.Eventually.of_forall himg_sub)

/-- Helper (Term 4 + 3 Reflected Cross Terms): folds `∫_{Q_L} (q₁ - q₂) v₁ v₂` onto `Q_{2L}` via
`wedge_quadrant_sum_eq_doubled_box` and separates `I_tgt` + the 3 non-stationary-phase leading
reflected integrals from all `O(1/τ)` CGO remainders! -/
private lemma wedge_moment_T4_and_cross_bound
    {L a m M_q M_L1 M_L2 C₁ C₂ C_rem c s ξ τ : ℝ} {n : ℕ}
    (hL : 0 < L) (hm : 0 < m) (hm2L : L < m) (hma : m < a)
    (hMq_pos : 0 < M_q) (hML1_pos : 0 < M_L1) (hML2_pos : 0 < M_L2)
    (hC1_pos : 0 < C₁) (hC2_pos : 0 < C₂) (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ)
    (hCrem_eq : C_rem = 8 * M_q *
      (M_L1 * Real.sqrt (volume (boxSetND e3 (2 * L))).toReal * Real.sqrt C₂ +
       M_L2 * Real.sqrt (volume (boxSetND e3 (2 * L))).toReal * Real.sqrt C₁ +
       Real.sqrt C₁ * Real.sqrt C₂))
    (hLead1_bd : ∀ y ∈ closedBox3 (2 * L),
      ‖((Real.exp (-τ * ksuLogR hm hma y) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ y‖ ≤ M_L1)
    (hLead2_bd : ∀ y ∈ closedBox3 (2 * L),
      ‖((Real.exp (τ * ksuLogR hm hma y) : ℝ) : ℂ) * ksuLead2 hm hma c s τ y‖ ≤ M_L2)
    {q₁ q₂ qt₁ qt₂ U₁ U₂ : R3 → ℂ}
    (hqt₁_c : Continuous qt₁) (hqt₂_c : Continuous qt₂)
    (hqt₁_le : ∀ y ∈ closedBox3 (2 * L), ‖qt₁ y‖ ≤ M_q)
    (hqt₂_le : ∀ y ∈ closedBox3 (2 * L), ‖qt₂ y‖ ≤ M_q)
    (hq₁_eq : ∀ x ∈ boxSetND e3 L, q₁ x = qt₁ (x + wedgeShift L))
    (hq₂_eq : ∀ x ∈ boxSetND e3 L, q₂ x = qt₂ (x + wedgeShift L))
    (hqt₁_s1 : ∀ y : R3, qt₁ (reflSign1 y) = qt₁ y) (hqt₁_s2 : ∀ y : R3, qt₁ (reflSign2 y) = qt₁ y)
    (hqt₂_s1 : ∀ y : R3, qt₂ (reflSign1 y) = qt₂ y) (hqt₂_s2 : ∀ y : R3, qt₂ (reflSign2 y) = qt₂ y)
    (hdiff_x0 : ∀ y : R3, L / 2 ≤ |y 0| → qt₁ y - qt₂ y = 0)
    (hU₁_c : Continuous U₁) (hU₂_c : Continuous U₂)
    (hU₁_L2 : ∫ z in boxSetND e3 (4 * L),
      ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₁ z‖ ^ 2 ≤ C₁ / τ ^ 2)
    (hU₂_L2 : ∫ z in boxSetND e3 (4 * L),
      ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2 ≤ C₂ / τ ^ 2) :
    let u₁_4L : R3 → ℂ := fun y => ksuLead1 hm hma c s ξ n τ y + U₁ y
    let u₂_4L : R3 → ℂ := fun y => ksuLead2 hm hma c s τ y + U₂ y
    ‖(∫ x in boxSetND e3 L, (q₁ x - q₂ x) * wedgeAntisym L u₁_4L x * wedgeAntisym L u₂_4L x) -
      ((∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) * (((a - y 0)⁻¹ : ℝ) : ℂ) *
          ksuZ hm hma c s y ^ n *
          Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ))) -
       (∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
          ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign1 y)) -
       (∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
          ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign2 y)) +
       (∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
          ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign12 y)))‖ ≤
      C_rem / τ := by
  intro u₁_4L u₂_4L
  set V_2L : ℝ := (volume (boxSetND e3 (2 * L))).toReal
  let F : R3 → ℂ := fun y => qt₁ y - qt₂ y
  have hF_c : Continuous F := hqt₁_c.sub hqt₂_c
  have hL1_c : Continuous (ksuLead1 hm hma c s ξ n τ) :=
    (contDiff_ksuLead1 hm hma c s ξ n τ (n := 1)).continuous
  have hL2_c : Continuous (ksuLead2 hm hma c s τ) :=
    (contDiff_ksuLead2 hm hma c s τ (n := 1)).continuous
  have hu₁_c : Continuous u₁_4L := hL1_c.add hU₁_c
  have hu₂_c : Continuous u₂_4L := hL2_c.add hU₂_c
  have hfold : ∫ x in boxSetND e3 L,
        (q₁ x - q₂ x) * wedgeAntisym L u₁_4L x * wedgeAntisym L u₂_4L x =
      ∫ y in boxSetND e3 (2 * L),
        F y * u₁_4L y *
          (u₂_4L y - u₂_4L (reflSign1 y) - u₂_4L (reflSign2 y) + u₂_4L (reflSign12 y)) := by
    have hcongr : ∫ x in boxSetND e3 L,
          (q₁ x - q₂ x) * wedgeAntisym L u₁_4L x * wedgeAntisym L u₂_4L x =
        ∫ x in boxSetND e3 L,
          F (x + wedgeShift L) * wedgeAntisym L u₁_4L x * wedgeAntisym L u₂_4L x :=
      setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x hx => by
        dsimp only [F]; rw [hq₁_eq x hx, hq₂_eq x hx]
    rw [hcongr]
    exact wedge_quadrant_sum_eq_doubled_box hL hF_c hu₁_c hu₂_c
      (fun y => by dsimp only [F]; rw [hqt₁_s1, hqt₂_s1])
      (fun y => by dsimp only [F]; rw [hqt₁_s2, hqt₂_s2]) hdiff_x0
  let e_m : R3 → ℂ := fun y => ((Real.exp (-τ * ksuLogR hm hma y) : ℝ) : ℂ)
  let e_p : R3 → ℂ := fun y => ((Real.exp (τ * ksuLogR hm hma y) : ℝ) : ℂ)
  have hem_c : Continuous e_m := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_const (y := -τ)).mul (contDiff_ksuLogR hm hma (n := 1)).continuous))
  have hep_c : Continuous e_p := Complex.continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_const (y := τ)).mul (contDiff_ksuLogR hm hma (n := 1)).continuous))
  have hpair : ∀ {f g : R3 → ℂ}, Continuous f → Continuous g →
      ‖∫ y in boxSetND e3 (2 * L), F y * f y * g y‖ ≤
        2 * M_q * Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖f y‖ ^ 2) *
          Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖g y‖ ^ 2) := fun {f g} hf hg => by
    have hcs := norm_setIntegral_mul_le_box3_L2 (L := 2 * L)
      (memLp_two_μBox3_of_continuous (2 * L) (hF_c.mul hf))
      (memLp_two_μBox3_of_continuous (2 * L) hg)
    have hqf : ∫ y in boxSetND e3 (2 * L), ‖F y * f y‖ ^ 2 ≤
        (2 * M_q) ^ 2 * ∫ y in boxSetND e3 (2 * L), ‖f y‖ ^ 2 := by
      have hi_r : IntegrableOn (fun y => (2 * M_q) ^ 2 * ‖f y‖ ^ 2)
          (boxSetND e3 (2 * L)) volume :=
        (integrableOn_box3_R_ksu (L := 2 * L) (g := fun y => ‖f y‖ ^ 2) (hf.norm.pow 2)).const_mul _
      calc _ ≤ ∫ y in boxSetND e3 (2 * L), (2 * M_q) ^ 2 * ‖f y‖ ^ 2 :=
            setIntegral_mono_on (integrableOn_box3_R_ksu (L := 2 * L) ((hF_c.mul hf).norm.pow 2))
              hi_r (measurableSet_boxSetND e3 (2 * L)) fun y hy => by
              have hyC := boxSetND_subset_closedBox3 (2 * L) hy
              change ‖F y * f y‖ ^ 2 ≤ _
              rw [norm_mul, mul_pow]
              have hq0 : ‖F y‖ ≤ 2 * M_q :=
                (norm_sub_le (qt₁ y) (qt₂ y)).trans
                  (by linarith only [hqt₁_le y hyC, hqt₂_le y hyC])
              exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hq0 2)
                (sq_nonneg _)
        _ = _ := integral_const_mul _ _
    calc _ ≤ Real.sqrt ((2 * M_q) ^ 2 * ∫ y in boxSetND e3 (2 * L), ‖f y‖ ^ 2) *
              Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖g y‖ ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hqf) (Real.sqrt_nonneg _))
      _ = 2 * M_q * Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖f y‖ ^ 2) *
            Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖g y‖ ^ 2) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  -- General single-reflection remainder bound for S ∈ {refl, reflSign1LIE, reflSign2LIE, reflSign
  have hsingle_rem : ∀ (S : R3 ≃ₗᵢ[ℝ] R3),
      (∀ (y : R3) (k : Fin 3), |S y k| = |y k|) →
      (∀ y : R3, ksuLogR hm hma (S y) = ksuLogR hm hma y) →
      ‖(∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (S y)) -
        (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
          ksuLead2 hm hma c s τ (S y))‖ ≤ (C_rem / 4) / τ := by
    intro S hSabs hSlog
    have hSc : Continuous (S : R3 → R3) := S.continuous
    have he_cancel : ∀ y : R3, e_m y * e_p (S y) = 1 := fun y => by
      dsimp only [e_m, e_p]; rw [hSlog y, ← Complex.ofReal_mul, ← Real.exp_add]
      have h0 : -τ * ksuLogR hm hma y + τ * ksuLogR hm hma y = 0 := by ring
      rw [h0, Real.exp_zero, Complex.ofReal_one]
    have hi0 : IntegrableOn (fun y => F y * u₁_4L y * u₂_4L (S y)) (boxSetND e3 (2 * L)) volume :=
      integrableOn_box3_C_ksu (L := 2 * L) ((hF_c.mul hu₁_c).mul (hu₂_c.comp hSc))
    have hiL : IntegrableOn (fun y => F y * ksuLead1 hm hma c s ξ n τ y *
        ksuLead2 hm hma c s τ (S y)) (boxSetND e3 (2 * L)) volume :=
      integrableOn_box3_C_ksu (L := 2 * L) ((hF_c.mul hL1_c).mul (hL2_c.comp hSc))
    have hi1 : IntegrableOn (fun y => F y * (e_m y * ksuLead1 hm hma c s ξ n τ y) *
        (e_p (S y) * U₂ (S y))) (boxSetND e3 (2 * L)) volume :=
      integrableOn_box3_C_ksu (L := 2 * L)
        ((hF_c.mul (hem_c.mul hL1_c)).mul ((hep_c.comp hSc).mul (hU₂_c.comp hSc)))
    have hi2 : IntegrableOn (fun y => F y * (e_m y * U₁ y) *
        (e_p (S y) * ksuLead2 hm hma c s τ (S y))) (boxSetND e3 (2 * L)) volume :=
      integrableOn_box3_C_ksu (L := 2 * L)
        ((hF_c.mul (hem_c.mul hU₁_c)).mul ((hep_c.comp hSc).mul (hL2_c.comp hSc)))
    have hi3 : IntegrableOn (fun y => F y * (e_m y * U₁ y) *
        (e_p (S y) * U₂ (S y))) (boxSetND e3 (2 * L)) volume :=
      integrableOn_box3_C_ksu (L := 2 * L)
        ((hF_c.mul (hem_c.mul hU₁_c)).mul ((hep_c.comp hSc).mul (hU₂_c.comp hSc)))
    have hi12 : IntegrableOn (fun y => F y * (e_m y * ksuLead1 hm hma c s ξ n τ y) *
        (e_p (S y) * U₂ (S y)) + F y * (e_m y * U₁ y) *
        (e_p (S y) * ksuLead2 hm hma c s τ (S y))) (boxSetND e3 (2 * L)) volume := hi1.add hi2
    have hsub_eq : (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (S y)) -
        (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
          ksuLead2 hm hma c s τ (S y)) =
        (∫ y in boxSetND e3 (2 * L), F y * (e_m y * ksuLead1 hm hma c s ξ n τ y) *
          (e_p (S y) * U₂ (S y))) +
        (∫ y in boxSetND e3 (2 * L), F y * (e_m y * U₁ y) *
          (e_p (S y) * ksuLead2 hm hma c s τ (S y))) +
        (∫ y in boxSetND e3 (2 * L), F y * (e_m y * U₁ y) * (e_p (S y) * U₂ (S y))) := by
      rw [← integral_sub hi0 hiL, ← integral_add hi1 hi2, ← integral_add hi12 hi3]
      refine setIntegral_congr_fun (measurableSet_boxSetND e3 (2 * L)) fun y _ => ?_
      have hc := he_cancel y
      dsimp only [u₁_4L, u₂_4L]
      calc F y * (ksuLead1 hm hma c s ξ n τ y + U₁ y) * (ksuLead2 hm hma c s τ (S y) + U₂ (S y)) -
            F y * ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (S y)
          = F y * (e_m y * e_p (S y)) * ksuLead1 hm hma c s ξ n τ y * U₂ (S y) +
            F y * (e_m y * e_p (S y)) * U₁ y * ksuLead2 hm hma c s τ (S y) +
            F y * (e_m y * e_p (S y)) * U₁ y * U₂ (S y) := by rw [hc]; ring
        _ = _ := by ring
    have hL1_sq : ∫ y in boxSetND e3 (2 * L), ‖e_m y * ksuLead1 hm hma c s ξ n τ y‖ ^ 2 ≤
        M_L1 ^ 2 * V_2L := by
      calc _ ≤ ∫ _y in boxSetND e3 (2 * L), M_L1 ^ 2 :=
            setIntegral_mono_on
              (integrableOn_box3_R_ksu (L := 2 * L) ((hem_c.mul hL1_c).norm.pow 2))
              (integrableOn_box3_R_ksu (L := 2 * L) continuous_const)
              (measurableSet_boxSetND e3 (2 * L)) fun y hy =>
              pow_le_pow_left₀ (norm_nonneg _)
                (hLead1_bd y (boxSetND_subset_closedBox3 (2 * L) hy)) 2
        _ = M_L1 ^ 2 * V_2L := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
    have hL2_sq : ∫ y in boxSetND e3 (2 * L), ‖e_p (S y) * ksuLead2 hm hma c s τ (S y)‖ ^ 2 ≤
        M_L2 ^ 2 * V_2L := by
      calc _ ≤ ∫ _y in boxSetND e3 (2 * L), M_L2 ^ 2 :=
            setIntegral_mono_on (integrableOn_box3_R_ksu (L := 2 * L)
                (((hep_c.comp hSc).mul (hL2_c.comp hSc)).norm.pow 2))
              (integrableOn_box3_R_ksu (L := 2 * L) continuous_const)
              (measurableSet_boxSetND e3 (2 * L)) fun y hy => by
              have hSy : S y ∈ closedBox3 (2 * L) := by
                rw [mem_closedBox3_iff]; intro k; rw [hSabs y k]
                exact mem_closedBox3_iff.mp (boxSetND_subset_closedBox3 (2 * L) hy) k
              exact pow_le_pow_left₀ (norm_nonneg _) (hLead2_bd (S y) hSy) 2
        _ = M_L2 ^ 2 * V_2L := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]; ring
    have hU1_2L : ∫ y in boxSetND e3 (2 * L), ‖e_m y * U₁ y‖ ^ 2 ≤ C₁ / τ ^ 2 :=
      (setIntegral_mono_set (integrableOn_box3_R_ksu (L := 4 * L)
          (g := fun y => ‖e_m y * U₁ y‖ ^ 2) ((hem_c.mul hU₁_c).norm.pow 2))
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall (boxSetND_e3_mono (by linarith : 2 * L ≤ 4 * L)))).trans
        hU₁_L2
    have hU2_2L : ∫ y in boxSetND e3 (2 * L), ‖e_p (S y) * U₂ (S y)‖ ^ 2 ≤ C₂ / τ ^ 2 :=
      (setIntegral_box2L_refl_le_box4L hL S hSabs (g := fun z => ‖e_p z * U₂ z‖ ^ 2)
        ((hep_c.mul hU₂_c).norm.pow 2) (fun _ => sq_nonneg _)).trans hU₂_L2
    have hb1 : ‖∫ y in boxSetND e3 (2 * L), F y * (e_m y * ksuLead1 hm hma c s ξ n τ y) *
          (e_p (S y) * U₂ (S y))‖ ≤ 2 * M_q * (M_L1 * Real.sqrt V_2L * (Real.sqrt C₂ / τ)) := by
      have h := hpair (hem_c.mul hL1_c) ((hep_c.comp hSc).mul (hU₂_c.comp hSc))
      have h1 : Real.sqrt (∫ y in boxSetND e3 (2 * L),
            ‖e_m y * ksuLead1 hm hma c s ξ n τ y‖ ^ 2) ≤ M_L1 * Real.sqrt V_2L :=
        (Real.sqrt_le_sqrt hL1_sq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hML1_pos.le])
      have h2 : Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖e_p (S y) * U₂ (S y)‖ ^ 2) ≤
          Real.sqrt C₂ / τ :=
        (Real.sqrt_le_sqrt hU2_2L).trans_eq
          (by rw [Real.sqrt_div hC2_pos.le, Real.sqrt_sq hτ_pos.le])
      calc _ ≤ 2 * M_q * (M_L1 * Real.sqrt V_2L) * (Real.sqrt C₂ / τ) :=
            h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (Real.sqrt_nonneg _) (by positivity))
        _ = _ := by ring
    have hb2 : ‖∫ y in boxSetND e3 (2 * L), F y * (e_m y * U₁ y) *
          (e_p (S y) * ksuLead2 hm hma c s τ (S y))‖ ≤
        2 * M_q * (M_L2 * Real.sqrt V_2L * (Real.sqrt C₁ / τ)) := by
      have h := hpair (hem_c.mul hU₁_c) ((hep_c.comp hSc).mul (hL2_c.comp hSc))
      have h1 : Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖e_m y * U₁ y‖ ^ 2) ≤ Real.sqrt C₁ / τ :=
        (Real.sqrt_le_sqrt hU1_2L).trans_eq
          (by rw [Real.sqrt_div hC1_pos.le, Real.sqrt_sq hτ_pos.le])
      have h2 : Real.sqrt (∫ y in boxSetND e3 (2 * L),
            ‖e_p (S y) * ksuLead2 hm hma c s τ (S y)‖ ^ 2) ≤ M_L2 * Real.sqrt V_2L :=
        (Real.sqrt_le_sqrt hL2_sq).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq hML2_pos.le])
      calc _ ≤ 2 * M_q * (Real.sqrt C₁ / τ) * (M_L2 * Real.sqrt V_2L) :=
            h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (Real.sqrt_nonneg _) (by positivity))
        _ = _ := by ring
    have hb3 : ‖∫ y in boxSetND e3 (2 * L), F y * (e_m y * U₁ y) * (e_p (S y) * U₂ (S y))‖ ≤
        2 * M_q * (Real.sqrt C₁ * Real.sqrt C₂ / τ) := by
      have h := hpair (hem_c.mul hU₁_c) ((hep_c.comp hSc).mul (hU₂_c.comp hSc))
      have h1 : Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖e_m y * U₁ y‖ ^ 2) ≤ Real.sqrt C₁ / τ :=
        (Real.sqrt_le_sqrt hU1_2L).trans_eq
          (by rw [Real.sqrt_div hC1_pos.le, Real.sqrt_sq hτ_pos.le])
      have h2 : Real.sqrt (∫ y in boxSetND e3 (2 * L), ‖e_p (S y) * U₂ (S y)‖ ^ 2) ≤
          Real.sqrt C₂ / τ :=
        (Real.sqrt_le_sqrt hU2_2L).trans_eq
          (by rw [Real.sqrt_div hC2_pos.le, Real.sqrt_sq hτ_pos.le])
      have hτ2 : Real.sqrt C₁ * Real.sqrt C₂ / τ ^ 2 ≤ Real.sqrt C₁ * Real.sqrt C₂ / τ := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hτ_pos) hτ_pos]
        exact mul_le_mul_of_nonneg_left (by nlinarith only [hτ_ge1, hτ_pos]) (by positivity)
      calc _ ≤ 2 * M_q * (Real.sqrt C₁ / τ) * (Real.sqrt C₂ / τ) :=
            h.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) h2
              (Real.sqrt_nonneg _) (by positivity))
        _ = 2 * M_q * (Real.sqrt C₁ * Real.sqrt C₂ / τ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hτ2 (by positivity)
    rw [hsub_eq]
    have hcomb : 2 * M_q * (M_L1 * Real.sqrt V_2L * (Real.sqrt C₂ / τ)) +
        2 * M_q * (M_L2 * Real.sqrt V_2L * (Real.sqrt C₁ / τ)) +
        2 * M_q * (Real.sqrt C₁ * Real.sqrt C₂ / τ) = (C_rem / 4) / τ := by
      rw [hCrem_eq]; ring
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    linarith only [hb1, hb2, hb3, hcomb]
  -- Apply hsingle_rem to id, reflSign1LIE, reflSign2LIE, reflSign12LIE
  have h0 := hsingle_rem (LinearIsometryEquiv.refl ℝ R3) (fun _ _ => rfl) (fun _ => rfl)
  have h1 := hsingle_rem reflSign1LIE
    (fun y k => by fin_cases k <;> simp [reflSign1LIE, reflSign1])
    (fun y => ksuLogR_reflSign1 hm hma y)
  have h2 := hsingle_rem reflSign2LIE
    (fun y k => by fin_cases k <;> simp [reflSign2LIE, reflSign2])
    (fun y => ksuLogR_reflSign2 hm hma y)
  have h12 := hsingle_rem reflSign12LIE
    (fun y k => by fin_cases k <;> simp [reflSign12LIE, reflSign12])
    (fun y => ksuLogR_reflSign12 hm hma y)
  -- Rewrite the id leading integral via ksuLead1_mul_ksuLead2
  have h0_tgt : ∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
        ksuLead2 hm hma c s τ y =
      ∫ y in boxSetND e3 (2 * L), F y * (((a - y 0)⁻¹ : ℝ) : ℂ) *
        ksuZ hm hma c s y ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ)) := by
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 (2 * L)) fun y hy => ?_
    have hy0 : |y 0| < m := by
      have hk := mem_closedBox3_iff.mp (boxSetND_subset_closedBox3 (2 * L) hy) 0
      linarith only [hk, hm2L]
    rw [mul_assoc, ksuLead1_mul_ksuLead2 hm hma c s ξ n τ hy0]; ring
  change ‖(∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L y) -
    (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
      ksuLead2 hm hma c s τ y)‖ ≤ _ at h0
  rw [h0_tgt] at h0
  change ‖(∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign1 y)) -
    (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
      ksuLead2 hm hma c s τ (reflSign1 y))‖ ≤ _ at h1
  change ‖(∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign2 y)) -
    (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
      ksuLead2 hm hma c s τ (reflSign2 y))‖ ≤ _ at h2
  change ‖(∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign12 y)) -
    (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
      ksuLead2 hm hma c s τ (reflSign12 y))‖ ≤ _ at h12
  -- Split the folded integral into the 4 sign terms
  have hR1c : Continuous reflSign1 := (contDiff_reflSign1 (n := 1)).continuous
  have hR2c : Continuous reflSign2 := (contDiff_reflSign2 (n := 1)).continuous
  have hR12c : Continuous reflSign12 := (contDiff_reflSign12 (n := 1)).continuous
  have hi_0 : IntegrableOn (fun y => F y * u₁_4L y * u₂_4L y) (boxSetND e3 (2 * L)) volume :=
    integrableOn_box3_C_ksu (L := 2 * L) ((hF_c.mul hu₁_c).mul hu₂_c)
  have hi_1 : IntegrableOn (fun y => F y * u₁_4L y * u₂_4L (reflSign1 y))
      (boxSetND e3 (2 * L)) volume :=
    integrableOn_box3_C_ksu (L := 2 * L) ((hF_c.mul hu₁_c).mul (hu₂_c.comp hR1c))
  have hi_2 : IntegrableOn (fun y => F y * u₁_4L y * u₂_4L (reflSign2 y))
      (boxSetND e3 (2 * L)) volume :=
    integrableOn_box3_C_ksu (L := 2 * L) ((hF_c.mul hu₁_c).mul (hu₂_c.comp hR2c))
  have hi_12 : IntegrableOn (fun y => F y * u₁_4L y * u₂_4L (reflSign12 y))
      (boxSetND e3 (2 * L)) volume :=
    integrableOn_box3_C_ksu (L := 2 * L) ((hF_c.mul hu₁_c).mul (hu₂_c.comp hR12c))
  have hi_01 : IntegrableOn (fun y => F y * u₁_4L y * u₂_4L y -
      F y * u₁_4L y * u₂_4L (reflSign1 y)) (boxSetND e3 (2 * L)) volume := hi_0.sub hi_1
  have hi_012 : IntegrableOn (fun y => F y * u₁_4L y * u₂_4L y -
      F y * u₁_4L y * u₂_4L (reflSign1 y) -
      F y * u₁_4L y * u₂_4L (reflSign2 y)) (boxSetND e3 (2 * L)) volume := hi_01.sub hi_2
  have hfold_split : ∫ y in boxSetND e3 (2 * L),
        F y * u₁_4L y *
          (u₂_4L y - u₂_4L (reflSign1 y) - u₂_4L (reflSign2 y) + u₂_4L (reflSign12 y)) =
      (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L y) -
      (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign1 y)) -
      (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign2 y)) +
      (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign12 y)) := by
    rw [← integral_sub hi_0 hi_1, ← integral_sub hi_01 hi_2, ← integral_add hi_012 hi_12]
    exact setIntegral_congr_fun (measurableSet_boxSetND e3 (2 * L)) fun _ _ => by ring
  rw [hfold, hfold_split]
  set A0 := (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L y) -
    (∫ y in boxSetND e3 (2 * L), F y * (((a - y 0)⁻¹ : ℝ) : ℂ) *
      ksuZ hm hma c s y ^ n * Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ)))
  set A1 := (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign1 y)) -
    (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
      ksuLead2 hm hma c s τ (reflSign1 y))
  set A2 := (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign2 y)) -
    (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
      ksuLead2 hm hma c s τ (reflSign2 y))
  set A12 := (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign12 y)) -
    (∫ y in boxSetND e3 (2 * L), F y * ksuLead1 hm hma c s ξ n τ y *
      ksuLead2 hm hma c s τ (reflSign12 y))
  have hcomb_eq :
      ((∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L y) -
        (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign1 y)) -
        (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign2 y)) +
        (∫ y in boxSetND e3 (2 * L), F y * u₁_4L y * u₂_4L (reflSign12 y))) -
      ((∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) * (((a - y 0)⁻¹ : ℝ) : ℂ) *
          ksuZ hm hma c s y ^ n *
          Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ))) -
       (∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
          ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign1 y)) -
       (∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
          ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign2 y)) +
       (∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
          ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign12 y))) =
      A0 - A1 - A2 + A12 := by dsimp only [A0, A1, A2, A12, F]; ring
  rw [hcomb_eq]
  have ht1 := norm_add_le (A0 - A1 - A2) A12
  have ht2 := norm_sub_le (A0 - A1) A2
  have ht3 := norm_sub_le A0 A1
  have hsum4 : C_rem / 4 / τ + C_rem / 4 / τ + C_rem / 4 / τ + C_rem / 4 / τ = C_rem / τ := by ring
  linarith only [ht1, ht2, ht3, h0, h1, h2, h12, hsum4]

/-- Shifted even reflection of `γ` across `{x 1 = -L/2}` and `{x 2 = -L/2}` centered at the origin:
`wedgeShiftedRefl L γ y = wedgeReflect L γ (y - wedgeShift L)`. -/
def wedgeShiftedRefl (L : ℝ) (γ : R3 → ℝ) (y : R3) : ℝ :=
  wedgeReflect L γ (y - wedgeShift L)

lemma contDiff_wedgeShiftedRefl {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd1 : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd2 : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0) :
    ContDiff ℝ 2 (wedgeShiftedRefl L γ) :=
  (contDiff_wedgeReflect hγ hnd1 hnd2).comp (contDiff_id.sub contDiff_const)

lemma wedgeShiftedRefl_bounds {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x : R3, c_min ≤ γ x ∧ γ x ≤ C_max) (y : R3) :
    c_min ≤ wedgeShiftedRefl L γ y ∧ wedgeShiftedRefl L γ y ≤ C_max :=
  wedgeReflect_bounds hbnd (y - wedgeShift L)

lemma wedgeShiftedRefl_add_shift {L : ℝ} {γ : R3 → ℝ} {x : R3}
    (h1 : -L / 2 ≤ x 1) (h2 : -L / 2 ≤ x 2) :
    wedgeShiftedRefl L γ (x + wedgeShift L) = γ x := by
  unfold wedgeShiftedRefl; rw [add_sub_cancel_right]; exact wedgeReflect_of_mem h1 h2

lemma wedgeShiftedRefl_reflSign1 (L : ℝ) (γ : R3 → ℝ) (y : R3) :
    wedgeShiftedRefl L γ (reflSign1 y) = wedgeShiftedRefl L γ y := by
  unfold wedgeShiftedRefl
  have h : reflSign1 y - wedgeShift L = reflNeg 1 L (y - wedgeShift L) := by
    ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [reflSign1, reflNeg, wedgeShift]; ring
  rw [h]; exact wedgeReflect_reflNeg (by decide : (1 : Fin 3) ≠ 0) L γ _

lemma wedgeShiftedRefl_reflSign2 (L : ℝ) (γ : R3 → ℝ) (y : R3) :
    wedgeShiftedRefl L γ (reflSign2 y) = wedgeShiftedRefl L γ y := by
  unfold wedgeShiftedRefl
  have h : reflSign2 y - wedgeShift L = reflNeg 2 L (y - wedgeShift L) := by
    ext k; rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
      simp [reflSign2, reflNeg, wedgeShift]; ring
  rw [h]; exact wedgeReflect_reflNeg (by decide : (2 : Fin 3) ≠ 0) L γ _

lemma wedgeShiftedRefl_eq_one_of_collar {L δ : ℝ} {γ : R3 → ℝ}
    (hcol : HasWedgeCollar L δ γ) {y : R3}
    (hy : L / 2 - δ ≤ |y 0| ∨ L - δ ≤ |y 1| ∨ L - δ ≤ |y 2|) :
    wedgeShiftedRefl L γ y = 1 := by
  unfold wedgeShiftedRefl
  rw [wedgeReflect_eq_fold]
  set z := wedgeFold L (y - wedgeShift L)
  have hz0 : z 0 = y 0 := by
    dsimp only [z]; rw [wedgeFold_apply_zero, PiLp.sub_apply]; simp [wedgeShift]
  have hz1 : z 1 = |y 1| - L / 2 := by
    dsimp only [z]
    rw [wedgeFold_apply_ne (by decide : (1 : Fin 3) ≠ 0), negFold_eq_abs, PiLp.sub_apply]
    simp [wedgeShift]
  have hz2 : z 2 = |y 2| - L / 2 := by
    dsimp only [z]
    rw [wedgeFold_apply_ne (by decide : (2 : Fin 3) ≠ 0), negFold_eq_abs, PiLp.sub_apply]
    simp [wedgeShift]
  refine hcol z (by rw [hz1]; linarith [abs_nonneg (y 1)])
    (by rw [hz2]; linarith [abs_nonneg (y 2)]) ?_
  rw [hz0, hz1, hz2]
  rcases hy with h0 | h1 | h2
  · left; exact h0
  · right; left; linarith
  · right; right; linarith

private lemma liouvillePotentialReal_wedgeShiftedRefl_add_shift {L : ℝ} {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hnd1 : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd2 : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0)
    {x : R3} (hx : x ∈ boxSetND e3 L) :
    liouvillePotentialReal (wedgeShiftedRefl L γ) (x + wedgeShift L) =
      liouvillePotentialReal γ x := by
  have hγt_cd := contDiff_wedgeShiftedRefl hγ hnd1 hnd2
  have hγt_pos : ∀ y, 0 < wedgeShiftedRefl L γ y := fun y => by
    unfold wedgeShiftedRefl; rw [wedgeReflect_eq_fold]; exact hγpos _
  have hsc := contDiff_realCondSqrt hγ hγpos
  have hsct := contDiff_realCondSqrt hγt_cd hγt_pos
  have hx1 : -L / 2 < x 1 := (mem_boxSetND_e3_iff.mp hx 1).1
  have hx2 : -L / 2 < x 2 := (mem_boxSetND_e3_iff.mp hx 2).1
  have hopen : IsOpen {z : R3 | -L / 2 < z 1 ∧ -L / 2 < z 2} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hev : (fun z => realCondSqrt (wedgeShiftedRefl L γ) (z + wedgeShift L)) =ᶠ[𝓝 x]
      realCondSqrt γ := by
    filter_upwards [hopen.mem_nhds ⟨hx1, hx2⟩] with z hz
    unfold realCondSqrt; rw [wedgeShiftedRefl_add_shift hz.1.le hz.2.le]
  have hlap : laplacian (realCondSqrt (wedgeShiftedRefl L γ)) (x + wedgeShift L) =
      laplacian (realCondSqrt γ) x := by
    rw [← laplacian_comp_add_const_C (wedgeShift L) hsct x]
    rw [laplacian_eq_sum_dirDeriv2 e3, laplacian_eq_sum_dirDeriv2 e3]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsh_cd : ContDiff ℝ 2
        (fun z : R3 => realCondSqrt (wedgeShiftedRefl L γ) (z + wedgeShift L)) :=
      hsct.comp (contDiff_id.add contDiff_const)
    rw [← dirDeriv_dirDeriv e3 j hsh_cd, ← dirDeriv_dirDeriv e3 j hsc]
    have hd_ev :
        dirDeriv e3 j (fun z => realCondSqrt (wedgeShiftedRefl L γ) (z + wedgeShift L)) =ᶠ[𝓝 x]
        dirDeriv e3 j (realCondSqrt γ) := by
      filter_upwards [hev.eventuallyEq_nhds] with z hz
      unfold dirDeriv; rw [hz.fderiv_eq]
    change fderiv ℝ (dirDeriv e3 j
        (fun z => realCondSqrt (wedgeShiftedRefl L γ) (z + wedgeShift L))) x (e3 j) =
      fderiv ℝ (dirDeriv e3 j (realCondSqrt γ)) x (e3 j)
    rw [hd_ev.fderiv_eq]
  unfold liouvillePotentialReal liouvillePotential
  rw [hlap]
  have hval : realCondSqrt (wedgeShiftedRefl L γ) (x + wedgeShift L) = realCondSqrt γ x := by
    unfold realCondSqrt; rw [wedgeShiftedRefl_add_shift hx1.le hx2.le]
  rw [hval]

private lemma liouvillePotentialReal_wedgeShiftedRefl_reflSign1 {L : ℝ} {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hnd1 : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd2 : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0) (y : R3) :
    liouvillePotentialReal (wedgeShiftedRefl L γ) (reflSign1 y) =
      liouvillePotentialReal (wedgeShiftedRefl L γ) y := by
  have hγt_cd := contDiff_wedgeShiftedRefl hγ hnd1 hnd2
  have hγt_pos : ∀ z, 0 < wedgeShiftedRefl L γ z := fun z => by
    unfold wedgeShiftedRefl; rw [wedgeReflect_eq_fold]; exact hγpos _
  have hsct := contDiff_realCondSqrt hγt_cd hγt_pos
  have hcomp : realCondSqrt (wedgeShiftedRefl L γ) ∘ reflSign1 =
      realCondSqrt (wedgeShiftedRefl L γ) := funext fun z => by
    unfold realCondSqrt; simp [wedgeShiftedRefl_reflSign1]
  have hlap : laplacian (realCondSqrt (wedgeShiftedRefl L γ)) (reflSign1 y) =
      laplacian (realCondSqrt (wedgeShiftedRefl L γ)) y := by
    have h := laplacian_comp_sign_CLM reflSign1CLM (fun j => if j = 1 then -1 else 1)
      (fun j => by split_ifs <;> simp)
      (fun j => by ext k; fin_cases j <;> fin_cases k <;> simp [reflSign1CLM, reflSign1]) hsct y
    change laplacian (realCondSqrt (wedgeShiftedRefl L γ) ∘ reflSign1) y = _ at h
    rw [hcomp] at h; exact h.symm
  unfold liouvillePotentialReal liouvillePotential
  rw [hlap]; congr 1; unfold realCondSqrt; rw [wedgeShiftedRefl_reflSign1]

private lemma liouvillePotentialReal_wedgeShiftedRefl_reflSign2 {L : ℝ} {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hnd1 : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd2 : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0) (y : R3) :
    liouvillePotentialReal (wedgeShiftedRefl L γ) (reflSign2 y) =
      liouvillePotentialReal (wedgeShiftedRefl L γ) y := by
  have hγt_cd := contDiff_wedgeShiftedRefl hγ hnd1 hnd2
  have hγt_pos : ∀ z, 0 < wedgeShiftedRefl L γ z := fun z => by
    unfold wedgeShiftedRefl; rw [wedgeReflect_eq_fold]; exact hγpos _
  have hsct := contDiff_realCondSqrt hγt_cd hγt_pos
  have hcomp : realCondSqrt (wedgeShiftedRefl L γ) ∘ reflSign2 =
      realCondSqrt (wedgeShiftedRefl L γ) := funext fun z => by
    unfold realCondSqrt; simp [wedgeShiftedRefl_reflSign2]
  have hlap : laplacian (realCondSqrt (wedgeShiftedRefl L γ)) (reflSign2 y) =
      laplacian (realCondSqrt (wedgeShiftedRefl L γ)) y := by
    have h := laplacian_comp_sign_CLM reflSign2CLM (fun j => if j = 2 then -1 else 1)
      (fun j => by split_ifs <;> simp)
      (fun j => by ext k; fin_cases j <;> fin_cases k <;> simp [reflSign2CLM, reflSign2]) hsct y
    change laplacian (realCondSqrt (wedgeShiftedRefl L γ) ∘ reflSign2) y = _ at h
    rw [hcomp] at h; exact h.symm
  unfold liouvillePotentialReal liouvillePotential
  rw [hlap]; congr 1; unfold realCondSqrt; rw [wedgeShiftedRefl_reflSign2]

private lemma liouvillePotentialReal_wedgeShiftedRefl_zero_of_collar {L δ : ℝ} {γ : R3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) (hγpos : ∀ x, 0 < γ x)
    (hnd1 : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd2 : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0)
    (hcol : HasWedgeCollar L δ γ) {y : R3}
    (hy : L / 2 - δ < |y 0| ∨ L - δ < |y 1| ∨ L - δ < |y 2|) :
    liouvillePotentialReal (wedgeShiftedRefl L γ) y = 0 := by
  have hγt_cd := contDiff_wedgeShiftedRefl hγ hnd1 hnd2
  have hγt_pos : ∀ z, 0 < wedgeShiftedRefl L γ z := fun z => by
    unfold wedgeShiftedRefl; rw [wedgeReflect_eq_fold]; exact hγpos _
  have hsct := contDiff_realCondSqrt hγt_cd hγt_pos
  have hopen : IsOpen {z : R3 | L / 2 - δ < |z 0| ∨ L - δ < |z 1| ∨ L - δ < |z 2|} :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs).union
      ((isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.abs).union
        (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.abs))
  have hev : realCondSqrt (wedgeShiftedRefl L γ) =ᶠ[𝓝 y] fun _ => (1 : ℂ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    have h1 : wedgeShiftedRefl L γ z = 1 := wedgeShiftedRefl_eq_one_of_collar hcol
      (by rcases hz with h | h | h
          · exact Or.inl h.le
          · exact Or.inr (Or.inl h.le)
          · exact Or.inr (Or.inr h.le))
    unfold realCondSqrt; rw [h1, Real.sqrt_one, Complex.ofReal_one]
  have hlap0 : laplacian (realCondSqrt (wedgeShiftedRefl L γ)) y = 0 := by
    rw [laplacian_eq_sum_dirDeriv2 e3]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← dirDeriv_dirDeriv e3 j hsct]
    have hd_ev :
        dirDeriv e3 j (realCondSqrt (wedgeShiftedRefl L γ)) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
      filter_upwards [hev.eventuallyEq_nhds] with z hz
      unfold dirDeriv; rw [hz.fderiv_eq]; simp
    change fderiv ℝ (dirDeriv e3 j (realCondSqrt (wedgeShiftedRefl L γ))) y (e3 j) = 0
    rw [hd_ev.fderiv_eq]; simp
  unfold liouvillePotentialReal liouvillePotential; rw [hlap0, zero_div]

/-- Helper: non-stationary-phase vanishing of a reflected leading cross integral on `Q_{2L}`. -/
private lemma wedge_nonstat_reflected_tendsto_zero
    {L δ a m c s ξ : ℝ} (n : ℕ) (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2)
    (hm : 0 < m) (hma : m < a) {qt₁ qt₂ : R3 → ℂ} {f_diff : R3 → ℝ}
    (hf_diff_c : Continuous f_diff)
    (hf_diff_eq : ∀ y : R3, (f_diff y : ℂ) = qt₁ y - qt₂ y)
    (hf_diff_supp : ∀ y : R3, (∃ j : Fin 3, (2 * L) / 2 - δ / 2 ≤ |y j|) → f_diff y = 0)
    (S : R3 → R3) (hS_cd : ContDiff ℝ 2 S)
    (hSlog : ∀ y : R3, ksuLogR hm hma (S y) = ksuLogR hm hma y)
    (hgrad : ∀ y ∈ closedBox3 (2 * L),
      0 < ∑ j : Fin 3, dR3 j (fun z => ksuPsi hm hma c s z - ksuPsi hm hma c s (S z)) y ^ 2) :
    Tendsto (fun τ : ℝ => ∫ y in boxSetND e3 (2 * L),
      (qt₁ y - qt₂ y) * ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (S y))
      atTop (𝓝 0) := by
  have h2L : 0 < 2 * L := by positivity
  let A_S : R3 → ℂ := fun y =>
    ((ksuW0 hm hma c s y : ℝ) : ℂ) * ((ksuW0 hm hma c s (S y) : ℝ) : ℂ) *
      ((Real.sqrt (1 + ksuP hm hma c s y ^ 2) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ)) *
      ksuZ hm hma c s y ^ n
  let Φ_S : R3 → ℝ := fun y => ksuPsi hm hma c s y - ksuPsi hm hma c s (S y)
  have hA_cd : ContDiff ℝ 1 A_S := by
    have hw1 : ContDiff ℝ 1 (fun y => ((ksuW0 hm hma c s y : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_ksuW0 hm hma c s)
    have hw2 : ContDiff ℝ 1 (fun y => ((ksuW0 hm hma c s (S y) : ℝ) : ℂ)) :=
      hw1.comp (hS_cd.of_le (by norm_num))
    have hsq : ContDiff ℝ 1 (fun y => ((Real.sqrt (1 + ksuP hm hma c s y ^ 2) : ℝ) : ℂ)) := by
      refine Complex.ofRealCLM.contDiff.comp ?_
      rw [contDiff_iff_contDiffAt]; intro y
      exact ContDiffAt.sqrt (contDiff_const.add ((contDiff_ksuP hm hma c s).pow 2)).contDiffAt
        (by positivity)
    have hexp : ContDiff ℝ 1 (fun y =>
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ))) :=
      Complex.contDiff_exp.comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_ksuP hm hma c s)))
    exact (((hw1.mul hw2).mul hsq).mul hexp).mul ((contDiff_ksuZ hm hma c s).pow n)
  have hΦ_cd : ContDiff ℝ 2 Φ_S :=
    (contDiff_ksuPsi hm hma c s).sub ((contDiff_ksuPsi hm hma c s).comp hS_cd)
  have htend := oscillatory_integral_tendsto_zero_of_nonstat_phase h2L (half_pos hδ)
    (by linarith : δ / 2 < (2 * L) / 2) hΦ_cd hgrad hA_cd hf_diff_c hf_diff_supp
  have hfun_eq : (fun τ : ℝ => ∫ y in boxSetND e3 (2 * L),
        (qt₁ y - qt₂ y) * ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (S y)) =
      fun τ : ℝ => ∫ y in boxSetND e3 (2 * L),
        (f_diff y : ℂ) * A_S y * Complex.exp (-Complex.I * (τ : ℂ) * (Φ_S y : ℂ)) :=
    funext fun τ => setIntegral_congr_fun (measurableSet_boxSetND e3 (2 * L)) fun y _ => by
      rw [← hf_diff_eq y]
      dsimp only [A_S, Φ_S]; unfold ksuLead1 ksuLead2 ksuH ksuH1D ksuZ
      have hex : Complex.exp ((τ : ℂ) * ((ksuLogR hm hma y : ℂ) -
            Complex.I * (ksuPsi hm hma c s y : ℂ))) *
          Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma (S y) : ℂ) -
            Complex.I * (ksuPsi hm hma c s (S y) : ℂ))) =
          Complex.exp (-Complex.I * (τ : ℂ) *
            ((ksuPsi hm hma c s y - ksuPsi hm hma c s (S y) : ℝ) : ℂ)) := by
        rw [hSlog y, ← Complex.exp_add]; congr 1; push_cast; ring
      calc (f_diff y : ℂ) * (((ksuW0 hm hma c s y : ℝ) : ℂ) *
              (((Real.sqrt (1 + ksuP hm hma c s y ^ 2) : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ))) *
              (Complex.exp ((τ : ℂ) * ((ksuLogR hm hma y : ℂ) -
                Complex.I * (ksuPsi hm hma c s y : ℂ))) *
                ((ksuLogR hm hma y : ℂ) - Complex.I * (ksuPsi hm hma c s y : ℂ)) ^ n)) *
            (((ksuW0 hm hma c s (S y) : ℝ) : ℂ) *
              Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma (S y) : ℂ) -
                Complex.I * (ksuPsi hm hma c s (S y) : ℂ))))
          = (f_diff y : ℂ) * (((ksuW0 hm hma c s y : ℝ) : ℂ) *
              ((ksuW0 hm hma c s (S y) : ℝ) : ℂ) *
              ((Real.sqrt (1 + ksuP hm hma c s y ^ 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ)) *
              ((ksuLogR hm hma y : ℂ) - Complex.I * (ksuPsi hm hma c s y : ℂ)) ^ n) *
            (Complex.exp ((τ : ℂ) * ((ksuLogR hm hma y : ℂ) -
                Complex.I * (ksuPsi hm hma c s y : ℂ))) *
              Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma (S y) : ℂ) -
                Complex.I * (ksuPsi hm hma c s (S y) : ℂ)))) := by ring
        _ = _ := by rw [hex]
  rwa [hfun_eq]

/-- Helper: fixed-`τ` `L²(Q_L)` bound on the antisymmetrized dual quasimode `v₂`. -/
private lemma wedge_dual_antisym_L2_bound
    {L a m T_max M_L2 C₂ c s τ : ℝ} (hL : 0 < L) (hm : 0 < m) (hma : m < a)
    (hC2_pos : 0 < C₂) (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ)
    (hT_le : ∀ z ∈ closedBox3 (4 * L), |ksuLogR hm hma z| ≤ T_max)
    (hLead2_bd : ∀ z ∈ closedBox3 (4 * L),
      ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead2 hm hma c s τ z‖ ≤ M_L2)
    {U₂ : R3 → ℂ} (hU₂_cd : ContDiff ℝ 2 U₂)
    (hU₂_L2 : ∫ z in boxSetND e3 (4 * L),
      ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2 ≤ C₂ / τ ^ 2) :
    let u₂_4L : R3 → ℂ := fun y => ksuLead2 hm hma c s τ y + U₂ y
    ∫ x in boxSetND e3 L, ‖wedgeAntisym L u₂_4L x‖ ^ 2 ≤
      32 * Real.exp (2 * τ * T_max) *
        (M_L2 ^ 2 * (volume (boxSetND e3 (4 * L))).toReal + C₂) + 1 := by
  intro u₂_4L
  set v₂ : R3 → ℂ := wedgeAntisym L u₂_4L
  set V_4L : ℝ := (volume (boxSetND e3 (4 * L))).toReal
  have hu₂_4L_cd : ContDiff ℝ 2 u₂_4L := (contDiff_ksuLead2 hm hma c s τ).add hU₂_cd
  have hv₂_cd : ContDiff ℝ 2 v₂ := contDiff_wedgeAntisym hu₂_4L_cd
  have hu₂_4L_L2 : ∫ z in boxSetND e3 (4 * L), ‖u₂_4L z‖ ^ 2 ≤
      2 * Real.exp (2 * τ * T_max) * (M_L2 ^ 2 * V_4L + C₂) := by
    have hpt : ∀ z ∈ boxSetND e3 (4 * L),
        ‖u₂_4L z‖ ^ 2 ≤ 2 * Real.exp (2 * τ * T_max) *
          (M_L2 ^ 2 + ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2) := fun z hz => by
      have hzC := boxSetND_subset_closedBox3 (4 * L) hz
      have he_inv : ∀ w : ℂ, ‖w‖ =
          Real.exp (-τ * ksuLogR hm hma z) *
            ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * w‖ := fun w => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc,
          ← Real.exp_add]
        have h0 : -τ * ksuLogR hm hma z + τ * ksuLogR hm hma z = 0 := by ring
        rw [h0, Real.exp_zero, one_mul]
      have hsq := sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _)
        (norm_add_le (ksuLead2 hm hma c s τ z) (U₂ z))
      rw [he_inv (ksuLead2 hm hma c s τ z), he_inv (U₂ z), mul_pow, mul_pow] at hsq
      have hexp_le : Real.exp (-τ * ksuLogR hm hma z) ^ 2 ≤ Real.exp (2 * τ * T_max) := by
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have h1 : -ksuLogR hm hma z ≤ T_max := (neg_le_abs _).trans (hT_le z hzC)
        push_cast; nlinarith only [h1, hτ_pos]
      have hL2 := pow_le_pow_left₀ (norm_nonneg _) (hLead2_bd z hzC) 2
      calc ‖u₂_4L z‖ ^ 2
          ≤ 2 * (Real.exp (-τ * ksuLogR hm hma z) ^ 2 *
              ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead2 hm hma c s τ z‖ ^ 2) +
            2 * (Real.exp (-τ * ksuLogR hm hma z) ^ 2 *
              ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2) := hsq
        _ ≤ 2 * (Real.exp (2 * τ * T_max) * M_L2 ^ 2) +
            2 * (Real.exp (2 * τ * T_max) *
              ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2) := by gcongr
        _ = _ := by ring
    have hi_l : IntegrableOn (fun z => ‖u₂_4L z‖ ^ 2) (boxSetND e3 (4 * L)) volume :=
      integrableOn_box3_R_ksu (L := 4 * L) (hu₂_4L_cd.continuous.norm.pow 2)
    have hi_c : IntegrableOn (fun _ : R3 => M_L2 ^ 2) (boxSetND e3 (4 * L)) volume :=
      integrableOn_box3_R_ksu (L := 4 * L) (continuous_const (y := M_L2 ^ 2))
    have hi_U : IntegrableOn (fun z =>
        ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2) (boxSetND e3 (4 * L)) volume :=
      integrableOn_box3_R_ksu (L := 4 * L)
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          ((continuous_const (y := τ)).mul (contDiff_ksuLogR hm hma (n := 1)).continuous))).mul
          hU₂_cd.continuous).norm.pow 2)
    have hi_cU : IntegrableOn (fun z =>
        M_L2 ^ 2 + ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2)
        (boxSetND e3 (4 * L)) volume := hi_c.add hi_U
    have hi_r : IntegrableOn (fun z => 2 * Real.exp (2 * τ * T_max) *
        (M_L2 ^ 2 + ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2))
        (boxSetND e3 (4 * L)) volume := hi_cU.const_mul (2 * Real.exp (2 * τ * T_max))
    have hC2_le : C₂ / τ ^ 2 ≤ C₂ := div_le_self hC2_pos.le (by nlinarith only [hτ_ge1])
    calc ∫ z in boxSetND e3 (4 * L), ‖u₂_4L z‖ ^ 2
        ≤ ∫ z in boxSetND e3 (4 * L), 2 * Real.exp (2 * τ * T_max) *
            (M_L2 ^ 2 + ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2) :=
          setIntegral_mono_on hi_l hi_r (measurableSet_boxSetND e3 (4 * L)) hpt
      _ = 2 * Real.exp (2 * τ * T_max) *
            (M_L2 ^ 2 * V_4L + ∫ z in boxSetND e3 (4 * L),
              ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * U₂ z‖ ^ 2) := by
          rw [integral_const_mul, integral_add hi_c hi_U, setIntegral_const, smul_eq_mul,
            Measure.real_def]; ring
      _ ≤ _ := by gcongr; exact hU₂_L2.trans hC2_le
  have hpt_v2 : ∀ x ∈ boxSetND e3 L, ‖v₂ x‖ ^ 2 ≤
      4 * ‖u₂_4L (x + wedgeShift L)‖ ^ 2 + 4 * ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2 +
      4 * ‖u₂_4L (reflSign2 (x + wedgeShift L))‖ ^ 2 +
      4 * ‖u₂_4L (reflSign12 (x + wedgeShift L))‖ ^ 2 := fun x _ => by
    set y := x + wedgeShift L
    have htri : ‖v₂ x‖ ≤ ‖u₂_4L y‖ + ‖u₂_4L (reflSign1 y)‖ +
        ‖u₂_4L (reflSign2 y)‖ + ‖u₂_4L (reflSign12 y)‖ := by
      dsimp only [v₂, wedgeAntisym]
      calc _ ≤ ‖u₂_4L y - u₂_4L (reflSign1 y) - u₂_4L (reflSign2 y)‖ +
            ‖u₂_4L (reflSign12 y)‖ := norm_add_le _ _
        _ ≤ ‖u₂_4L y - u₂_4L (reflSign1 y)‖ + ‖u₂_4L (reflSign2 y)‖ +
            ‖u₂_4L (reflSign12 y)‖ := by gcongr; exact norm_sub_le _ _
        _ ≤ _ := by gcongr; exact norm_sub_le _ _
    set a0 := ‖u₂_4L y‖; set a1 := ‖u₂_4L (reflSign1 y)‖
    set a2 := ‖u₂_4L (reflSign2 y)‖; set a3 := ‖u₂_4L (reflSign12 y)‖
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith only [hsq, sq_nonneg (a0 - a1), sq_nonneg (a0 - a2), sq_nonneg (a0 - a3),
      sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
  have hsh_c : Continuous (fun x : R3 => x + wedgeShift L) := continuous_id.add continuous_const
  have hR1c : Continuous reflSign1 := (contDiff_reflSign1 (n := 1)).continuous
  have hR2c : Continuous reflSign2 := (contDiff_reflSign2 (n := 1)).continuous
  have hR12c : Continuous reflSign12 := (contDiff_reflSign12 (n := 1)).continuous
  have hi0 : IntegrableOn (fun x => 4 * ‖u₂_4L (x + wedgeShift L)‖ ^ 2)
      (boxSetND e3 L) volume := (integrableOn_box3_R_ksu (L := L)
    ((hu₂_4L_cd.continuous.comp hsh_c).norm.pow 2)).const_mul 4
  have hi1 : IntegrableOn (fun x => 4 * ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2)
      (boxSetND e3 L) volume := (integrableOn_box3_R_ksu (L := L)
    ((hu₂_4L_cd.continuous.comp (hR1c.comp hsh_c)).norm.pow 2)).const_mul 4
  have hi2 : IntegrableOn (fun x => 4 * ‖u₂_4L (reflSign2 (x + wedgeShift L))‖ ^ 2)
      (boxSetND e3 L) volume := (integrableOn_box3_R_ksu (L := L)
    ((hu₂_4L_cd.continuous.comp (hR2c.comp hsh_c)).norm.pow 2)).const_mul 4
  have hi12 : IntegrableOn (fun x => 4 * ‖u₂_4L (reflSign12 (x + wedgeShift L))‖ ^ 2)
      (boxSetND e3 L) volume := (integrableOn_box3_R_ksu (L := L)
    ((hu₂_4L_cd.continuous.comp (hR12c.comp hsh_c)).norm.pow 2)).const_mul 4
  have hi01 : IntegrableOn (fun x => 4 * ‖u₂_4L (x + wedgeShift L)‖ ^ 2 +
      4 * ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2) (boxSetND e3 L) volume := hi0.add hi1
  have hi012 : IntegrableOn (fun x => 4 * ‖u₂_4L (x + wedgeShift L)‖ ^ 2 +
      4 * ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2 +
      4 * ‖u₂_4L (reflSign2 (x + wedgeShift L))‖ ^ 2) (boxSetND e3 L) volume := hi01.add hi2
  have hi0123 : IntegrableOn (fun x => 4 * ‖u₂_4L (x + wedgeShift L)‖ ^ 2 +
      4 * ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2 +
      4 * ‖u₂_4L (reflSign2 (x + wedgeShift L))‖ ^ 2 +
      4 * ‖u₂_4L (reflSign12 (x + wedgeShift L))‖ ^ 2) (boxSetND e3 L) volume := hi012.add hi12
  have hb0 := setIntegral_boxSetND_reflShift_le hL (LinearIsometryEquiv.refl ℝ R3)
    (fun _ => rfl) (fun _ _ => rfl) (hu₂_4L_cd.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  have hb1 := setIntegral_boxSetND_reflShift_le hL reflSign1LIE
    (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign1LIE, reflSign1])
    (hu₂_4L_cd.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  have hb2 := setIntegral_boxSetND_reflShift_le hL reflSign2LIE
    (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign2LIE, reflSign2])
    (hu₂_4L_cd.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  have hb12 := setIntegral_boxSetND_reflShift_le hL reflSign12LIE
    (fun _ => rfl) (fun z k => by fin_cases k <;> simp [reflSign12LIE, reflSign12])
    (hu₂_4L_cd.continuous.norm.pow 2) (fun _ => sq_nonneg _)
  change ∫ x in boxSetND e3 L, ‖u₂_4L (x + wedgeShift L)‖ ^ 2 ≤
    ∫ z in boxSetND e3 (4 * L), ‖u₂_4L z‖ ^ 2 at hb0
  change ∫ x in boxSetND e3 L, ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2 ≤
    ∫ z in boxSetND e3 (4 * L), ‖u₂_4L z‖ ^ 2 at hb1
  change ∫ x in boxSetND e3 L, ‖u₂_4L (reflSign2 (x + wedgeShift L))‖ ^ 2 ≤
    ∫ z in boxSetND e3 (4 * L), ‖u₂_4L z‖ ^ 2 at hb2
  change ∫ x in boxSetND e3 L, ‖u₂_4L (reflSign12 (x + wedgeShift L))‖ ^ 2 ≤
    ∫ z in boxSetND e3 (4 * L), ‖u₂_4L z‖ ^ 2 at hb12
  calc ∫ x in boxSetND e3 L, ‖v₂ x‖ ^ 2
      ≤ ∫ x in boxSetND e3 L, (4 * ‖u₂_4L (x + wedgeShift L)‖ ^ 2 +
          4 * ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2 +
          4 * ‖u₂_4L (reflSign2 (x + wedgeShift L))‖ ^ 2 +
          4 * ‖u₂_4L (reflSign12 (x + wedgeShift L))‖ ^ 2) :=
        setIntegral_mono_on (integrableOn_box3_R_ksu (L := L) (hv₂_cd.continuous.norm.pow 2))
          hi0123 (measurableSet_boxSetND e3 L) hpt_v2
    _ = 4 * (∫ x in boxSetND e3 L, ‖u₂_4L (x + wedgeShift L)‖ ^ 2) +
        4 * (∫ x in boxSetND e3 L, ‖u₂_4L (reflSign1 (x + wedgeShift L))‖ ^ 2) +
        4 * (∫ x in boxSetND e3 L, ‖u₂_4L (reflSign2 (x + wedgeShift L))‖ ^ 2) +
        4 * (∫ x in boxSetND e3 L, ‖u₂_4L (reflSign12 (x + wedgeShift L))‖ ^ 2) := by
        rw [integral_add hi012 hi12, integral_add hi01 hi2, integral_add hi0 hi1,
          integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 16 * ∫ z in boxSetND e3 (4 * L), ‖u₂_4L z‖ ^ 2 := by linarith only [hb0, hb1, hb2, hb12]
    _ ≤ 32 * Real.exp (2 * τ * T_max) * (M_L2 ^ 2 * V_4L + C₂) + 1 := by linarith only [hu₂_4L_L2]

/-- Helper: `L²(Q_L)` residual difference bound for the spectral approximant `wN_val`. -/
private lemma wedge_spectral_residual_diff_le
    {L M_q δ_lap δ_val : ℝ} {q₁ q₂ wN_val w_val F_val u₁_val : R3 → ℂ}
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x ∈ closedBox3 L, ‖q₁ x‖ ≤ M_q) (hq₂_le : ∀ x ∈ closedBox3 L, ‖q₂ x‖ ≤ M_q)
    (hwN_cd : ContDiff ℝ 2 wN_val) (hw_mem : MemLp w_val 2 (μBox3 L))
    (hF_mem : MemLp F_val 2 (μBox3 L)) (hu1w_mem : MemLp u₁_val 2 (μBox3 L))
    (hae_F : ∀ᵐ x ∂(μBox3 L), F_val x + q₂ x * w_val x = (q₁ x - q₂ x) * u₁_val x)
    (hwN_val_le : ∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2 ≤ δ_val)
    (hwN_lap_le : ∫ x in boxSetND e3 L, ‖-laplacian wN_val x - F_val x‖ ^ 2 ≤ δ_lap) :
    ∫ x in boxSetND e3 L,
      ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
      2 * δ_lap + 2 * M_q ^ 2 * δ_val := by
  have hlap_c : Continuous (laplacian wN_val) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 wN_val)]
    exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hwN_cd
  have h_m1 : MemLp (fun x => -laplacian wN_val x - F_val x) 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L hlap_c.neg).sub hF_mem
  have h_m2 : MemLp (fun x => wN_val x - w_val x) 2 (μBox3 L) :=
    (memLp_two_μBox3_of_continuous L hwN_cd.continuous).sub hw_mem
  have h_m_lhs : MemLp (fun x => (-laplacian wN_val x + q₂ x * wN_val x) -
      (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) := by
    have h1 := memLp_two_μBox3_of_continuous L (hlap_c.neg.add (hq₂_c.mul hwN_cd.continuous))
    have h2 : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) :=
      (hu1w_mem.norm.const_mul (2 * M_q)).mono'
        (((hq₁_c.sub hq₂_c).aestronglyMeasurable).mul hu1w_mem.aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_boxSetND e3 L)).mono fun x hx => by
          have hxC := boxSetND_subset_closedBox3 L hx
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (by linarith [hq₁_le x hxC, hq₂_le x hxC])) (norm_nonneg _))
    exact h1.sub h2
  have hi_lhs : Integrable (fun x =>
      ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2) (μBox3 L) :=
    (memLp_two_iff_integrable_sq_norm h_m_lhs.aestronglyMeasurable).mp h_m_lhs
  have hi_1 : Integrable (fun x => 2 * ‖-laplacian wN_val x - F_val x‖ ^ 2) (μBox3 L) :=
    ((memLp_two_iff_integrable_sq_norm h_m1.aestronglyMeasurable).mp h_m1).const_mul 2
  have hi_2 : Integrable (fun x => 2 * M_q ^ 2 * ‖wN_val x - w_val x‖ ^ 2) (μBox3 L) :=
    ((memLp_two_iff_integrable_sq_norm h_m2.aestronglyMeasurable).mp h_m2).const_mul (2 * M_q ^ 2)
  have hi_12 : Integrable (fun x =>
      2 * ‖-laplacian wN_val x - F_val x‖ ^ 2 +
      2 * M_q ^ 2 * ‖wN_val x - w_val x‖ ^ 2) (μBox3 L) := hi_1.add hi_2
  have hae_le : ∀ᵐ x ∂(μBox3 L),
      ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
        2 * ‖-laplacian wN_val x - F_val x‖ ^ 2 + 2 * M_q ^ 2 * ‖wN_val x - w_val x‖ ^ 2 := by
    filter_upwards [ae_restrict_mem (measurableSet_boxSetND e3 L), hae_F] with x hxC0 hx
    have hxC := boxSetND_subset_closedBox3 L hxC0
    have hsplit : (-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x =
        (-laplacian wN_val x - F_val x) + q₂ x * (wN_val x - w_val x) := by linear_combination hx
    rw [hsplit]
    have htri : ‖(-laplacian wN_val x - F_val x) + q₂ x * (wN_val x - w_val x)‖ ≤
        ‖-laplacian wN_val x - F_val x‖ + M_q * ‖wN_val x - w_val x‖ := by
      calc _ ≤ ‖-laplacian wN_val x - F_val x‖ + ‖q₂ x * (wN_val x - w_val x)‖ := norm_add_le _ _
        _ ≤ _ := by
          gcongr; rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hq₂_le x hxC) (norm_nonneg _)
    calc _ ≤ 2 * ‖-laplacian wN_val x - F_val x‖ ^ 2 + 2 * (M_q * ‖wN_val x - w_val x‖) ^ 2 :=
          sq_le_two_mul_sq_add_two_mul_sq (norm_nonneg _) htri
      _ = _ := by ring
  calc ∫ x in boxSetND e3 L,
        ‖(-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2
      ≤ ∫ x in boxSetND e3 L, (2 * ‖-laplacian wN_val x - F_val x‖ ^ 2 +
          2 * M_q ^ 2 * ‖wN_val x - w_val x‖ ^ 2) := integral_mono_ae hi_lhs hi_12 hae_le
    _ = 2 * (∫ x in boxSetND e3 L, ‖-laplacian wN_val x - F_val x‖ ^ 2) +
        2 * M_q ^ 2 * (∫ x in boxSetND e3 L, ‖wN_val x - w_val x‖ ^ 2) := by
        rw [integral_add hi_1 hi_2, integral_const_mul, integral_const_mul]
    _ ≤ 2 * δ_lap + 2 * M_q ^ 2 * δ_val := by gcongr

/-- Helper: algebraic Green-splitting identity for the target moment-Fourier integral `I_tgt`. -/
private lemma wedge_green_split_identity
    {L M_q : ℝ} (hL : 0 < L) {q₁ q₂ v₁ v₂ wN_val u₁_val : R3 → ℂ} (I_tgt : ℂ)
    (hq₁_c : Continuous q₁) (hq₂_c : Continuous q₂)
    (hq₁_le : ∀ x ∈ closedBox3 L, ‖q₁ x‖ ≤ M_q) (hq₂_le : ∀ x ∈ closedBox3 L, ‖q₂ x‖ ≤ M_q)
    (hv₁_c : Continuous v₁) (hv₂_cd : ContDiff ℝ 2 v₂) (hwN_cd : ContDiff ℝ 2 wN_val)
    (hu1w_mem : MemLp u₁_val 2 (μBox3 L)) :
    I_tgt =
      (I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - v₁ x) * v₂ x) -
      (∫ x in boxSetND e3 L,
        ((-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x) * v₂ x) +
      (∫ x in boxSetND e3 L, wN_val x * (-laplacian v₂ x + q₂ x * v₂ x)) -
      (-boxBoundaryFluxND e3 L wN_val v₂) := by
  have hgreen : ∫ x in boxSetND e3 L,
      (wN_val x * (-laplacian v₂ x + q₂ x * v₂ x) -
        (-laplacian wN_val x + q₂ x * wN_val x) * v₂ x) =
      -boxBoundaryFluxND e3 L wN_val v₂ := by
    have hg := box_greens_second_identity_ND e3 hL hwN_cd hv₂_cd
    rw [← hg, ← integral_neg]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by ring
  have hlap_w_c : Continuous (laplacian wN_val) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 wN_val)]
    exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hwN_cd
  have hlap_v2_c : Continuous (laplacian v₂) := by
    rw [funext (laplacian_eq_sum_dirDeriv2 e3 v₂)]
    exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hv₂_cd
  have hi_g1 : Integrable (fun x => wN_val x * (-laplacian v₂ x + q₂ x * v₂ x)) (μBox3 L) :=
    integrableOn_box3_C_ksu
      (hwN_cd.continuous.mul (hlap_v2_c.neg.add (hq₂_c.mul hv₂_cd.continuous)))
  have hi_g2 : Integrable (fun x => (-laplacian wN_val x + q₂ x * wN_val x) * v₂ x) (μBox3 L) :=
    integrableOn_box3_C_ksu
      ((hlap_w_c.neg.add (hq₂_c.mul hwN_cd.continuous)).mul hv₂_cd.continuous)
  have hi_q12_v1 : Integrable (fun x => (q₁ x - q₂ x) * v₁ x * v₂ x) (μBox3 L) :=
    integrableOn_box3_C_ksu (((hq₁_c.sub hq₂_c).mul hv₁_c).mul hv₂_cd.continuous)
  have hi_q12_w : Integrable (fun x => (q₁ x - q₂ x) * u₁_val x * v₂ x) (μBox3 L) := by
    have h_m : MemLp (fun x => (q₁ x - q₂ x) * u₁_val x) 2 (μBox3 L) :=
      (hu1w_mem.norm.const_mul (2 * M_q)).mono'
        ((hq₁_c.sub hq₂_c).aestronglyMeasurable.mul hu1w_mem.aestronglyMeasurable)
        ((ae_restrict_mem (measurableSet_boxSetND e3 L)).mono fun x hx => by
          have hxC := boxSetND_subset_closedBox3 L hx
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right
            ((norm_sub_le _ _).trans (by linarith [hq₁_le x hxC, hq₂_le x hxC])) (norm_nonneg _))
    exact h_m.integrable_mul (memLp_two_μBox3_of_continuous L hv₂_cd.continuous)
  have hgr_sub : (∫ x in boxSetND e3 L, wN_val x * (-laplacian v₂ x + q₂ x * v₂ x)) -
      (∫ x in boxSetND e3 L, (-laplacian wN_val x + q₂ x * wN_val x) * v₂ x) =
      -boxBoundaryFluxND e3 L wN_val v₂ := by
    rw [← integral_sub hi_g1 hi_g2]; exact hgreen
  have hd1 : (∫ x in boxSetND e3 L,
        ((-laplacian wN_val x + q₂ x * wN_val x) - (q₁ x - q₂ x) * u₁_val x) * v₂ x) =
      (∫ x in boxSetND e3 L, (-laplacian wN_val x + q₂ x * wN_val x) * v₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁_val x * v₂ x) := by
    rw [← integral_sub hi_g2 hi_q12_w]
    exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun _ _ => by ring
  have hd2 : (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - v₁ x) * v₂ x) =
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * u₁_val x * v₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) := by
    rw [← integral_sub hi_q12_w hi_q12_v1]
    exact setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun _ _ => by ring
  rw [hd1, hd2, ← hgr_sub]; ring

/-- Helper (Fixed-`τ` `ε`-assembly): with all scalar constants passed as opaque `ℝ` parameters
(avoiding nested `let` unfolding), builds the antisymmetrized forward/dual quasimodes, weak `H¹`
lift, spectral approximant `wN N`, and closes `‖I_tgt‖ ≤ ε`. -/
private lemma wedge_single_face_moment_eps_step
    {L δ a m c₀ c_min C_max c s ξ M_q R_max T_max M_L1 M_L2 C₁ C₂ C_three
      C_bulk C_unm C_flux C_rem τ E_max K_ap B_v2 ε : ℝ} {n : ℕ}
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2)
    (hm : 0 < m) (hmL : L / 2 < m) (hm2L : L < m) (hma : m < a)
    (hc₀ : 0 < c₀) (hc_min : 0 < c_min)
    (hMq_pos : 0 < M_q) (hRmax_pos : 0 < R_max) (hML1_pos : 0 < M_L1) (hML2_pos : 0 < M_L2)
    (hC1_pos : 0 < C₁) (hC2_pos : 0 < C₂) (hCunm_pos : 0 < C_unm)
    (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ) (hEmax_pos : 0 < E_max) (hKap_pos : 0 < K_ap)
    (hBv2_pos : 0 < B_v2) (hε : 0 < ε)
    (hCbulk_eq : C_bulk = 128 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
      (M_L1 ^ 2 * (volume (boxSetND e3 (4 * L))).toReal + C₁))
    (hCunm_eq : C_unm = (6 * C_bulk + 17) / L)
    (hCflux_eq : C_flux = 3 * Real.sqrt C_unm * Real.sqrt C_three)
    (hCrem_eq : C_rem = 8 * M_q *
      (M_L1 * Real.sqrt (volume (boxSetND e3 (2 * L))).toReal * Real.sqrt C₂ +
       M_L2 * Real.sqrt (volume (boxSetND e3 (2 * L))).toReal * Real.sqrt C₁ +
       Real.sqrt C₁ * Real.sqrt C₂))
    (hKap_eq : K_ap = C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2)))
    (hBv2_eq : B_v2 = 32 * Real.exp (2 * τ * T_max) *
      (M_L2 ^ 2 * (volume (boxSetND e3 (4 * L))).toReal + C₂) + 1)
    (hR_le : ∀ z ∈ closedBox3 (4 * L), ksuR hm hma z ≤ R_max)
    (hT_le : ∀ z ∈ closedBox3 (4 * L), |ksuLogR hm hma z| ≤ T_max)
    (hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ∧
      -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ≤ 3 / 2)
    (hφ_ub : ∀ x ∈ closedBox3 L,
      Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (x + wedgeShift L)) ≤ E_max)
    (hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2)
    (hflux_eps : C_flux / Real.sqrt τ ≤ ε / 8)
    (hrem_eps : C_rem / τ ≤ ε / 8)
    (hLead1_bd : ∀ z ∈ closedBox3 (4 * L),
      ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ z‖ ≤ M_L1)
    (hLead2_bd : ∀ z ∈ closedBox3 (4 * L),
      ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead2 hm hma c s τ z‖ ≤ M_L2)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hnd1₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₁ x (b3 1) = 0)
    (hnd2₁ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₁ x (b3 2) = 0)
    (hcol₁ : HasWedgeCollar L δ γ₁)
    (hnd1₂ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₂ x (b3 1) = 0)
    (hnd2₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₂ x (b3 2) = 0)
    (hcol₂ : HasWedgeCollar L δ γ₂)
    (hdtn : HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂)
    (hq₁_c : Continuous (liouvillePotentialReal γ₁))
    (hq₂_c : Continuous (liouvillePotentialReal γ₂))
    (hqt₁_c : Continuous (liouvillePotentialReal (wedgeShiftedRefl L γ₁)))
    (hqt₂_c : Continuous (liouvillePotentialReal (wedgeShiftedRefl L γ₂)))
    (hq₁_le : ∀ x ∈ closedBox3 L, ‖liouvillePotentialReal γ₁ x‖ ≤ M_q)
    (hq₂_le : ∀ x ∈ closedBox3 L, ‖liouvillePotentialReal γ₂ x‖ ≤ M_q)
    (hqt₁_le : ∀ y ∈ closedBox3 (2 * L), ‖liouvillePotentialReal (wedgeShiftedRefl L γ₁) y‖ ≤ M_q)
    (hqt₂_le : ∀ y ∈ closedBox3 (2 * L), ‖liouvillePotentialReal (wedgeShiftedRefl L γ₂) y‖ ≤ M_q)
    (hq₁_eq : ∀ x ∈ boxSetND e3 L,
      liouvillePotentialReal γ₁ x =
        liouvillePotentialReal (wedgeShiftedRefl L γ₁) (x + wedgeShift L))
    (hq₂_eq : ∀ x ∈ boxSetND e3 L,
      liouvillePotentialReal γ₂ x =
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) (x + wedgeShift L))
    (hqt₁_s1 : ∀ y : R3, liouvillePotentialReal (wedgeShiftedRefl L γ₁) (reflSign1 y) =
      liouvillePotentialReal (wedgeShiftedRefl L γ₁) y)
    (hqt₁_s2 : ∀ y : R3, liouvillePotentialReal (wedgeShiftedRefl L γ₁) (reflSign2 y) =
      liouvillePotentialReal (wedgeShiftedRefl L γ₁) y)
    (hqt₂_s1 : ∀ y : R3, liouvillePotentialReal (wedgeShiftedRefl L γ₂) (reflSign1 y) =
      liouvillePotentialReal (wedgeShiftedRefl L γ₂) y)
    (hqt₂_s2 : ∀ y : R3, liouvillePotentialReal (wedgeShiftedRefl L γ₂) (reflSign2 y) =
      liouvillePotentialReal (wedgeShiftedRefl L γ₂) y)
    (hdiff_x0 : ∀ y : R3, L / 2 ≤ |y 0| →
      liouvillePotentialReal (wedgeShiftedRefl L γ₁) y -
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) y = 0)
    (hfwd_τ : ∀ {η : ℝ}, 0 < η →
      ∃ U₁ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) U₁ ∧
        (∫ y in boxSetND e3 (4 * L),
          ‖-laplacian (fun z => ksuLead1 hm hma c s ξ n τ z + U₁ z) y +
            liouvillePotentialReal (wedgeShiftedRefl L γ₁) y *
              (ksuLead1 hm hma c s ξ n τ y + U₁ y)‖ ^ 2) ≤ η ∧
        (∫ y in boxSetND e3 (4 * L),
          ‖((Real.exp (-τ * ksuLogR hm hma y) : ℝ) : ℂ) * U₁ y‖ ^ 2) ≤ C₁ / τ ^ 2)
    (hdual_τ : ∀ {η : ℝ}, 0 < η →
      ∃ U₂ : R3 → ℂ, ContDiff ℝ (⊤ : ℕ∞) U₂ ∧
        (∫ y in boxSetND e3 (4 * L),
          ‖-laplacian (fun z => ksuLead2 hm hma c s τ z + U₂ z) y +
            liouvillePotentialReal (wedgeShiftedRefl L γ₂) y *
              (ksuLead2 hm hma c s τ y + U₂ y)‖ ^ 2) ≤ η ∧
        (∫ y in boxSetND e3 (4 * L),
          ‖((Real.exp (τ * ksuLogR hm hma y) : ℝ) : ℂ) * U₂ y‖ ^ 2) ≤ C₂ / τ ^ 2 ∧
        threeOppositeFacesDualSq hm hma L c₀ τ
          (wedgeAntisym L (fun z => ksuLead2 hm hma c s τ z + U₂ z)) ≤ C_three)
    (hI_S1_bd : ‖∫ y in boxSetND e3 (2 * L),
      (liouvillePotentialReal (wedgeShiftedRefl L γ₁) y -
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) y) *
      ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign1 y)‖ ≤ ε / 16)
    (hI_S2_bd : ‖∫ y in boxSetND e3 (2 * L),
      (liouvillePotentialReal (wedgeShiftedRefl L γ₁) y -
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) y) *
      ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign2 y)‖ ≤ ε / 16)
    (hI_S12_bd : ‖∫ y in boxSetND e3 (2 * L),
      (liouvillePotentialReal (wedgeShiftedRefl L γ₁) y -
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) y) *
      ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign12 y)‖ ≤ ε / 16) :
    ‖∫ y in boxSetND e3 (2 * L),
      (liouvillePotentialReal (wedgeShiftedRefl L γ₁) y -
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) y) *
      (((a - y 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s y ^ n *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ))‖ ≤ ε := by
  let q₁ : R3 → ℂ := liouvillePotentialReal γ₁
  let q₂ : R3 → ℂ := liouvillePotentialReal γ₂
  let qt₁ : R3 → ℂ := liouvillePotentialReal (wedgeShiftedRefl L γ₁)
  let qt₂ : R3 → ℂ := liouvillePotentialReal (wedgeShiftedRefl L γ₂)
  set I_tgt : ℂ := ∫ y in boxSetND e3 (2 * L),
    (qt₁ y - qt₂ y) * (((a - y 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s y ^ n *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ))
  -- Step 2: Forward quasimode u₁_4L on Q_{4L} → antisymmetrized v₁ on Q_L → weak lift
  obtain ⟨η₁, hη1_eq⟩ : ∃ x : ℝ, x = min (1 / (4 * M_q ^ 2 * R_max ^ 2 * E_max * K_ap))
      ((ε / (16 * (2 * M_q) * Real.sqrt B_v2)) ^ 2 / K_ap) := ⟨_, rfl⟩
  have hη1_pos : 0 < η₁ := by rw [hη1_eq]; exact lt_min (by positivity) (by positivity)
  obtain ⟨U₁, hU₁_cd, hU₁_res4, hU₁_L2⟩ := hfwd_τ (by positivity : 0 < η₁ / 16)
  let u₁_4L : R3 → ℂ := fun y => ksuLead1 hm hma c s ξ n τ y + U₁ y
  have hu₁_4L_cd : ContDiff ℝ 2 u₁_4L :=
    (contDiff_ksuLead1 hm hma c s ξ n τ).add (hU₁_cd.of_le (by simp))
  let v₁ : R3 → ℂ := wedgeAntisym L u₁_4L
  have hv₁_cd : ContDiff ℝ 2 v₁ := contDiff_wedgeAntisym hu₁_4L_cd
  have hv₁_res : ∫ x in boxSetND e3 L, ‖-laplacian v₁ x + q₁ x * v₁ x‖ ^ 2 ≤ η₁ := by
    have h := wedgeAntisym_residual_L2_le hL hq₁_c hqt₁_c hq₁_eq hqt₁_s1 hqt₁_s2 hu₁_4L_cd
    calc _ ≤ 16 * ∫ z in boxSetND e3 (4 * L), ‖-laplacian u₁_4L z + qt₁ z * u₁_4L z‖ ^ 2 := h
      _ ≤ 16 * (η₁ / 16) := mul_le_mul_of_nonneg_left hU₁_res4 (by norm_num)
      _ = η₁ := by ring
  obtain ⟨w_re, w_im, F_re, F_im, u₁_re, u₁_im, hw_re, hw_im, hwk_re, hwk_im, hlift_err, hae_F⟩ :=
    wedge_forward_lift_approx_L2_3D hL hδ hδL hc_min hMq_pos.le hγ₁ hγ₂ hbnd₁ hbnd₂
      hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂ hq₁_le hq₂_le hdtn hv₁_cd
      (fun _ hx => wedgeAntisym_eq_zero_face1 u₁_4L hx)
      (fun _ hx => wedgeAntisym_eq_zero_face2 u₁_4L hx) hv₁_res
  rw [← hKap_eq] at hlift_err
  let w_val : R3 → ℂ := fun x =>
    (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
      Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)
  let F_val : R3 → ℂ := fun x =>
    (((F_re : R3 → ℝ) x : ℝ) : ℂ) + Complex.I * (((F_im : R3 → ℝ) x : ℝ) : ℂ)
  let u₁_val : R3 → ℂ := fun x =>
    (((u₁_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) +
      Complex.I * (((u₁_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)
  have hmem_c : ∀ {f g : R3 → ℝ}, MemLp f 2 (μBox3 L) → MemLp g 2 (μBox3 L) →
      MemLp (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) 2 (μBox3 L) := fun {f g} hf hg => by
    have hsm : AEStronglyMeasurable (fun x => (f x : ℂ) + Complex.I * (g x : ℂ)) (μBox3 L) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).add
        (aestronglyMeasurable_const.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable))
    rw [memLp_two_iff_integrable_sq_norm hsm]
    have heq : (fun x => ‖(f x : ℂ) + Complex.I * (g x : ℂ)‖ ^ 2) =
        fun x => f x ^ 2 + g x ^ 2 := funext fun x => by
      have h1 : (f x : ℂ) + Complex.I * (g x : ℂ) = (f x : ℂ) + (g x : ℂ) * Complex.I := by ring
      rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
    rw [heq]; exact hf.integrable_sq.add hg.integrable_sq
  have hw_mem : MemLp w_val 2 (μBox3 L) :=
    hmem_c (memLp_h1_coord_ks L w_re 0) (memLp_h1_coord_ks L w_im 0)
  have hu1w_mem : MemLp u₁_val 2 (μBox3 L) :=
    hmem_c (memLp_h1_coord_ks L u₁_re 0) (memLp_h1_coord_ks L u₁_im 0)
  have hF_mem : MemLp F_val 2 (μBox3 L) := hmem_c (Lp.memLp F_re) (Lp.memLp F_im)
  have hw_L2_nn : 0 ≤ ∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2 :=
    setIntegral_nonneg (measurableSet_boxSetND e3 L) fun _ _ => sq_nonneg _
  obtain ⟨B_w, hBw_eq⟩ : ∃ x : ℝ, x = (∫ x in boxSetND e3 L, ‖w_val x‖ ^ 2) + 1 := ⟨_, rfl⟩
  have hBw_pos : 0 < B_w := by linarith only [hw_L2_nn, hBw_eq]
  -- Step 3: Dual quasimode u₂_4L on Q_{4L} → antisymmetrized v₂ on Q_L
  obtain ⟨η₂, hη2_eq⟩ : ∃ x : ℝ, x = (ε / (16 * Real.sqrt B_w)) ^ 2 := ⟨_, rfl⟩
  have hη2_pos : 0 < η₂ := by rw [hη2_eq]; positivity
  obtain ⟨U₂, hU₂_cd, hU₂_res4, hU₂_L2, hU₂_three⟩ := hdual_τ (by positivity : 0 < η₂ / 16)
  let u₂_4L : R3 → ℂ := fun y => ksuLead2 hm hma c s τ y + U₂ y
  have hu₂_4L_cd : ContDiff ℝ 2 u₂_4L :=
    (contDiff_ksuLead2 hm hma c s τ).add (hU₂_cd.of_le (by simp))
  let v₂ : R3 → ℂ := wedgeAntisym L u₂_4L
  have hv₂_cd : ContDiff ℝ 2 v₂ := contDiff_wedgeAntisym hu₂_4L_cd
  have hv₂_res : ∫ x in boxSetND e3 L, ‖-laplacian v₂ x + q₂ x * v₂ x‖ ^ 2 ≤ η₂ := by
    have h := wedgeAntisym_residual_L2_le hL hq₂_c hqt₂_c hq₂_eq hqt₂_s1 hqt₂_s2 hu₂_4L_cd
    calc _ ≤ 16 * ∫ z in boxSetND e3 (4 * L), ‖-laplacian u₂_4L z + qt₂ z * u₂_4L z‖ ^ 2 := h
      _ ≤ 16 * (η₂ / 16) := mul_le_mul_of_nonneg_left hU₂_res4 (by norm_num)
      _ = η₂ := by ring
  have hv₂_L2_le : ∫ x in boxSetND e3 L, ‖v₂ x‖ ^ 2 ≤ B_v2 := by
    rw [hBv2_eq]
    exact wedge_dual_antisym_L2_bound hL hm hma hC2_pos hτ_pos hτ_ge1 hT_le hLead2_bd
      (hU₂_cd.of_le (by simp)) hU₂_L2
  -- Step 4: Spectral approximant wN from specApprox3DC_singleFace_package
  obtain ⟨hwN_cd, hwN_bdry, ht_val, ht_lap, ht_sf⟩ :=
    specApprox3DC_singleFace_package hL hw_re hw_im hwk_re hwk_im
  let wN := specApprox3DC L (sineCoeffR L F_re) (sineCoeffR L F_im)
  obtain ⟨B_sf, hBsf_eq⟩ : ∃ x : ℝ,
      x = (∫ y in boxCube 2 L, ‖v₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) + 1 := ⟨_, rfl⟩
  have hBsf_pos : 0 < B_sf := by
    have hnn : 0 ≤ ∫ y in boxCube 2 L, ‖v₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2 :=
      setIntegral_nonneg (measurableSet_boxCube 2 L) fun _ _ => sq_nonneg _
    linarith only [hnn, hBsf_eq]
  obtain ⟨δ_val, hδv_eq⟩ : ∃ x : ℝ, x = min (1 / (2 * (R_max ^ 2 * E_max) * (2 * M_q ^ 2)))
      (min ((ε / (16 * Real.sqrt (η₂ + 1))) ^ 2) ((ε / (32 * M_q * Real.sqrt B_v2)) ^ 2)) :=
    ⟨_, rfl⟩
  obtain ⟨δ_lap, hδl_eq⟩ : ∃ x : ℝ,
      x = min (1 / (2 * R_max ^ 2 * E_max)) ((ε / (32 * Real.sqrt B_v2)) ^ 2) := ⟨_, rfl⟩
  obtain ⟨δ_sf, hδs_eq⟩ : ∃ x : ℝ,
      x = min (1 / (3 * (a - L / 2) * τ * E_max)) ((ε / (16 * Real.sqrt B_sf)) ^ 2) := ⟨_, rfl⟩
  have hδv_pos : 0 < δ_val := by
    rw [hδv_eq]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hδl_pos : 0 < δ_lap := by rw [hδl_eq]; exact lt_min (by positivity) (by positivity)
  have hδs_pos : 0 < δ_sf := by
    have haL : 0 < a - L / 2 := by linarith
    rw [hδs_eq]; exact lt_min (by positivity) (by positivity)
  obtain ⟨Nv, hNv⟩ := Metric.tendsto_atTop.mp ht_val δ_val hδv_pos
  obtain ⟨Nl, hNl⟩ := Metric.tendsto_atTop.mp ht_lap δ_lap hδl_pos
  obtain ⟨Ns, hNs⟩ := Metric.tendsto_atTop.mp ht_sf δ_sf hδs_pos
  set N := max Nv (max Nl Ns)
  have hwN_val_le : ∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2 ≤ δ_val := by
    have h := hNv N (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxSetND e3 L)
      fun _ _ => sq_nonneg _)] at h
    have heq : ∫ x in boxSetND e3 L, ‖wN N x - w_val x‖ ^ 2 =
        ∫ x in boxSetND e3 L, ‖wN N x - (((w_re.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ) -
          Complex.I * (((w_im.1 x : EuclideanSpace ℝ (Fin 4)) 0 : ℝ) : ℂ)‖ ^ 2 :=
      setIntegral_congr_fun (measurableSet_boxSetND e3 L) fun x _ => by
        dsimp only [w_val]; congr 2; ring
    rw [heq]; exact h.le
  have hwN_lap_le : ∫ x in boxSetND e3 L, ‖-laplacian (wN N) x - F_val x‖ ^ 2 ≤ δ_lap := by
    have h := hNl N ((le_max_left _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxSetND e3 L)
      fun _ _ => sq_nonneg _)] at h
    exact h.le
  have hwN_sf_le : singleFaceBdryNormSq L (wN N) ≤ δ_sf := by
    have h := hNs N ((le_max_right _ _).trans (le_max_right _ _))
    unfold singleFaceBdryNormSq at h ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (measurableSet_boxCube 2 L)
      fun _ _ => sq_nonneg _)] at h
    exact h.le
  have hres_wN_diff : ∫ x in boxSetND e3 L,
      ‖(-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x‖ ^ 2 ≤
      2 * δ_lap + 2 * M_q ^ 2 * δ_val :=
    wedge_spectral_residual_diff_le hq₁_c hq₂_c hq₁_le hq₂_le (hwN_cd N) hw_mem hF_mem hu1w_mem
      hae_F hwN_val_le hwN_lap_le
  -- Step 5: Shifted-pole Carleman estimate on wN N
  have hunm_le : threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ (wN N) ≤ C_unm / τ :=
    wedge_moment_carleman_unm_bound (C_bulk := C_bulk) (C_unm := C_unm) hL hm hmL hma hc₀ hMq_pos
      hRmax_pos hML1_pos hEmax_pos hKap_pos hC1_pos hτ_pos hτ_ge1 hR_le hT_le hφ_bd hφ_ub hτ_q
      hCbulk_eq hCunm_eq (hδl_eq.le.trans (min_le_left _ _)) (hδv_eq.le.trans (min_le_left _ _))
      (hη1_eq.le.trans (min_le_left _ _)) (hδs_eq.le.trans (min_le_left _ _))
      hLead1_bd hq₁_c hq₂_c hq₁_le hq₂_le (hU₁_cd.of_le (by simp)) hU₁_L2 (hwN_cd N)
      (hwN_bdry N) hu1w_mem hwN_sf_le hres_wN_diff hlift_err
  -- Step 6: Green's 2nd identity + assemble all error bounds!
  have hflux_tot : ‖-boxBoundaryFluxND e3 L (wN N) v₂‖ ≤ ε / 16 + ε / 8 := by
    rw [norm_neg]
    have hbf := wedge_boundary_flux_bound_3D hL hm hma (hwN_cd N) (hwN_bdry N) hv₂_cd
      (fun _ hx => wedgeAntisym_eq_zero_face1 u₂_4L hx)
      (fun _ hx => wedgeAntisym_eq_zero_face2 u₂_4L hx) (c₀ := c₀) (τ := τ)
    have hsf_term : Real.sqrt (singleFaceBdryNormSq L (wN N)) *
        Real.sqrt (∫ y in boxCube 2 L, ‖v₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) ≤ ε / 16 := by
      have h1 : singleFaceBdryNormSq L (wN N) ≤ (ε / (16 * Real.sqrt B_sf)) ^ 2 :=
        hwN_sf_le.trans (hδs_eq.le.trans (min_le_right _ _))
      have h2 : Real.sqrt (singleFaceBdryNormSq L (wN N)) ≤ ε / (16 * Real.sqrt B_sf) := by
        calc _ ≤ Real.sqrt ((ε / (16 * Real.sqrt B_sf)) ^ 2) := Real.sqrt_le_sqrt h1
          _ = ε / (16 * Real.sqrt B_sf) := Real.sqrt_sq (by positivity)
      have h3 : Real.sqrt (∫ y in boxCube 2 L, ‖v₂ (boxPoint e3 0 (L / 2) y)‖ ^ 2) ≤
          Real.sqrt B_sf := Real.sqrt_le_sqrt (by linarith only [hBsf_eq])
      calc _ ≤ (ε / (16 * Real.sqrt B_sf)) * Real.sqrt B_sf :=
            mul_le_mul h2 h3 (Real.sqrt_nonneg _) (by positivity)
        _ = ε / 16 := by field_simp [(Real.sqrt_pos.mpr hBsf_pos).ne']
    have h3_term : 3 * Real.sqrt (threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ (wN N)) *
        Real.sqrt (threeOppositeFacesDualSq hm hma L c₀ τ v₂) ≤ ε / 8 := by
      have h1 : Real.sqrt (threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ (wN N)) ≤
          Real.sqrt C_unm / Real.sqrt τ := by
        rw [← Real.sqrt_div hCunm_pos.le]; exact Real.sqrt_le_sqrt hunm_le
      have h2 : Real.sqrt (threeOppositeFacesDualSq hm hma L c₀ τ v₂) ≤ Real.sqrt C_three :=
        Real.sqrt_le_sqrt hU₂_three
      calc _ ≤ 3 * (Real.sqrt C_unm / Real.sqrt τ) * Real.sqrt C_three := by gcongr
        _ = C_flux / Real.sqrt τ := by rw [hCflux_eq]; ring
        _ ≤ ε / 8 := hflux_eps
    linarith only [hbf, hsf_term, h3_term]
  obtain ⟨hT1, hT2, hT3⟩ := wedge_moment_T123_bounds (B_w := B_w) (η₂ := η₂) hL hMq_pos hKap_pos
    hBw_pos hBv2_pos hη2_pos hε (fun _ h => by linarith only [h]) hη2_eq
    (hη1_eq.le.trans (min_le_right _ _)) (hδl_eq.le.trans (min_le_right _ _))
    ((hδv_eq.le.trans (min_le_right _ _)).trans (min_le_left _ _))
    ((hδv_eq.le.trans (min_le_right _ _)).trans (min_le_right _ _))
    hq₁_c hq₂_c hq₁_le hq₂_le hv₁_cd.continuous hv₂_cd (hwN_cd N) hw_mem hu1w_mem hBw_eq.symm
    hv₂_res hv₂_L2_le hwN_val_le hres_wN_diff hlift_err
  set I_S1 : ℂ := ∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
    ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign1 y)
  set I_S2 : ℂ := ∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
    ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign2 y)
  set I_S12 : ℂ := ∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
    ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign12 y)
  have hT4_rem : ‖(∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) -
      (I_tgt - I_S1 - I_S2 + I_S12)‖ ≤ ε / 8 :=
    (wedge_moment_T4_and_cross_bound (C_rem := C_rem) hL hm hm2L hma hMq_pos hML1_pos hML2_pos
      hC1_pos hC2_pos hτ_pos hτ_ge1 hCrem_eq
      (fun y hy => hLead1_bd y (closedBox3_mono (by linarith : 2 * L ≤ 4 * L) hy))
      (fun y hy => hLead2_bd y (closedBox3_mono (by linarith : 2 * L ≤ 4 * L) hy))
      hqt₁_c hqt₂_c hqt₁_le hqt₂_le hq₁_eq hq₂_eq hqt₁_s1 hqt₁_s2 hqt₂_s1 hqt₂_s2 hdiff_x0
      hU₁_cd.continuous hU₂_cd.continuous hU₁_L2 hU₂_L2).trans hrem_eps
  have hT4 : ‖(∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) - I_tgt‖ ≤
      ε / 8 + 3 * (ε / 16) := by
    have hsp : (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) - I_tgt =
        ((∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) - (I_tgt - I_S1 - I_S2 + I_S12)) -
          I_S1 - I_S2 + I_S12 := by ring
    rw [hsp]
    have ht1 := norm_add_le
      (((∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) - (I_tgt - I_S1 - I_S2 + I_S12)) -
        I_S1 - I_S2) I_S12
    have ht2 := norm_sub_le
      (((∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) - (I_tgt - I_S1 - I_S2 + I_S12)) -
        I_S1) I_S2
    have ht3 := norm_sub_le
      ((∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) - (I_tgt - I_S1 - I_S2 + I_S12)) I_S1
    linarith only [ht1, ht2, ht3, hT4_rem, hI_S1_bd, hI_S2_bd, hI_S12_bd]
  have hsplit_all := wedge_green_split_identity hL I_tgt hq₁_c hq₂_c hq₁_le hq₂_le
    hv₁_cd.continuous hv₂_cd (hwN_cd N) hu1w_mem
  change ‖I_tgt‖ ≤ ε
  rw [hsplit_all]
  have h1 := norm_sub_le
    ((I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - v₁ x) * v₂ x) -
      (∫ x in boxSetND e3 L,
        ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * v₂ x) +
      (∫ x in boxSetND e3 L, wN N x * (-laplacian v₂ x + q₂ x * v₂ x)))
    (-boxBoundaryFluxND e3 L (wN N) v₂)
  have h2 := norm_add_le
    ((I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - v₁ x) * v₂ x) -
      (∫ x in boxSetND e3 L,
        ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * v₂ x))
    (∫ x in boxSetND e3 L, wN N x * (-laplacian v₂ x + q₂ x * v₂ x))
  have h3 := norm_sub_le
    ((I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x) -
      (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - v₁ x) * v₂ x))
    (∫ x in boxSetND e3 L,
      ((-laplacian (wN N) x + q₂ x * wN N x) - (q₁ x - q₂ x) * u₁_val x) * v₂ x)
  have h4 := norm_sub_le
    (I_tgt - ∫ x in boxSetND e3 L, (q₁ x - q₂ x) * v₁ x * v₂ x)
    (∫ x in boxSetND e3 L, (q₁ x - q₂ x) * (u₁_val x - v₁ x) * v₂ x)
  rw [norm_sub_rev I_tgt] at h4
  linarith only [h1, h2, h3, h4, hflux_tot, hT1, hT2, hT3, hT4, hε]

/-- **Hybrid Single-Face No-Collar Holomorphic-Moment × Transverse-Fourier Vanishing
(`c ≠ 0 ∧ s ≠ 0`):**
Proves that for every unit direction `(c, s) ∈ S¹` with `c ≠ 0 ∧ s ≠ 0`, every frequency `ξ : ℝ`,
and every power `n : ℕ`, the KSU holomorphic-moment × transverse-Fourier transform of the reflected
potential difference `qt₁ - qt₂` vanishes identically on `Q_{4L}`! -/
theorem wedge_single_face_moment_fourier_zero_nonzero_cs
    {L δ L' a m c₀ c_min C_max c s ξ : ℝ} (n : ℕ)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2)
    (hLL' : 4 * L < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a) (hc₀ : 0 < c₀)
    (hc_min : 0 < c_min) (hcs : c ^ 2 + s ^ 2 = 1) (hc_ne : c ≠ 0) (hs_ne : s ≠ 0)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hnd1₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₁ x (b3 1) = 0)
    (hnd2₁ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₁ x (b3 2) = 0)
    (hcol₁ : HasWedgeCollar L δ γ₁)
    (hnd1₂ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₂ x (b3 1) = 0)
    (hnd2₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₂ x (b3 2) = 0)
    (hcol₂ : HasWedgeCollar L δ γ₂)
    (hdtn : HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    ∫ y in boxSetND e3 (4 * L),
      (liouvillePotentialReal (wedgeShiftedRefl L γ₁) y -
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) y) *
        (((a - y 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s y ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ)) = 0 := by
  have h4L : 0 < 4 * L := by positivity
  have h2L : 0 < 2 * L := by positivity
  have hm2L : L < m := by linarith
  have hmL : L / 2 < m := by linarith
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hCmax : 0 < C_max := lt_of_lt_of_le hc_min ((hbnd₁ 0).1.trans (hbnd₁ 0).2)
  set γt₁ : R3 → ℝ := wedgeShiftedRefl L γ₁
  set γt₂ : R3 → ℝ := wedgeShiftedRefl L γ₂
  have hγt₁_cd : ContDiff ℝ 2 γt₁ := contDiff_wedgeShiftedRefl hγ₁ hnd1₁ hnd2₁
  have hγt₂_cd : ContDiff ℝ 2 γt₂ := contDiff_wedgeShiftedRefl hγ₂ hnd1₂ hnd2₂
  have hγt₁_pos : ∀ y, 0 < γt₁ y :=
    fun y => lt_of_lt_of_le hc_min (wedgeShiftedRefl_bounds hbnd₁ y).1
  have hγt₂_pos : ∀ y, 0 < γt₂ y :=
    fun y => lt_of_lt_of_le hc_min (wedgeShiftedRefl_bounds hbnd₂ y).1
  set q₁ : R3 → ℂ := liouvillePotentialReal γ₁
  set q₂ : R3 → ℂ := liouvillePotentialReal γ₂
  set qt₁ : R3 → ℂ := liouvillePotentialReal γt₁
  set qt₂ : R3 → ℂ := liouvillePotentialReal γt₂
  have hq_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hγp => by
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
    exact hl.div hsc.continuous (realCondSqrt_ne_zero hγp)
  have hq₁_c : Continuous q₁ := hq_cont hγ₁ hγ₁pos
  have hq₂_c : Continuous q₂ := hq_cont hγ₂ hγ₂pos
  have hqt₁_c : Continuous qt₁ := hq_cont hγt₁_cd hγt₁_pos
  have hqt₂_c : Continuous qt₂ := hq_cont hγt₂_cd hγt₂_pos
  have hqt₁_s1 : ∀ y : R3, qt₁ (reflSign1 y) = qt₁ y :=
    liouvillePotentialReal_wedgeShiftedRefl_reflSign1 hγ₁ hγ₁pos hnd1₁ hnd2₁
  have hqt₁_s2 : ∀ y : R3, qt₁ (reflSign2 y) = qt₁ y :=
    liouvillePotentialReal_wedgeShiftedRefl_reflSign2 hγ₁ hγ₁pos hnd1₁ hnd2₁
  have hqt₂_s1 : ∀ y : R3, qt₂ (reflSign1 y) = qt₂ y :=
    liouvillePotentialReal_wedgeShiftedRefl_reflSign1 hγ₂ hγ₂pos hnd1₂ hnd2₂
  have hqt₂_s2 : ∀ y : R3, qt₂ (reflSign2 y) = qt₂ y :=
    liouvillePotentialReal_wedgeShiftedRefl_reflSign2 hγ₂ hγ₂pos hnd1₂ hnd2₂
  have hq₁_eq : ∀ x ∈ boxSetND e3 L, q₁ x = qt₁ (x + wedgeShift L) := fun x hx =>
    (liouvillePotentialReal_wedgeShiftedRefl_add_shift hγ₁ hγ₁pos hnd1₁ hnd2₁ hx).symm
  have hq₂_eq : ∀ x ∈ boxSetND e3 L, q₂ x = qt₂ (x + wedgeShift L) := fun x hx =>
    (liouvillePotentialReal_wedgeShiftedRefl_add_shift hγ₂ hγ₂pos hnd1₂ hnd2₂ hx).symm
  have hqt₁_col : ∀ y : R3, L / 2 - δ < |y 0| ∨ L - δ < |y 1| ∨ L - δ < |y 2| → qt₁ y = 0 :=
    fun _ hy => liouvillePotentialReal_wedgeShiftedRefl_zero_of_collar hγ₁ hγ₁pos hnd1₁ hnd2₁
      hcol₁ hy
  have hqt₂_col : ∀ y : R3, L / 2 - δ < |y 0| ∨ L - δ < |y 1| ∨ L - δ < |y 2| → qt₂ y = 0 :=
    fun _ hy => liouvillePotentialReal_wedgeShiftedRefl_zero_of_collar hγ₂ hγ₂pos hnd1₂ hnd2₂
      hcol₂ hy
  have hdiff_x0 : ∀ y : R3, L / 2 ≤ |y 0| → qt₁ y - qt₂ y = 0 := fun y hy => by
    rw [hqt₁_col y (Or.inl (by linarith)), hqt₂_col y (Or.inl (by linarith)), sub_self]
  -- Real difference f_diff on Q_{2L} vanishes in a (δ/2)-collar of ∂Q_{2L}
  let f_diff : R3 → ℝ := fun y => liouvillePotentialR γt₁ y - liouvillePotentialR γt₂ y
  have hf_diff_eq : ∀ y : R3, (f_diff y : ℂ) = qt₁ y - qt₂ y := fun y => by
    dsimp only [f_diff, qt₁, qt₂]
    rw [Complex.ofReal_sub, ← liouvillePotentialReal_eq_ofReal_R hγt₁_cd hγt₁_pos y,
      ← liouvillePotentialReal_eq_ofReal_R hγt₂_cd hγt₂_pos y]
  have hf_diff_c : Continuous f_diff := by
    have hre : f_diff = fun y => (qt₁ y - qt₂ y).re := funext fun y => by
      rw [← hf_diff_eq y, Complex.ofReal_re]
    rw [hre]; exact Complex.continuous_re.comp (hqt₁_c.sub hqt₂_c)
  have hf_diff_supp : ∀ y : R3, (∃ j : Fin 3, (2 * L) / 2 - δ / 2 ≤ |y j|) → f_diff y = 0 := by
    rintro y ⟨j, hj⟩
    have hcond : L / 2 - δ < |y 0| ∨ L - δ < |y 1| ∨ L - δ < |y 2| := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · left; linarith
      · right; left; linarith
      · right; right; linarith
    have hc0 : (f_diff y : ℂ) = 0 := by
      rw [hf_diff_eq y, hqt₁_col y hcond, hqt₂_col y hcond, sub_self]
    exact Complex.ofReal_eq_zero.mp hc0
  -- Integral over Q_{4L} equals integral over Q_{2L}
  set I_tgt : ℂ := ∫ y in boxSetND e3 (2 * L),
    (qt₁ y - qt₂ y) * (((a - y 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s y ^ n *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ))
  have h4_eq_2 : ∫ y in boxSetND e3 (4 * L),
      (qt₁ y - qt₂ y) * (((a - y 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s y ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ)) = I_tgt := by
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (measurableSet_boxSetND e3 (4 * L)).nullMeasurableSet
      (boxSetND_e3_mono (by linarith : 2 * L ≤ 4 * L))
      (Filter.Eventually.of_forall fun y hy => ?_)
    have hnot : y ∉ boxSetND e3 (2 * L) := hy.2
    have hex : ∃ j : Fin 3, (2 * L) / 2 - δ / 2 ≤ |y j| := by
      by_contra hall; push Not at hall
      refine hnot (mem_boxSetND_e3_iff.mpr fun j => ?_)
      have hj := abs_lt.mp (hall j); constructor <;> linarith [hj.1, hj.2]
    have h0 : qt₁ y - qt₂ y = 0 := by rw [← hf_diff_eq y, hf_diff_supp y hex, Complex.ofReal_zero]
    rw [h0]; ring
  rw [h4_eq_2]
  -- Compact bounds on closedBox3 (4 * L)
  obtain ⟨M1_q, hM1_q⟩ :=
    (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn hqt₁_c.continuousOn
  obtain ⟨M2_q, hM2_q⟩ :=
    (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn hqt₂_c.continuousOn
  obtain ⟨M1_o, hM1_o⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hq₁_c.continuousOn
  obtain ⟨M2_o, hM2_o⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hq₂_c.continuousOn
  set M_q : ℝ := max (max (max M1_q M2_q) (max M1_o M2_o)) 1
  have hMq_pos : 0 < M_q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hq₁_le : ∀ x ∈ closedBox3 L, ‖q₁ x‖ ≤ M_q := fun x hx =>
    (hM1_o x hx).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hq₂_le : ∀ x ∈ closedBox3 L, ‖q₂ x‖ ≤ M_q := fun x hx =>
    (hM2_o x hx).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  have hqt₁_le : ∀ y ∈ closedBox3 (2 * L), ‖qt₁ y‖ ≤ M_q := fun y hy =>
    (hM1_q y (closedBox3_mono (by linarith : 2 * L ≤ 4 * L) hy)).trans
      (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  have hqt₂_le : ∀ y ∈ closedBox3 (2 * L), ‖qt₂ y‖ ≤ M_q := fun y hy =>
    (hM2_q y (closedBox3_mono (by linarith : 2 * L ≤ 4 * L) hy)).trans
      (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _))
  obtain ⟨M_r, hMr⟩ := (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn
    (contDiff_ksuR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_t, hMt⟩ := (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn
    (contDiff_ksuLogR hm hma (n := 1)).continuous.continuousOn
  obtain ⟨M_w, hMw⟩ := (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn
    (contDiff_ksuW0 hm hma c s (n := 1)).continuous.continuousOn
  obtain ⟨M_z, hMz⟩ := (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn
    (contDiff_ksuZ hm hma c s (n := 1)).continuous.continuousOn
  obtain ⟨M_p, hMp⟩ := (isCompact_closedBox3 (4 * L)).exists_bound_of_continuousOn
    ((Real.continuous_sqrt.comp (continuous_const.add
      ((contDiff_ksuP hm hma c s (n := 1)).continuous.pow 2))).continuousOn)
  set R_max : ℝ := max M_r 1
  set T_max : ℝ := max M_t 0
  set M_L2 : ℝ := max M_w 1
  set M_P : ℝ := max M_p 1
  set M_L1 : ℝ := M_L2 * M_P * (max M_z 1) ^ n
  have hRmax_pos : 0 < R_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hTmax_nn : 0 ≤ T_max := le_max_right _ _
  have hML2_pos : 0 < M_L2 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMP_pos : 0 < M_P := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hML1_pos : 0 < M_L1 := by positivity
  have hR_le : ∀ z ∈ closedBox3 (4 * L), ksuR hm hma z ≤ R_max := fun z hz => by
    have h := hMr z hz; rw [Real.norm_of_nonneg (ksuR_pos hm hma z).le] at h
    exact h.trans (le_max_left _ _)
  have hT_le : ∀ z ∈ closedBox3 (4 * L), |ksuLogR hm hma z| ≤ T_max := fun z hz => by
    have h := hMt z hz; rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
  have hLead1_bd : ∀ (τ : ℝ) (z : R3), z ∈ closedBox3 (4 * L) →
      ‖((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead1 hm hma c s ξ n τ z‖ ≤ M_L1 := by
    intro τ z hz
    unfold ksuLead1 ksuH ksuH1D ksuZ
    have hce : ((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) *
        Complex.exp ((τ : ℂ) * ((ksuLogR hm hma z : ℂ) - Complex.I * (ksuPsi hm hma c s z : ℂ))) =
        Complex.exp (((-(τ * ksuPsi hm hma c s z) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have h1 : ((Real.exp (-τ * ksuLogR hm hma z) : ℝ) : ℂ) *
        (((ksuW0 hm hma c s z : ℝ) : ℂ) *
          (((Real.sqrt (1 + ksuP hm hma c s z ^ 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s z : ℂ))) *
          (Complex.exp ((τ : ℂ) * ((ksuLogR hm hma z : ℂ) -
            Complex.I * (ksuPsi hm hma c s z : ℂ))) *
            ((ksuLogR hm hma z : ℂ) - Complex.I * (ksuPsi hm hma c s z : ℂ)) ^ n)) =
        ((ksuW0 hm hma c s z : ℝ) : ℂ) *
          ((Real.sqrt (1 + ksuP hm hma c s z ^ 2) : ℝ) : ℂ) *
          Complex.exp (((-(ξ * ksuP hm hma c s z) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((-(τ * ksuPsi hm hma c s z) : ℝ) : ℂ) * Complex.I) *
          ksuZ hm hma c s z ^ n := by
      unfold ksuZ
      have heq1 : -Complex.I * (ξ : ℂ) * (ksuP hm hma c s z : ℂ) =
          ((-(ξ * ksuP hm hma c s z) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [← hce, heq1]; ring
    rw [h1, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_exp_ofReal_mul_I, mul_one, mul_one, norm_pow, Complex.norm_real,
      Complex.norm_real]
    have hw_le : ‖ksuW0 hm hma c s z‖ ≤ M_L2 := (hMw z hz).trans (le_max_left _ _)
    have hp_le : ‖Real.sqrt (1 + ksuP hm hma c s z ^ 2)‖ ≤ M_P := (hMp z hz).trans (le_max_left _ _)
    have hz_le : ‖ksuZ hm hma c s z‖ ≤ max M_z 1 := (hMz z hz).trans (le_max_left _ _)
    have hwp : ‖ksuW0 hm hma c s z‖ * ‖Real.sqrt (1 + ksuP hm hma c s z ^ 2)‖ ≤ M_L2 * M_P :=
      mul_le_mul hw_le hp_le (norm_nonneg _) hML2_pos.le
    calc _ ≤ (M_L2 * M_P) * (max M_z 1) ^ n :=
          mul_le_mul hwp (pow_le_pow_left₀ (norm_nonneg _) hz_le n) (pow_nonneg (norm_nonneg _) n)
            (mul_pos hML2_pos hMP_pos).le
      _ = M_L1 := rfl
  have hLead2_bd : ∀ (τ : ℝ) (z : R3), z ∈ closedBox3 (4 * L) →
      ‖((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) * ksuLead2 hm hma c s τ z‖ ≤ M_L2 := by
    intro τ z hz
    unfold ksuLead2 ksuZ
    have hce : ((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) *
        Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma z : ℂ) -
          Complex.I * (ksuPsi hm hma c s z : ℂ))) =
        Complex.exp (((τ * ksuPsi hm hma c s z : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
    have h1 : ((Real.exp (τ * ksuLogR hm hma z) : ℝ) : ℂ) *
        (((ksuW0 hm hma c s z : ℝ) : ℂ) *
          Complex.exp (-(τ : ℂ) * ((ksuLogR hm hma z : ℂ) -
            Complex.I * (ksuPsi hm hma c s z : ℂ)))) =
        ((ksuW0 hm hma c s z : ℝ) : ℂ) *
          Complex.exp (((τ * ksuPsi hm hma c s z : ℝ) : ℂ) * Complex.I) := by
      rw [← hce]; ring
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    exact (hMw z hz).trans (le_max_left _ _)
  -- Obtain forward & dual KSU quasimode families on Q_{4L}
  obtain ⟨τ₀₁, hτ01_ge1, C₁, hC1_pos, hfwd⟩ :=
    ksu_cgo_forward_quasimode_exists n h4L hLL' hm hmL' hma hc₀ hcs hqt₁_c
  obtain ⟨τ₀₂, hτ02_ge1, C₂, hC2_pos, C_three, hCthree_pos, hdual⟩ :=
    wedge_dual_cgo_three_faces_bound hL hLL' hm hmL' hma hc₀ hcs hqt₂_c
  -- Obtain non-stationary-phase Tendsto 0 for the 3 reflected leading cross integrals!
  have hosc_gen := wedge_nonstat_reflected_tendsto_zero (c := c) (s := s) (ξ := ξ) n hL hδ hδL
    hm hma hf_diff_c hf_diff_eq hf_diff_supp
  have hosc1 := hosc_gen reflSign1 contDiff_reflSign1 (ksuLogR_reflSign1 hm hma)
    (fun y hy => wedge_phase_grad_pos_S1 hm hma hcs hc_ne
      (lt_of_le_of_lt (by simpa using mem_closedBox3_iff.mp hy 0) hm2L))
  have hosc2 := hosc_gen reflSign2 contDiff_reflSign2 (ksuLogR_reflSign2 hm hma)
    (fun y hy => wedge_phase_grad_pos_S2 hm hma hcs hs_ne
      (lt_of_le_of_lt (by simpa using mem_closedBox3_iff.mp hy 0) hm2L))
  have hosc12 := hosc_gen reflSign12 contDiff_reflSign12 (ksuLogR_reflSign12 hm hma)
    (fun y hy => wedge_phase_grad_pos_S12 hm hma hcs
      (lt_of_le_of_lt (by simpa using mem_closedBox3_iff.mp hy 0) hm2L))
  set V_4L : ℝ := (volume (boxSetND e3 (4 * L))).toReal
  set V_2L : ℝ := (volume (boxSetND e3 (2 * L))).toReal
  have hV4L_nn : 0 ≤ V_4L := ENNReal.toReal_nonneg
  have hV2L_nn : 0 ≤ V_2L := ENNReal.toReal_nonneg
  set C_bulk : ℝ := 128 * M_q ^ 2 * R_max ^ 2 * Real.exp (c₀ * T_max ^ 2) *
    (M_L1 ^ 2 * V_4L + C₁)
  have hCbulk_nn : 0 ≤ C_bulk := by positivity
  set C_unm : ℝ := (6 * C_bulk + 17) / L
  have hCunm_pos : 0 < C_unm := by positivity
  set C_flux : ℝ := 3 * Real.sqrt C_unm * Real.sqrt C_three
  have hCflux_pos : 0 < C_flux := by positivity
  set C_rem : ℝ := 8 * M_q * (M_L1 * Real.sqrt V_2L * Real.sqrt C₂ +
    M_L2 * Real.sqrt V_2L * Real.sqrt C₁ + Real.sqrt C₁ * Real.sqrt C₂)
  have hCrem_pos : 0 < C_rem := by positivity
  -- Prove ‖I_tgt‖ = 0 by showing ‖I_tgt‖ ≤ ε for every ε > 0
  suffices hzero : ‖I_tgt‖ = 0 from norm_eq_zero.mp hzero
  apply le_antisymm _ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  -- Pick τ_osc so all 3 non-stationary-phase reflected integrals have norm ≤ ε / 16
  obtain ⟨τ_o1, hτo1⟩ := Metric.tendsto_atTop.mp hosc1 (ε / 16) (by positivity)
  obtain ⟨τ_o2, hτo2⟩ := Metric.tendsto_atTop.mp hosc2 (ε / 16) (by positivity)
  obtain ⟨τ_o12, hτo12⟩ := Metric.tendsto_atTop.mp hosc12 (ε / 16) (by positivity)
  set τ_osc : ℝ := max τ_o1 (max τ_o2 τ_o12)
  set τ_carl : ℝ := max (2 * c₀ * T_max + 1) (2 * M_q * R_max ^ 2 / Real.sqrt c₀ + 1)
  set τ_err : ℝ := max ((8 * C_flux / ε) ^ 2 + 1) (8 * C_rem / ε + 1)
  set τ : ℝ := max (max (max τ₀₁ τ₀₂) τ_osc) (max τ_carl τ_err)
  have hτ_1 : τ₀₁ ≤ τ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hτ_2 : τ₀₂ ≤ τ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hτ_o : τ_osc ≤ τ := (le_max_right _ _).trans (le_max_left _ _)
  have hτ_ge1 : 1 ≤ τ := hτ01_ge1.trans hτ_1
  have hτ_pos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ_ge1
  have hτ_t : 2 * c₀ * T_max < τ := by
    have h1 : 2 * c₀ * T_max + 1 ≤ τ :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    linarith only [h1]
  have hτ_q : 4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2 := by
    have h1 : 2 * M_q * R_max ^ 2 / Real.sqrt c₀ ≤ τ := by
      have h2 : 2 * M_q * R_max ^ 2 / Real.sqrt c₀ + 1 ≤ τ :=
        ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
      linarith only [h2]
    have h2 : 2 * M_q * R_max ^ 2 ≤ Real.sqrt c₀ * τ := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hc₀)] at h1; linarith only [h1]
    have h3 := pow_le_pow_left₀ (by positivity) h2 2
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc₀.le] at h3
    linarith only [h3]
  have hshift_mem4 : ∀ x ∈ closedBox3 L, x + wedgeShift L ∈ closedBox3 (4 * L) := fun x hx => by
    rw [mem_closedBox3_iff] at hx ⊢; intro k
    have hk := hx k
    have hs0 : (x + wedgeShift L) 0 = x 0 := by simp [wedgeShift, mk3]
    have hs1 : (x + wedgeShift L) 1 = x 1 + L / 2 := by simp [wedgeShift, mk3]
    have hs2 : (x + wedgeShift L) 2 = x 2 + L / 2 := by simp [wedgeShift, mk3]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [hs0]; linarith
    · rw [hs1, abs_le]; rw [abs_le] at hk; constructor <;> linarith [hk.1, hk.2]
    · rw [hs2, abs_le]; rw [abs_le] at hk; constructor <;> linarith [hk.1, hk.2]
  have hφ_bd : ∀ x ∈ closedBox3 L,
      (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ∧
      -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ≤ 3 / 2 := fun x hx => by
    unfold ksuPhiDeriv
    have htx := hT_le (x + wedgeShift L) (hshift_mem4 x hx)
    have hsm : (c₀ / τ) * |ksuLogR hm hma (x + wedgeShift L)| ≤ 1 / 2 := by
      calc (c₀ / τ) * |ksuLogR hm hma (x + wedgeShift L)| ≤ (c₀ / τ) * T_max :=
            mul_le_mul_of_nonneg_left htx (by positivity)
        _ = (c₀ * T_max) / τ := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hτ_pos]; linarith only [hτ_t]
    have hab := abs_le.mp (show |(c₀ / τ) * ksuLogR hm hma (x + wedgeShift L)| ≤ 1 / 2 by
      rw [abs_mul, abs_of_pos (div_pos hc₀ hτ_pos)]; exact hsm)
    constructor <;> linarith only [hab.1, hab.2]
  have hflux_eps : C_flux / Real.sqrt τ ≤ ε / 8 := by
    have h1 : (8 * C_flux / ε) ^ 2 ≤ τ := by
      have h2 : (8 * C_flux / ε) ^ 2 + 1 ≤ τ :=
        ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith only [h2]
    have h2 : 8 * C_flux / ε ≤ Real.sqrt τ := by
      have h3 := Real.sqrt_le_sqrt h1; rwa [Real.sqrt_sq (by positivity)] at h3
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ_pos)]
    have h4 := (div_le_iff₀ hε).mp h2; linarith only [h4]
  have hrem_eps : C_rem / τ ≤ ε / 8 := by
    have h1 : 8 * C_rem / ε ≤ τ := by
      have h2 : 8 * C_rem / ε + 1 ≤ τ :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
      linarith only [h2]
    rw [div_le_iff₀ hτ_pos]
    have h4 := (div_le_iff₀ hε).mp h1; linarith only [h4]
  have hI_S1_bd : ‖∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
      ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign1 y)‖ ≤ ε / 16 := by
    have h := hτo1 τ ((le_max_left _ _).trans hτ_o); rw [dist_zero_right] at h; exact h.le
  have hI_S2_bd : ‖∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
      ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign2 y)‖ ≤ ε / 16 := by
    have h := hτo2 τ (((le_max_left _ _).trans (le_max_right _ _)).trans hτ_o)
    rw [dist_zero_right] at h; exact h.le
  have hI_S12_bd : ‖∫ y in boxSetND e3 (2 * L), (qt₁ y - qt₂ y) *
      ksuLead1 hm hma c s ξ n τ y * ksuLead2 hm hma c s τ (reflSign12 y)‖ ≤ ε / 16 := by
    have h := hτo12 τ (((le_max_right _ _).trans (le_max_right _ _)).trans hτ_o)
    rw [dist_zero_right] at h; exact h.le
  -- Fixed-τ constants
  set φ_m : R3 → ℝ := ksuPhi hm hma (-1) (c₀ / τ)
  set E_max : ℝ := Real.exp (2 * τ * T_max + c₀ * T_max ^ 2)
  have hEmax_pos : 0 < E_max := Real.exp_pos _
  have hφ_ub : ∀ x ∈ closedBox3 L, Real.exp (2 * τ * φ_m (x + wedgeShift L)) ≤ E_max :=
    fun x hx => by
      apply Real.exp_le_exp.mpr
      dsimp only [φ_m]; unfold ksuPhi
      have htx := hT_le (x + wedgeShift L) (hshift_mem4 x hx)
      have h1 : 2 * τ * (-1 * ksuLogR hm hma (x + wedgeShift L) +
            c₀ / τ / 2 * ksuLogR hm hma (x + wedgeShift L) ^ 2) =
          -2 * τ * ksuLogR hm hma (x + wedgeShift L) +
            c₀ * ksuLogR hm hma (x + wedgeShift L) ^ 2 := by field_simp [hτ_pos.ne']
      rw [h1]
      have h2 : -ksuLogR hm hma (x + wedgeShift L) ≤ T_max := (neg_le_abs _).trans htx
      have h3 : ksuLogR hm hma (x + wedgeShift L) ^ 2 ≤ T_max ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htx 2
      nlinarith only [h2, h3, hτ_pos, hc₀]
  set K_ap : ℝ := C_max ^ 2 * (L ^ 4 / (144 * c_min ^ 2))
  have hKap_pos : 0 < K_ap := by positivity
  set B_v2 : ℝ := 32 * Real.exp (2 * τ * T_max) * (M_L2 ^ 2 * V_4L + C₂) + 1
  have hBv2_pos : 0 < B_v2 := by positivity
  exact wedge_single_face_moment_eps_step (C_bulk := C_bulk) (C_unm := C_unm) (C_flux := C_flux)
    (C_rem := C_rem) (K_ap := K_ap) (B_v2 := B_v2) hL hδ hδL hm hmL hm2L hma hc₀ hc_min hMq_pos
    hRmax_pos hML1_pos hML2_pos hC1_pos hC2_pos hCunm_pos hτ_pos hτ_ge1 hEmax_pos hKap_pos hBv2_pos
    hε rfl rfl rfl rfl rfl rfl hR_le hT_le hφ_bd hφ_ub hτ_q hflux_eps hrem_eps (hLead1_bd τ)
    (hLead2_bd τ) hγ₁ hγ₂ hbnd₁ hbnd₂ hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂ hdtn hq₁_c hq₂_c hqt₁_c
    hqt₂_c hq₁_le hq₂_le hqt₁_le hqt₂_le hq₁_eq hq₂_eq hqt₁_s1 hqt₁_s2 hqt₂_s1 hqt₂_s2 hdiff_x0
    (fun {η} hη => hfwd hτ_1 hη) (fun {η} hη => hdual hτ_2 hη) hI_S1_bd hI_S2_bd hI_S12_bd

/-- **Extension to ALL `(c, s) ∈ S¹` by Continuity & Dominated Convergence:**
Eliminates the generic-direction constraint `c ≠ 0 ∧ s ≠ 0` by approaching `(c, s)` along the
unit circle `S¹` via `(c_k, s_k)` with `c_k ≠ 0 ∧ s_k ≠ 0`. -/
theorem wedge_single_face_moment_fourier_zero
    {L δ L' a m c₀ c_min C_max c s ξ : ℝ} (n : ℕ)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2)
    (hLL' : 4 * L < L') (hm : 0 < m) (hmL' : L' / 2 < m) (hma : m < a) (hc₀ : 0 < c₀)
    (hc_min : 0 < c_min) (hcs : c ^ 2 + s ^ 2 = 1)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hnd1₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₁ x (b3 1) = 0)
    (hnd2₁ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₁ x (b3 2) = 0)
    (hcol₁ : HasWedgeCollar L δ γ₁)
    (hnd1₂ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₂ x (b3 1) = 0)
    (hnd2₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₂ x (b3 2) = 0)
    (hcol₂ : HasWedgeCollar L δ γ₂)
    (hdtn : HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    ∫ y in boxSetND e3 (4 * L),
      (liouvillePotentialReal (wedgeShiftedRefl L γ₁) y -
        liouvillePotentialReal (wedgeShiftedRefl L γ₂) y) *
        (((a - y 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma c s y ^ n *
        Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma c s y : ℂ)) = 0 := by
  by_cases hne : c ≠ 0 ∧ s ≠ 0
  · exact wedge_single_face_moment_fourier_zero_nonzero_cs n hL hδ hδL hLL' hm hmL' hma hc₀ hc_min
      hcs hne.1 hne.2 hγ₁ hγ₂ hbnd₁ hbnd₂ hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂ hdtn
  -- Construct a sequence (ck k, sk k) on S¹ with ck k ≠ 0, sk k ≠ 0, tending to (c, s)
  have hex_seq : ∃ (ck sk : ℕ → ℝ),
      (∀ k, ck k ^ 2 + sk k ^ 2 = 1) ∧ (∀ k, ck k ≠ 0) ∧ (∀ k, sk k ≠ 0) ∧
      Tendsto ck atTop (𝓝 c) ∧ Tendsto sk atTop (𝓝 s) := by
    have ht_tend : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 2) := fun k => by positivity
    have ht_lt1 : ∀ k : ℕ, 1 / ((k : ℝ) + 2) < 1 := fun k => by
      rw [div_lt_one (by positivity)]; linarith
    have hsq_tend : Tendsto (fun k : ℕ => Real.sqrt (1 - (1 / ((k : ℝ) + 2)) ^ 2)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun k : ℕ => 1 - (1 / ((k : ℝ) + 2)) ^ 2) atTop (𝓝 (1 - 0 ^ 2)) :=
        tendsto_const_nhds.sub (ht_tend.pow 2)
      have h1' : Tendsto (fun k : ℕ => 1 - (1 / ((k : ℝ) + 2)) ^ 2) atTop (𝓝 1) := by
        simpa using h1
      have h2 : Tendsto (fun k : ℕ => Real.sqrt (1 - (1 / ((k : ℝ) + 2)) ^ 2)) atTop
          (𝓝 (Real.sqrt 1)) := (Real.continuous_sqrt.tendsto 1).comp h1'
      rwa [Real.sqrt_one] at h2
    by_cases hc0 : c = 0
    · refine ⟨fun k => 1 / ((k : ℝ) + 2),
        fun k => s * Real.sqrt (1 - (1 / ((k : ℝ) + 2)) ^ 2), ?_, fun k => (ht_pos k).ne', ?_,
        by rwa [hc0], ?_⟩
      · intro k
        have hs2 : s ^ 2 = 1 := by rw [hc0] at hcs; linarith
        have h1m : 0 ≤ 1 - (1 / ((k : ℝ) + 2)) ^ 2 := by
          have := ht_pos k; have := ht_lt1 k; nlinarith
        rw [mul_pow, Real.sq_sqrt h1m, hs2]; ring
      · intro k
        have hsne : s ≠ 0 := by intro hs0; rw [hc0, hs0] at hcs; norm_num at hcs
        have h1m : 0 < 1 - (1 / ((k : ℝ) + 2)) ^ 2 := by
          have := ht_pos k; have := ht_lt1 k; nlinarith
        exact mul_ne_zero hsne (Real.sqrt_pos.mpr h1m).ne'
      · simpa using hsq_tend.const_mul s
    · have hs0 : s = 0 := by by_contra hsne; exact hne ⟨hc0, hsne⟩
      refine ⟨fun k => c * Real.sqrt (1 - (1 / ((k : ℝ) + 2)) ^ 2),
        fun k => 1 / ((k : ℝ) + 2), ?_, ?_, fun k => (ht_pos k).ne', ?_, by rwa [hs0]⟩
      · intro k
        have hc2 : c ^ 2 = 1 := by rw [hs0] at hcs; linarith
        have h1m : 0 ≤ 1 - (1 / ((k : ℝ) + 2)) ^ 2 := by
          have := ht_pos k; have := ht_lt1 k; nlinarith
        rw [mul_pow, Real.sq_sqrt h1m, hc2]; ring
      · intro k
        have h1m : 0 < 1 - (1 / ((k : ℝ) + 2)) ^ 2 := by
          have := ht_pos k; have := ht_lt1 k; nlinarith
        exact mul_ne_zero hc0 (Real.sqrt_pos.mpr h1m).ne'
      · simpa using hsq_tend.const_mul c
  obtain ⟨ck, sk, hcs_k, hck_ne, hsk_ne, hck_t, hsk_t⟩ := hex_seq
  set qt₁ : R3 → ℂ := liouvillePotentialReal (wedgeShiftedRefl L γ₁)
  set qt₂ : R3 → ℂ := liouvillePotentialReal (wedgeShiftedRefl L γ₂)
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  have hγt₁_cd := contDiff_wedgeShiftedRefl hγ₁ hnd1₁ hnd2₁
  have hγt₂_cd := contDiff_wedgeShiftedRefl hγ₂ hnd1₂ hnd2₂
  have hγt₁_pos : ∀ y, 0 < wedgeShiftedRefl L γ₁ y :=
    fun y => lt_of_lt_of_le hc_min (wedgeShiftedRefl_bounds hbnd₁ y).1
  have hγt₂_pos : ∀ y, 0 < wedgeShiftedRefl L γ₂ y :=
    fun y => lt_of_lt_of_le hc_min (wedgeShiftedRefl_bounds hbnd₂ y).1
  have hq_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialReal γ) := fun {γ} hγ hγp => by
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
    exact hl.div hsc.continuous (realCondSqrt_ne_zero hγp)
  have hqt₁_c : Continuous qt₁ := hq_cont hγt₁_cd hγt₁_pos
  have hqt₂_c : Continuous qt₂ := hq_cont hγt₂_cd hγt₂_pos
  let G : (ℝ × ℝ) × R3 → ℂ := fun p =>
    (qt₁ p.2 - qt₂ p.2) * (((a - p.2 0)⁻¹ : ℝ) : ℂ) * ksuZ hm hma p.1.1 p.1.2 p.2 ^ n *
      Complex.exp (-Complex.I * (ξ : ℂ) * (ksuP hm hma p.1.1 p.1.2 p.2 : ℂ))
  -- Joint continuity of G on ([-2, 2] × [-2, 2]) × closedBox3 (4 * L)
  have hK_prod : IsCompact ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) ×ˢ closedBox3 (4 * L)) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBox3 (4 * L))
  have hG_cont : ContinuousOn G
      ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) ×ˢ closedBox3 (4 * L)) := by
    have hp0 : Continuous (fun p : (ℝ × ℝ) × R3 => p.2 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.comp continuous_snd
    have hp1 : Continuous (fun p : (ℝ × ℝ) × R3 => p.2 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_snd
    have hp2 : Continuous (fun p : (ℝ × ℝ) × R3 => p.2 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_snd
    have hc_p : Continuous (fun p : (ℝ × ℝ) × R3 => p.1.1) := continuous_fst.comp continuous_fst
    have hs_p : Continuous (fun p : (ℝ × ℝ) × R3 => p.1.2) := continuous_snd.comp continuous_fst
    have hinv_c : ContinuousOn (fun p : (ℝ × ℝ) × R3 => (((a - p.2 0)⁻¹ : ℝ) : ℂ))
        ((Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) ×ˢ closedBox3 (4 * L)) := by
      refine Complex.continuous_ofReal.continuousOn.comp
        ((continuousOn_const.sub hp0.continuousOn).inv₀ fun p hp => ?_) (Set.mapsTo_univ _ _)
      have h0 := (abs_le.mp (mem_closedBox3_iff.mp hp.2 0)).2
      change a - p.2 0 ≠ 0; linarith
    have hpsi_c : Continuous (fun p : (ℝ × ℝ) × R3 => ksuPsi hm hma p.1.1 p.1.2 p.2) := by
      unfold ksuPsi ksuYp ksuRPerp ksuRPerpSq ksuYq
      have hny0 : Continuous (fun p : (ℝ × ℝ) × R3 => ksuNegY0 hm hma p.2) :=
        (contDiff_ksuNegY0 hm hma (n := 1)).continuous.comp continuous_snd
      have hden_c : Continuous (fun p : (ℝ × ℝ) × R3 =>
          Real.sqrt (ksuNegY0 hm hma p.2 ^ 2 + (-p.1.2 * p.2 1 + p.1.1 * p.2 2) ^ 2)) :=
        Real.continuous_sqrt.comp ((hny0.pow 2).add
          (((hs_p.neg.mul hp1).add (hc_p.mul hp2)).pow 2))
      have hden_ne : ∀ p : (ℝ × ℝ) × R3,
          Real.sqrt (ksuNegY0 hm hma p.2 ^ 2 + (-p.1.2 * p.2 1 + p.1.1 * p.2 2) ^ 2) ≠ 0 :=
        fun p => (Real.sqrt_pos.mpr (by
          have hpos := ksuNegY0_pos hm hma p.2; positivity)).ne'
      exact continuous_const.sub (Real.continuous_arctan.comp
        (((hc_p.mul hp1).add (hs_p.mul hp2)).div hden_c hden_ne))
    have hz_c : Continuous (fun p : (ℝ × ℝ) × R3 => ksuZ hm hma p.1.1 p.1.2 p.2) := by
      unfold ksuZ
      exact (Complex.continuous_ofReal.comp
        ((contDiff_ksuLogR hm hma (n := 1)).continuous.comp continuous_snd)).sub
        (continuous_const.mul (Complex.continuous_ofReal.comp hpsi_c))
    have hp_c : Continuous (fun p : (ℝ × ℝ) × R3 => ksuP hm hma p.1.1 p.1.2 p.2) := by
      unfold ksuP ksuYq
      have hny0 : Continuous (fun p : (ℝ × ℝ) × R3 => ksuNegY0 hm hma p.2) :=
        (contDiff_ksuNegY0 hm hma (n := 1)).continuous.comp continuous_snd
      exact ((hs_p.neg.mul hp1).add (hc_p.mul hp2)).div hny0
        fun p => (ksuNegY0_pos hm hma p.2).ne'
    exact ((((hqt₁_c.sub hqt₂_c).comp continuous_snd).continuousOn.mul hinv_c).mul
      ((hz_c.pow n).continuousOn)).mul
      (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp hp_c))).continuousOn
  obtain ⟨M_G, hMG⟩ := hK_prod.exists_bound_of_continuousOn hG_cont
  set B_G : ℝ := max M_G 0
  have hcs_mem : ∀ {c' s' : ℝ}, c' ^ 2 + s' ^ 2 = 1 →
      (c', s') ∈ Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2 := fun {c' s'} h => by
    constructor <;> constructor <;> nlinarith only [h, sq_nonneg c', sq_nonneg s']
  have hzero_k : ∀ k : ℕ, ∫ y in boxSetND e3 (4 * L), G ((ck k, sk k), y) = 0 := fun k =>
    wedge_single_face_moment_fourier_zero_nonzero_cs n hL hδ hδL hLL' hm hmL' hma hc₀ hc_min
      (hcs_k k) (hck_ne k) (hsk_ne k) hγ₁ hγ₂ hbnd₁ hbnd₂ hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂ hdtn
  have htend_int : Tendsto (fun k : ℕ => ∫ y in boxSetND e3 (4 * L), G ((ck k, sk k), y))
      atTop (𝓝 (∫ y in boxSetND e3 (4 * L), G ((c, s), y))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B_G) ?_ ?_ ?_ ?_
    · intro k
      have hc_y : ContinuousOn (fun y : R3 => G ((ck k, sk k), y)) (closedBox3 (4 * L)) :=
        hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun y hy => ⟨hcs_mem (hcs_k k), hy⟩
      exact (hc_y.mono (boxSetND_subset_closedBox3 (4 * L))).aestronglyMeasurable
        (measurableSet_boxSetND e3 (4 * L))
    · exact integrableOn_box3_R_ksu (L := 4 * L) continuous_const
    · intro k
      refine (ae_restrict_mem (measurableSet_boxSetND e3 (4 * L))).mono fun y hy => ?_
      exact (hMG ((ck k, sk k), y)
        ⟨hcs_mem (hcs_k k), boxSetND_subset_closedBox3 (4 * L) hy⟩).trans (le_max_left _ _)
    · refine (ae_restrict_mem (measurableSet_boxSetND e3 (4 * L))).mono fun y hy => ?_
      have hmem : ((c, s), y) ∈ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) ×ˢ closedBox3 (4 * L) :=
        ⟨hcs_mem hcs, boxSetND_subset_closedBox3 (4 * L) hy⟩
      have hseq_mem : ∀ k : ℕ,
          ((ck k, sk k), y) ∈ (Set.Icc (-2 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) ×ˢ closedBox3 (4 * L) :=
        fun k => ⟨hcs_mem (hcs_k k), boxSetND_subset_closedBox3 (4 * L) hy⟩
      have hpair_t : Tendsto (fun k : ℕ => ((ck k, sk k), y)) atTop (𝓝 ((c, s), y)) :=
        (hck_t.prodMk_nhds hsk_t).prodMk_nhds tendsto_const_nhds
      exact (hG_cont ((c, s), y) hmem).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair_t
          (Filter.Eventually.of_forall hseq_mem))
  have hzero_t : Tendsto (fun k : ℕ => ∫ y in boxSetND e3 (4 * L), G ((ck k, sk k), y))
      atTop (𝓝 0) := by
    simp_rw [hzero_k]; exact tendsto_const_nhds
  exact tendsto_nhds_unique htend_int hzero_t

/-- **Kenig–Salo (2013) Hybrid Single-Face (`1/6`-Boundary) No-Collar 3D Calderón Uniqueness
in Weak `H¹(Q_L)`:**
If two `C²` conductivities `γ₁, γ₂ : ℝ³ → ℝ` bounded by `0 < c_min ≤ γ_j ≤ C_max` satisfy:
- vanishing normal derivatives `∂₁ γ_j = 0` on `{x 1 = -L/2}` and `∂₂ γ_j = 0` on `{x 2 = -L/2}`,
- `HasWedgeCollar L δ γ_j` (`0 < δ < L / 2`, requiring `γ_j = 1` ONLY near the 4 remaining faces
  `{x 0 = ±L/2}`, `{x 1 = +L/2}`, `{x 2 = +L/2}` — with **ZERO known collar** on BOTH reflected
  unmeasured faces `{x 1 = -L/2}` and `{x 2 = -L/2}` and their intersection edge!),
- equal weak `H¹(Q_L)` conormal DtN pairings on ONLY THE SINGLE FACE `{x 0 = +L/2}`
  (`HasEqualWeakH1SingleFaceWedgeDtN`, 83.3% of `∂Q_L` completely unmeasured!),
then `γ₁ x = γ₂ x` for EVERY `x ∈ closedBox3 L` (including right on both unmeasured no-collar
faces `{x 1 = -L/2}` and `{x 2 = -L/2}` and their intersection edge)! -/
theorem kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1
    {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hnd1₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₁ x (b3 1) = 0)
    (hnd2₁ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₁ x (b3 2) = 0)
    (hcol₁ : HasWedgeCollar L δ γ₁)
    (hnd1₂ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₂ x (b3 1) = 0)
    (hnd2₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₂ x (b3 2) = 0)
    (hcol₂ : HasWedgeCollar L δ γ₂)
    (hdtn : HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x := by
  have h4L : 0 < 4 * L := by positivity
  have hγ₁pos : ∀ x, 0 < γ₁ x := fun x => lt_of_lt_of_le hc_min (hbnd₁ x).1
  have hγ₂pos : ∀ x, 0 < γ₂ x := fun x => lt_of_lt_of_le hc_min (hbnd₂ x).1
  set γt₁ : R3 → ℝ := wedgeShiftedRefl L γ₁
  set γt₂ : R3 → ℝ := wedgeShiftedRefl L γ₂
  have hγt₁_cd : ContDiff ℝ 2 γt₁ := contDiff_wedgeShiftedRefl hγ₁ hnd1₁ hnd2₁
  have hγt₂_cd : ContDiff ℝ 2 γt₂ := contDiff_wedgeShiftedRefl hγ₂ hnd1₂ hnd2₂
  have hbndt₁ : ∀ y, c_min ≤ γt₁ y ∧ γt₁ y ≤ C_max := wedgeShiftedRefl_bounds hbnd₁
  have hbndt₂ : ∀ y, c_min ≤ γt₂ y ∧ γt₂ y ≤ C_max := wedgeShiftedRefl_bounds hbnd₂
  have hγt₁_pos : ∀ y, 0 < γt₁ y := fun y => lt_of_lt_of_le hc_min (hbndt₁ y).1
  have hγt₂_pos : ∀ y, 0 < γt₂ y := fun y => lt_of_lt_of_le hc_min (hbndt₂ y).1
  -- Parameter geometry on Q_{4L}: R_big = 3 L / 2, L' = 4 L + 1, m = 2 L + 1, a = 2 L + 2
  set R_big : ℝ := 3 * L / 2
  set L' : ℝ := 4 * L + 1
  set m : ℝ := 2 * L + 1
  set a : ℝ := 2 * L + 2
  have hR_big : 0 < R_big := by positivity
  have hRL_big : 2 * R_big < 4 * L := by dsimp only [R_big]; linarith
  have hLL' : 4 * L < L' := by dsimp only [L']; linarith
  have hmL' : L' / 2 < m := by dsimp only [L', m]; linarith
  have hm4L : (4 * L) / 2 < m := by dsimp only [m]; linarith
  have hm : 0 < m := by dsimp only [m]; linarith
  have hma : m < a := by dsimp only [m, a]; linarith
  -- Outside ball(0, R_big), at least one coordinate strictly exceeds its wedge-collar threshold!
  have hout_col : ∀ y : R3, R_big < ‖y‖ →
      L / 2 - δ < |y 0| ∨ L - δ < |y 1| ∨ L - δ < |y 2| := fun y hy => by
    by_contra hall; push Not at hall
    obtain ⟨h0, h1, h2⟩ := hall
    have hsq0 : y 0 ^ 2 < (L / 2) ^ 2 := by
      have hab : |y 0| < L / 2 := by linarith
      rw [← sq_abs]; nlinarith only [hab, abs_nonneg (y 0), hL]
    have hsq1 : y 1 ^ 2 < L ^ 2 := by
      have hab : |y 1| < L := by linarith
      rw [← sq_abs]; nlinarith only [hab, abs_nonneg (y 1), hL]
    have hsq2 : y 2 ^ 2 < L ^ 2 := by
      have hab : |y 2| < L := by linarith
      rw [← sq_abs]; nlinarith only [hab, abs_nonneg (y 2), hL]
    have hnsq : ‖y‖ ^ 2 < R_big ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp only [R_big]; linarith only [hsq0, hsq1, hsq2]
    nlinarith only [hnsq, hy, hR_big, norm_nonneg y]
  -- Apply gnomonic moment-Fourier injectivity to g = qt₁_R - qt₂_R
  let g : R3 → ℝ := fun y => liouvillePotentialR γt₁ y - liouvillePotentialR γt₂ y
  have hqR_cont : ∀ {γ : R3 → ℝ}, ContDiff ℝ 2 γ → (∀ x, 0 < γ x) →
      Continuous (liouvillePotentialR γ) := fun {γ} hγ hγp => by
    have h1 : ∀ x, liouvillePotentialR γ x = (liouvillePotentialReal γ x).re := fun x => by
      rw [liouvillePotentialReal_eq_ofReal_R hγ hγp x, Complex.ofReal_re]
    rw [funext h1]
    have hsc := contDiff_realCondSqrt hγ hγp
    have hl : Continuous (laplacian (realCondSqrt γ)) := by
      rw [funext (laplacian_eq_sum_dirDeriv2 e3 (realCondSqrt γ))]
      exact continuous_finsetSum_ksu _ fun j _ => continuous_dirDeriv2 e3 j hsc
    exact Complex.continuous_re.comp (hl.div hsc.continuous (realCondSqrt_ne_zero hγp))
  have hg_cont : Continuous g := (hqR_cont hγt₁_cd hγt₁_pos).sub (hqR_cont hγt₂_cd hγt₂_pos)
  have hg_supp : ∀ y : R3, R_big < ‖y‖ → g y = 0 := fun y hy => by
    have hcond := hout_col y hy
    have h1 : (g y : ℂ) = liouvillePotentialReal γt₁ y - liouvillePotentialReal γt₂ y := by
      dsimp only [g]
      rw [Complex.ofReal_sub, ← liouvillePotentialReal_eq_ofReal_R hγt₁_cd hγt₁_pos y,
        ← liouvillePotentialReal_eq_ofReal_R hγt₂_cd hγt₂_pos y]
    rw [liouvillePotentialReal_wedgeShiftedRefl_zero_of_collar hγ₁ hγ₁pos hnd1₁ hnd2₁ hcol₁ hcond,
      liouvillePotentialReal_wedgeShiftedRefl_zero_of_collar hγ₂ hγ₂pos hnd1₂ hnd2₂ hcol₂ hcond,
      sub_self] at h1
    exact Complex.ofReal_eq_zero.mp h1
  have hg_zero : ∀ y : R3, g y = 0 := by
    refine ksu_gnomonic_moment_fourier_injective hR_big hRL_big hm hm4L hma hg_cont hg_supp
      fun n c s ξ hcs => ?_
    have hm0 := wedge_single_face_moment_fourier_zero (ξ := ξ) n hL hδ hδL hLL' hm hmL' hma
      zero_lt_one hc_min hcs hγ₁ hγ₂ hbnd₁ hbnd₂ hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂ hdtn
    rw [← hm0]
    refine setIntegral_congr_fun (measurableSet_boxSetND e3 (4 * L)) fun y _ => ?_
    have h1 : (g y : ℂ) = liouvillePotentialReal γt₁ y - liouvillePotentialReal γt₂ y := by
      dsimp only [g]
      rw [Complex.ofReal_sub, ← liouvillePotentialReal_eq_ofReal_R hγt₁_cd hγt₁_pos y,
        ← liouvillePotentialReal_eq_ofReal_R hγt₂_cd hγt₂_pos y]
    rw [h1]
  have hq_eq : ∀ y ∈ boxSetND e3 (4 * L),
      liouvillePotentialReal γt₁ y = liouvillePotentialReal γt₂ y := fun y _ => by
    have h := hg_zero y; dsimp only [g] at h
    rw [liouvillePotentialReal_eq_ofReal_R hγt₁_cd hγt₁_pos y,
      liouvillePotentialReal_eq_ofReal_R hγt₂_cd hγt₂_pos y,
      show liouvillePotentialR γt₁ y = liouvillePotentialR γt₂ y by linarith]
  -- On ∂Q_{4L}, every point has ‖y‖ ≥ 2 L > R_big = 3 L / 2, hence γt₁ = 1 = γt₂!
  have hbdry : ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 (4 * L) →
      γt₁ (boxPoint e3 j ((4 * L) / 2) y) = γt₂ (boxPoint e3 j ((4 * L) / 2) y) ∧
      γt₁ (boxPoint e3 j (-(4 * L) / 2) y) = γt₂ (boxPoint e3 j (-(4 * L) / 2) y) := fun j y _ => by
    have hface : ∀ s : ℝ, |s| = 2 * L →
        γt₁ (boxPoint e3 j s y) = γt₂ (boxPoint e3 j s y) := fun s hs => by
      have hgt : R_big < ‖boxPoint e3 j s y‖ := by
        have hc := abs_real_inner_le_norm (e3 j) (boxPoint e3 j s y)
        rw [boxPoint_inner_same, hs, e3.orthonormal.1 j, one_mul] at hc
        dsimp only [R_big]; linarith
      have hcond := hout_col (boxPoint e3 j s y) hgt
      have hcond_le : L / 2 - δ ≤ |boxPoint e3 j s y 0| ∨
          L - δ ≤ |boxPoint e3 j s y 1| ∨ L - δ ≤ |boxPoint e3 j s y 2| := by
        rcases hcond with h | h | h
        · exact Or.inl h.le
        · exact Or.inr (Or.inl h.le)
        · exact Or.inr (Or.inr h.le)
      dsimp only [γt₁, γt₂]
      rw [wedgeShiftedRefl_eq_one_of_collar hcol₁ hcond_le,
        wedgeShiftedRefl_eq_one_of_collar hcol₂ hcond_le]
    exact ⟨hface ((4 * L) / 2) (by rw [abs_of_pos (by positivity)]; ring),
      hface (-(4 * L) / 2) (by rw [neg_div, abs_neg, abs_of_pos (by positivity)]; ring)⟩
  have hbox_eq := liouville_potential_to_cond_uniqueness_ND e3 h4L hc_min hc_le hγt₁_cd hγt₂_cd
    hγt₁_pos hγt₂_pos
    (fun y _ => ⟨(hbndt₁ y).1, (hbndt₁ y).2, (hbndt₂ y).1, (hbndt₂ y).2⟩) hbdry hq_eq
  -- Every x ∈ closedBox3 L maps STRICTLY inside boxSetND e3 (4 * L) under x ↦ x + wedgeShift L!
  intro x hx
  have hx1 : -L / 2 ≤ x 1 := by linarith [(abs_le.mp (mem_closedBox3_iff.mp hx 1)).1]
  have hx2 : -L / 2 ≤ x 2 := by linarith [(abs_le.mp (mem_closedBox3_iff.mp hx 2)).1]
  have hmem4 : x + wedgeShift L ∈ boxSetND e3 (4 * L) := by
    rw [mem_boxSetND_e3_iff]; intro k
    have hk := abs_le.mp (mem_closedBox3_iff.mp hx k)
    have hs0 : (x + wedgeShift L) 0 = x 0 := by simp [wedgeShift, mk3]
    have hs1 : (x + wedgeShift L) 1 = x 1 + L / 2 := by simp [wedgeShift, mk3]
    have hs2 : (x + wedgeShift L) 2 = x 2 + L / 2 := by simp [wedgeShift, mk3]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · rw [hs0]; constructor <;> linarith [hk.1, hk.2]
    · rw [hs1]; constructor <;> linarith [hk.1, hk.2]
    · rw [hs2]; constructor <;> linarith [hk.1, hk.2]
  have heq := hbox_eq (x + wedgeShift L) hmem4
  dsimp only [γt₁, γt₂] at heq
  rwa [wedgeShiftedRefl_add_shift hx1 hx2, wedgeShiftedRefl_add_shift hx1 hx2] at heq

end KenigSaloHybridUniqueness3D

/-! ## Section 5: Concrete Non-Vacuous Wedge-Peaked Witness & Grand Capstone -/

section WedgePeakedWitnessAndCapstone

/-- Concrete smooth `C²` conductivity peaked strictly on the unmeasured reflected edge
`{x 1 = -L/2, x 2 = -L/2}` (with ZERO known collar on `{x 1 = -L/2}` and `{x 2 = -L/2}`!),
satisfying `1 ≤ γ ≤ 1 + c`, `∂₁ γ = 0` on `{x 1 = -L/2}`, `∂₂ γ = 0` on `{x 2 = -L/2}`, and
`HasWedgeCollar L (L / 4)`. -/
def wedgePeakedCond (L c : ℝ) (x : R3) : ℝ :=
  1 + c * (isakovBump1D (L / 4) (x 0) * isakovBump1D (L / 2) (x 1 + L / 2) *
    isakovBump1D (L / 2) (x 2 + L / 2))

/-- Midpoint `(0, -L/2, -L/2)` of the unmeasured reflected edge `{x 1 = -L/2, x 2 = -L/2}`. -/
def wedgeEdgePoint (L : ℝ) : R3 := mkR3 0 (-L / 2) (-L / 2)

lemma wedgeEdgePoint_mem_closedBox3 {L : ℝ} (hL : 0 < L) :
    wedgeEdgePoint L ∈ closedBox3 L := by
  rw [mem_closedBox3_iff]; intro k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp [wedgeEdgePoint, mkR3_apply_0]; linarith
  · simp [wedgeEdgePoint, mkR3_apply_1, neg_div, abs_neg, abs_of_pos (half_pos hL)]
  · simp [wedgeEdgePoint, mkR3_apply_2, neg_div, abs_neg, abs_of_pos (half_pos hL)]

lemma contDiff_wedgePeakedCond {L c : ℝ} (hL : 0 < L) :
    ContDiff ℝ 2 (wedgePeakedCond L c) := by
  unfold wedgePeakedCond
  have hb4 := contDiff_isakovBump1D (by positivity : 0 < L / 4)
  have hb2 := contDiff_isakovBump1D (half_pos hL)
  have hp0 : ContDiff ℝ 2 (fun x : R3 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff
  have hp1 : ContDiff ℝ 2 (fun x : R3 => x 1 + L / 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.add contDiff_const
  have hp2 : ContDiff ℝ 2 (fun x : R3 => x 2 + L / 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.add contDiff_const
  exact contDiff_const.add
    (contDiff_const.mul (((hb4.comp hp0).mul (hb2.comp hp1)).mul (hb2.comp hp2)))

lemma wedgePeakedCond_bounds {L c : ℝ} (hL : 0 < L) (hc : 0 ≤ c) (x : R3) :
    1 ≤ wedgePeakedCond L c x ∧ wedgePeakedCond L c x ≤ 1 + c := by
  unfold wedgePeakedCond
  have b0 := isakovBump1D_bounds (by positivity : 0 < L / 4) (t := x 0)
  have b1 := isakovBump1D_bounds (half_pos hL) (t := x 1 + L / 2)
  have b2 := isakovBump1D_bounds (half_pos hL) (t := x 2 + L / 2)
  have h01_nn : 0 ≤ isakovBump1D (L / 4) (x 0) * isakovBump1D (L / 2) (x 1 + L / 2) :=
    mul_nonneg b0.1 b1.1
  have h01_le : isakovBump1D (L / 4) (x 0) * isakovBump1D (L / 2) (x 1 + L / 2) ≤ 1 := by
    nlinarith only [b0.1, b0.2, b1.1, b1.2]
  have hprod_nn : 0 ≤ isakovBump1D (L / 4) (x 0) * isakovBump1D (L / 2) (x 1 + L / 2) *
      isakovBump1D (L / 2) (x 2 + L / 2) := mul_nonneg h01_nn b2.1
  have hprod_le : isakovBump1D (L / 4) (x 0) * isakovBump1D (L / 2) (x 1 + L / 2) *
      isakovBump1D (L / 2) (x 2 + L / 2) ≤ 1 := by
    nlinarith only [h01_nn, h01_le, b2.1, b2.2]
  constructor <;> nlinarith only [hc, hprod_nn, hprod_le]

lemma wedgePeakedCond_normalDeriv1_zero {L c : ℝ} (hL : 0 < L) {x : R3} (hx : x 1 = -L / 2) :
    fderiv ℝ (wedgePeakedCond L c) x (b3 1) = 0 := by
  rw [fderiv_apply_eq_deriv_line (b3 1)
    (((contDiff_wedgePeakedCond hL).of_le (by norm_num)).differentiable one_ne_zero x)]
  have hline : (fun t : ℝ => wedgePeakedCond L c (x + t • b3 1)) =
      fun t : ℝ => 1 + (c * isakovBump1D (L / 4) (x 0) *
        isakovBump1D (L / 2) (x 2 + L / 2)) * isakovBump1D (L / 2) t := funext fun t => by
    unfold wedgePeakedCond
    have h0 : (x + t • b3 1) 0 = x 0 := by simp
    have h1 : (x + t • b3 1) 1 + L / 2 = t := by simp [hx]; ring
    have h2 : (x + t • b3 1) 2 = x 2 := by simp
    rw [h0, h1, h2]; ring
  rw [hline, deriv_const_add, deriv_const_mul_field, deriv_isakovBump1D_zero (half_pos hL),
    mul_zero]

lemma wedgePeakedCond_normalDeriv2_zero {L c : ℝ} (hL : 0 < L) {x : R3} (hx : x 2 = -L / 2) :
    fderiv ℝ (wedgePeakedCond L c) x (b3 2) = 0 := by
  rw [fderiv_apply_eq_deriv_line (b3 2)
    (((contDiff_wedgePeakedCond hL).of_le (by norm_num)).differentiable one_ne_zero x)]
  have hline : (fun t : ℝ => wedgePeakedCond L c (x + t • b3 2)) =
      fun t : ℝ => 1 + (c * isakovBump1D (L / 4) (x 0) *
        isakovBump1D (L / 2) (x 1 + L / 2)) * isakovBump1D (L / 2) t := funext fun t => by
    unfold wedgePeakedCond
    have h0 : (x + t • b3 2) 0 = x 0 := by simp
    have h1 : (x + t • b3 2) 1 = x 1 := by simp
    have h2 : (x + t • b3 2) 2 + L / 2 = t := by simp [hx]; ring
    rw [h0, h1, h2]; ring
  rw [hline, deriv_const_add, deriv_const_mul_field, deriv_isakovBump1D_zero (half_pos hL),
    mul_zero]

lemma wedgePeakedCond_hasWedgeCollar {L c : ℝ} (hL : 0 < L) :
    HasWedgeCollar L (L / 4) (wedgePeakedCond L c) := by
  intro x _ _ hcond
  unfold wedgePeakedCond
  rcases hcond with h0 | h1 | h2
  · rw [isakovBump1D_eq_zero_of_ge (by linarith : L / 4 ≤ |x 0|)]; ring
  · rw [isakovBump1D_eq_zero_of_ge (by rw [abs_of_nonneg (by linarith)]; linarith :
      L / 2 ≤ |x 1 + L / 2|)]; ring
  · rw [isakovBump1D_eq_zero_of_ge (by rw [abs_of_nonneg (by linarith)]; linarith :
      L / 2 ≤ |x 2 + L / 2|)]; ring

lemma wedgePeakedCond_edgePoint {L c : ℝ} (hL : 0 < L) :
    wedgePeakedCond L c (wedgeEdgePoint L) = 1 + c := by
  unfold wedgePeakedCond wedgeEdgePoint
  rw [mkR3_apply_0, mkR3_apply_1, mkR3_apply_2, neg_div, neg_add_cancel,
    isakovBump1D_zero (by positivity : 0 < L / 4), isakovBump1D_zero (half_pos hL)]
  ring

/-- **Non-Vacuity Witness for Hybrid Single-Face No-Collar 3D Calderón (`AH77`):**
On `Q_3` (`L = 3`, `δ = 3/4 < 3/2`, `c_min = 1`, `C_max = 2`), `γ = wedgePeakedCond 3 1` is `C²`,
satisfies `1 ≤ γ ≤ 2`, `∂₁ γ = 0` on `{x 1 = -3/2}`, `∂₂ γ = 0` on `{x 2 = -3/2}`,
`HasWedgeCollar 3 (3 / 4) γ`, equals `2 ≠ 1` RIGHT ON the unmeasured reflected edge
`wedgeEdgePoint 3 = (0, -3/2, -3/2) ∈ closedBox3 3` (strictly outside ANY interior-ball collar
of `AH70`!), satisfies `HasEqualWeakH1SingleFaceWedgeDtN`, AND its weak `H¹(Q_3)` Dirichlet
problem is
uniquely solvable even on the cube corner trace `cornerSqTrace 3` (which admits NO globally `C²`
solution!). -/
theorem kenig_salo_hybrid_single_face_no_collar_3D_witness :
    let γ := wedgePeakedCond 3 1
    ContDiff ℝ 2 γ ∧
    (∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
    (∀ x : R3, x 1 = -(3 : ℝ) / 2 → fderiv ℝ γ x (b3 1) = 0) ∧
    (∀ x : R3, x 2 = -(3 : ℝ) / 2 → fderiv ℝ γ x (b3 2) = 0) ∧
    HasWedgeCollar 3 ((3 : ℝ) / 4) γ ∧
    wedgeEdgePoint 3 ∈ closedBox3 3 ∧
    γ (wedgeEdgePoint 3) = 2 ∧
    (∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2),
      HasEqualWeakH1SingleFaceWedgeDtN (by norm_num : (0 : ℝ) < 3) zero_lt_one
        hγ.continuous hγ.continuous hbnd hbnd ∧
      ∃! u : H1Box3 3,
        u - embH1 3 (by norm_num : (0 : ℝ) < 3) (cornerSqTrace 3)
          ((contDiff_cornerSqTrace 3).of_le (by simp)) ∈ H10Box3 3 (by norm_num) ∧
        ∀ e ∈ H10Box3 3 (by norm_num), h1AnisoBilin 3 (isoMat3 γ) u e = 0) := by
  have h3 : (0 : ℝ) < 3 := by norm_num
  have hcd : ContDiff ℝ 2 (wedgePeakedCond 3 1) := contDiff_wedgePeakedCond h3
  have hbnd : ∀ x : R3, (1 : ℝ) ≤ wedgePeakedCond 3 1 x ∧ wedgePeakedCond 3 1 x ≤ 2 := fun x => by
    have h := wedgePeakedCond_bounds h3 zero_le_one x
    exact ⟨h.1, by linarith [h.2]⟩
  have hnd1 : ∀ x : R3, x 1 = -(3 : ℝ) / 2 → fderiv ℝ (wedgePeakedCond 3 1) x (b3 1) = 0 :=
    fun _ hx => wedgePeakedCond_normalDeriv1_zero h3 hx
  have hnd2 : ∀ x : R3, x 2 = -(3 : ℝ) / 2 → fderiv ℝ (wedgePeakedCond 3 1) x (b3 2) = 0 :=
    fun _ hx => wedgePeakedCond_normalDeriv2_zero h3 hx
  have hcol : HasWedgeCollar 3 ((3 : ℝ) / 4) (wedgePeakedCond 3 1) :=
    wedgePeakedCond_hasWedgeCollar h3
  have hmem : wedgeEdgePoint 3 ∈ closedBox3 3 := wedgeEdgePoint_mem_closedBox3 h3
  have hval : wedgePeakedCond 3 1 (wedgeEdgePoint 3) = 2 := by
    rw [wedgePeakedCond_edgePoint h3]; norm_num
  have hcorner := exists_unique_weakAnisoDirichletLift h3 zero_lt_one
    (continuous_isoMat3 hcd.continuous) (isAnisoElliptic_isoMat3 hbnd)
    (embH1 3 h3 (cornerSqTrace 3) ((contDiff_cornerSqTrace 3).of_le (by simp)))
  exact ⟨hcd, hbnd, hnd1, hnd2, hcol, hmem, hval, hcd, hbnd, fun _ _ _ _ _ _ _ => rfl, hcorner⟩

/-- **AH77 Grand Capstone — Kenig–Salo (2013) Hybrid Single-Face No-Collar 3D Calderón:**
Bundles the entire self-contained unconditional hybrid single-face (`1/6`-boundary) 3D Calderón
uniqueness stack with **ZERO known collar** on two adjacent flat unmeasured faces `{x 1 = -L/2}`
and `{x 2 = -L/2}` (and their common edge):
1. Shifted-pole 3-opposite-face logarithmic Carleman estimate with ZERO boundary terms on the two
   reflected faces (`wedge_carleman_estimate_3D_complex`),
2. Non-vanishing phase-difference gradients for all 3 nontrivial `ℤ/2 × ℤ/2` reflections
   (`wedge_phase_grad_pos_S1`, `_S2`, `_S12`) and general 3D non-stationary-phase cancellation
   (`oscillatory_integral_tendsto_zero_of_nonstat_phase`),
3. Unconditional single-face (`1/6`-boundary) 3D Calderón uniqueness in weak `H¹(Q_L)` with ZERO
   known collar on `{x 1 = -L/2}` and `{x 2 = -L/2}`, recovering `γ₁ x = γ₂ x` for EVERY
   `x ∈ closedBox3 L` including right on both unmeasured reflected faces and their intersection edge
   (`kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1`),
4. Non-constant `C²` witness peaked at `γ(0, -3/2, -3/2) = 2 ≠ 1` on the unmeasured reflected edge
   with corner-trace `H¹(Q_3)` Dirichlet solvability proving non-vacuity and strict separation from
   `AH70` (`kenig_salo_hybrid_single_face_no_collar_3D_witness`). -/
theorem kenig_salo_hybrid_single_face_no_collar_3D_capstone :
    (∀ {L a m c₀ M_q R_max τ : ℝ},
      0 < L → (hm : 0 < m) → L / 2 < m → (hma : m < a) → 0 < c₀ → 0 < τ → 0 < R_max →
      (∀ x ∈ closedBox3 L, ksuR hm hma (x + wedgeShift L) ≤ R_max) →
      (∀ x ∈ closedBox3 L,
        (1 / 2 : ℝ) ≤ -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ∧
        -ksuPhiDeriv hm hma (-1) (c₀ / τ) (x + wedgeShift L) ≤ 3 / 2) →
      4 * M_q ^ 2 * R_max ^ 4 ≤ c₀ * τ ^ 2 →
      ∀ {q : R3 → ℂ}, Continuous q → (∀ x ∈ boxSetND e3 L, ‖q x‖ ≤ M_q) →
      ∀ {u : R3 → ℂ}, ContDiff ℝ 2 u → VanishesOnBoxBdry3D L u →
      (c₀ / 2) * τ ^ 2 * (∫ x in boxSetND e3 L,
          Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (x + wedgeShift L)) *
            ‖u x‖ ^ 2 / ksuR hm hma (x + wedgeShift L) ^ 2) +
        L * τ * threeOppositeFacesWeightedSq hm hma L (-1) (c₀ / τ) τ u ≤
        2 * (∫ x in boxSetND e3 L,
          ksuR hm hma (x + wedgeShift L) ^ 2 *
            Real.exp (2 * τ * ksuPhi hm hma (-1) (c₀ / τ) (x + wedgeShift L)) *
            ‖-laplacian u x + q x * u x‖ ^ 2) +
        3 * (a - L / 2) * τ * wedgeMeasuredFrontFaceWeightedSq hm hma L (-1) (c₀ / τ) τ u) ∧
    (∀ {L δ c_min C_max : ℝ} (hL : 0 < L), 0 < δ → δ < L / 2 →
      (hc_min : 0 < c_min) → c_min ≤ C_max →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
      (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
      (∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₁ x (b3 1) = 0) →
      (∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₁ x (b3 2) = 0) →
      HasWedgeCollar L δ γ₁ →
      (∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ₂ x (b3 1) = 0) →
      (∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ₂ x (b3 2) = 0) →
      HasWedgeCollar L δ γ₂ →
      HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂ →
      ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x) ∧
    (let γ := wedgePeakedCond 3 1;
      ContDiff ℝ 2 γ ∧
      (∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
      (∀ x : R3, x 1 = -(3 : ℝ) / 2 → fderiv ℝ γ x (b3 1) = 0) ∧
      (∀ x : R3, x 2 = -(3 : ℝ) / 2 → fderiv ℝ γ x (b3 2) = 0) ∧
      HasWedgeCollar 3 ((3 : ℝ) / 4) γ ∧
      wedgeEdgePoint 3 ∈ closedBox3 3 ∧
      γ (wedgeEdgePoint 3) = 2 ∧
      ∃ (hγ : ContDiff ℝ 2 γ) (hbnd : ∀ x : R3, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2),
        HasEqualWeakH1SingleFaceWedgeDtN (by norm_num : (0 : ℝ) < 3) zero_lt_one
          hγ.continuous hγ.continuous hbnd hbnd ∧
        ∃! u : H1Box3 3,
          u - embH1 3 (by norm_num : (0 : ℝ) < 3) (cornerSqTrace 3)
            ((contDiff_cornerSqTrace 3).of_le (by simp)) ∈ H10Box3 3 (by norm_num) ∧
          ∀ e ∈ H10Box3 3 (by norm_num), h1AnisoBilin 3 (isoMat3 γ) u e = 0) :=
  ⟨fun {_ _ _ _ _ _ _} hL hm hmL hma hc₀ hτ hRmax hR hφ hτq {_} hq hqbd {_} hu hbdry =>
    wedge_carleman_estimate_3D_complex hL hm hmL hma hc₀ hτ hRmax hR hφ hτq hq hqbd hu hbdry,
   fun {_ _ _ _} hL hδ hδL hc_min hc_le {_ _} hγ₁ hγ₂ hb1 hb2 hn11 hn21 hc1 hn12 hn22 hc2 hdtn =>
    kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1 hL hδ hδL hc_min hc_le hγ₁ hγ₂ hb1 hb2
      hn11 hn21 hc1 hn12 hn22 hc2 hdtn,
   kenig_salo_hybrid_single_face_no_collar_3D_witness⟩

end WedgePeakedWitnessAndCapstone

end MathlibExt.Analysis.Scattering.KenigSaloHybridWedgeData3D
