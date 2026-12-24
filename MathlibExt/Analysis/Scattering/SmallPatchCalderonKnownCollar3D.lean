/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
public import MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

/-!
# Small-Patch Local-Data 3D Calderón Uniqueness with Known Collar (`AH65` Module B)

This file closes **Rung `AH65`**: upgrading **double-local same-patch** weak `H¹(Q_L)`
Dirichlet-to-Neumann (DtN) equality on an arbitrarily small open rectangle
`P = {L/2} × (a₁, b₁) × (a₂, b₂)` of a single face of `∂Q_L` to **full-boundary** weak
`H¹(Q_L)` DtN equality whenever two uniformly elliptic symmetric **measurable `L∞` anisotropic**
conductivity tensors `A₁, A₂` agree a.e. with the constant identity collar `1` outside
`closedBall 0 R` (`0 ≤ R`, `2 R < L`).

## Architecture

1. **Section 1 — Local-Patch Boundary Predicate & Double-Local Weak `H¹` DtN Equality:**
   - `VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ`: pure boundary predicate requiring `φ` to vanish
     on the 5 other faces of `∂Q_L` and outside `(a₁, b₁) × (a₂, b₂)` on `{x 0 = L/2}`.
   - `HasEqualWeakH1LocalPatchMeasurableDtN` and `HasEqualWeakH1LocalPatchDtN`: equality of
     `⟨Λ_{A₁} g, h⟩ = ⟨Λ_{A₂} g, h⟩` ONLY for traces `g, h ∈ C²(ℝ³)` BOTH vanishing on `∂Q_L \ P`.

2. **Section 2 — Collar Energy Identity & Six-Face Sine-Series Propagation:**
   - For fixed `g ∈ C²(ℝ³)`, `w = u₁ - u₂ ∈ H¹₀(Q_L)` is weakly harmonic on the collar
     `Q_L \ closedBall 0 R`.
   - On the front slab `{x ∈ Q_L | R < x 0}`, `front_slab_vanish_of_patch_normal_zero` forces
     `w = 0` a.e. from the small-patch normal derivative vanishing alone.
   - Using the cube symmetries `faceIso j σ` and `pullbackH1Face` together with
     `front_slab_vanish_of_subbox_zero`, vanishing propagates first to the four lateral slabs
     `{x ∈ Q_L | R < ±x 1}`, `{x ∈ Q_L | R < ±x 2}` (each overlapping the front slab in a nonempty
     open sub-box), and finally to the back slab `{x ∈ Q_L | R < -x 0}` (overlapping `{R < x 1}`).
   - A smooth interior cutoff `ψ_int` (`= 1` on `[-(R + R_mid)/2, (R + R_mid)/2]³`, `= 0` outside
     `(-R_mid, R_mid)³`) splits any `h ∈ C²(ℝ³)` into `h_collar = (1 - ψ_int) * h` (same boundary
     trace as `h`, identically zero near `closedBall 0 R`), and `h10_green_laplacian_free_test`
     gives `⟨Λ_{A₁} g, h⟩ - ⟨Λ_{A₂} g, h⟩ = -∫_{Q_L} w · Δ(h_collar) dx = 0`.
   - Applying this one-sided upgrade twice via `weakAnisoDtNPairingMeas_symm` upgrades double-local
     same-patch data `P × P` to full-boundary `HasEqualWeakH1MeasurableAnisoDtN`!

3. **Section 3 — Blockbuster Uniqueness Corollaries & Capstone:**
   - `local_patch_c1_calderon_uniqueness_3D_H1`: arbitrary `C¹(ℝ³)` isotropic conductivities
     (zero `C^{1,α}`, zero `C²`, zero smallness) uniquely determined from ANY small open patch
     `P × P` via `haberman_tataru_c1_calderon_3D_H1`.
   - `local_patch_measurable_aniso_monotone_ge_3D_H1` and `..._le_3D_H1`: arbitrary discontinuous
     `L∞` uniformly elliptic anisotropic tensors `A ⪰ 1` or `A ⪯ 1` with known collar uniquely
     determined from ANY small open patch `P × P` via `AH64`.
   - `small_patch_calderon_known_collar_3D_capstone`: bundles all results with the
     `C¹ \ ⋃ C^{1,α}` separation witness and `corner_trace_dirichlet_solvable` non-vacuity.

## Attribution & Honest Scope

This formalizes the Ammari–Uhlmann (2004) / Kenig–Sjöstrand–Uhlmann (2007) local-data
known-collar unique-continuation reduction on the 3D cube `Q_L`, combined with Haberman–Tataru
(2013) `C¹` uniqueness (`AH60`) and measurable `L∞` anisotropic monotone uniqueness (`AH64`).
The known-collar hypothesis (`A_k = 1` a.e. outside `closedBall 0 R`, `2 R < L`) is explicit in
every theorem; arbitrary-open-subset partial data without a known collar remains a major open
problem in 3D.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.LipschitzCalderon3DHabermanTataru

/-! ## Section 1: Local-Patch Boundary Predicate & Double-Local Weak `H¹` DtN Equality -/

section PatchDefinitions

/-- Pure boundary support predicate on `∂Q_L`: `φ : ℝ³ → ℝ` vanishes on the back face
`{x 0 = -L/2}`, on all four lateral faces `{x 1 = ±L/2}`, `{x 2 = ±L/2}`, and on the front face
`{x 0 = L/2}` outside the open patch `(a₁, b₁) × (a₂, b₂)`. -/
def VanishesOutsidePatch3D (L a₁ b₁ a₂ b₂ : ℝ) (φ : R3 → ℝ) : Prop :=
  ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    φ (boxPoint b3 i (-L / 2) y) = 0 ∧
    ((i = 0 → (y 0 ≤ a₁ ∨ b₁ ≤ y 0 ∨ y 1 ≤ a₂ ∨ b₂ ≤ y 1)) →
      φ (boxPoint b3 i (L / 2) y) = 0)

/-- Any function satisfying `VanishesBoxBdryR L φ` trivially satisfies `VanishesOutsidePatch3D`. -/
theorem vanishesOutsidePatch3D_of_vanishesBoxBdryR {L a₁ b₁ a₂ b₂ : ℝ} {φ : R3 → ℝ}
    (h : VanishesBoxBdryR L φ) : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ :=
  fun i y hy => ⟨(h i y hy).2, fun _ => (h i y hy).1⟩

/-- Every separable front-patch test `φ(x) = χ(x 0) * η₁(x 1) * η₂(x 2)` vanishing for
`x 0 ≤ R_cut` (`-L/2 ≤ R_cut`), `x 1 ∉ (a₁, b₁)`, and `x 2 ∉ (a₂, b₂)` satisfies
`VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ`. -/
theorem vanishesOutsidePatch3D_separable {L R_cut a₁ b₁ a₂ b₂ : ℝ}
    (hR_lo : -L / 2 ≤ R_cut) (ha₁ : -L / 2 ≤ a₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (hb₂ : b₂ ≤ L / 2)
    {χ η₁ η₂ : ℝ → ℝ}
    (hχ0 : ∀ t, t ≤ R_cut → χ t = 0)
    (hη₁0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0)
    (hη₂0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) :
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2)) := by
  intro i y hy
  have hcoord : ∀ (r : ℝ), boxPoint b3 i r y i = r := fun r => by
    have h := boxPoint_inner_same b3 i r y
    rwa [show ⟪b3 i, boxPoint b3 i r y⟫ = boxPoint b3 i r y i by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  have hsucc : ∀ (r : ℝ) (a : Fin 2), boxPoint b3 i r y (i.succAbove a) = y a := fun r a => by
    have h := boxPoint_inner_succAbove b3 i r y a
    rwa [show ⟪b3 (i.succAbove a), boxPoint b3 i r y⟫ = boxPoint b3 i r y (i.succAbove a) by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  fin_cases i
  · constructor
    · have hc : boxPoint b3 0 (-L / 2) y 0 = -L / 2 := hcoord (-L / 2)
      change χ (boxPoint b3 0 (-L / 2) y 0) * _ * _ = 0
      rw [hc, hχ0 (-L / 2) hR_lo, zero_mul, zero_mul]
    · intro hout
      have hout0 := hout rfl
      have h1 : boxPoint b3 0 (L / 2) y 1 = y 0 := hsucc (L / 2) 0
      have h2 : boxPoint b3 0 (L / 2) y 2 = y 1 := hsucc (L / 2) 1
      change χ _ * η₁ (boxPoint b3 0 (L / 2) y 1) * η₂ (boxPoint b3 0 (L / 2) y 2) = 0
      rw [h1, h2]
      rcases hout0 with hle1 | hge1 | hle2 | hge2
      · rw [hη₁0 (y 0) (Or.inl hle1), mul_zero, zero_mul]
      · rw [hη₁0 (y 0) (Or.inr hge1), mul_zero, zero_mul]
      · rw [hη₂0 (y 1) (Or.inl hle2), mul_zero]
      · rw [hη₂0 (y 1) (Or.inr hge2), mul_zero]
  · constructor
    · have hc : boxPoint b3 1 (-L / 2) y 1 = -L / 2 := hcoord (-L / 2)
      change _ * η₁ (boxPoint b3 1 (-L / 2) y 1) * _ = 0
      rw [hc, hη₁0 (-L / 2) (Or.inl ha₁), mul_zero, zero_mul]
    · intro _
      have hc : boxPoint b3 1 (L / 2) y 1 = L / 2 := hcoord (L / 2)
      change _ * η₁ (boxPoint b3 1 (L / 2) y 1) * _ = 0
      rw [hc, hη₁0 (L / 2) (Or.inr hb₁), mul_zero, zero_mul]
  · constructor
    · have hc : boxPoint b3 2 (-L / 2) y 2 = -L / 2 := hcoord (-L / 2)
      change _ * _ * η₂ (boxPoint b3 2 (-L / 2) y 2) = 0
      rw [hc, hη₂0 (-L / 2) (Or.inl ha₂), mul_zero]
    · intro _
      have hc : boxPoint b3 2 (L / 2) y 2 = L / 2 := hcoord (L / 2)
      change _ * _ * η₂ (boxPoint b3 2 (L / 2) y 2) = 0
      rw [hc, hη₂0 (L / 2) (Or.inr hb₂), mul_zero]

/-- **Double-Local Same-Patch Weak `H¹` Measurable Anisotropic DtN Equality:**
two measurable `L∞` uniformly elliptic anisotropic tensors `A₁, A₂` have identical weak `H¹(Q_L)`
conormal DtN pairings `⟨Λ_{A₁} g, h⟩ = ⟨Λ_{A₂} g, h⟩` on the arbitrarily small front-face open
patch `P = {L/2} × (a₁, b₁) × (a₂, b₂)` whenever BOTH `g` and `h` belong to `C²(ℝ³)` and vanish
on `∂Q_L \ P`. -/
def HasEqualWeakH1LocalPatchMeasurableDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (a₁ b₁ a₂ b₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ h →
    weakAnisoDtNPairingMeas hL hc_min hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairingMeas hL hc_min hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- **Double-Local Same-Patch Weak `H¹` Continuous Anisotropic DtN Equality:**
counterpart of `HasEqualWeakH1LocalPatchMeasurableDtN` phrased directly in terms of the
continuous-tensor `weakAnisoDtNPairing` from `BoxSobolevH1DtN3D`. -/
def HasEqualWeakH1LocalPatchDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (a₁ b₁ a₂ b₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
    VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ h →
    weakAnisoDtNPairing hL hc_min hA₁_cont hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min hA₂_cont hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- Exact equivalence between the measurable and continuous double-local same-patch DtN predicates
for continuous anisotropic tensors. -/
theorem hasEqualWeakH1LocalPatchMeasurableDtN_iff_continuous {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) (a₁ b₁ a₂ b₂ : ℝ) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) :
    HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂
        (isMeasurableAnisoElliptic_of_continuous hA₁_cont hE₁)
        (isMeasurableAnisoElliptic_of_continuous hA₂_cont hE₂) ↔
      HasEqualWeakH1LocalPatchDtN hL hc_min a₁ b₁ a₂ b₂ hA₁_cont hA₂_cont hE₁ hE₂ := by
  constructor <;> intro H g h hg hh hgP hhP
  · have h1 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₁_cont hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    have h2 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₂_cont hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    rw [← h1, ← h2]
    exact H g h hg hh hgP hhP
  · have h1 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₁_cont hE₁
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    have h2 := weakAnisoDtNPairingMeas_eq_continuous hL hc_min hA₂_cont hE₂
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
    rw [h1, h2]
    exact H g h hg hh hgP hhP

end PatchDefinitions

/-! ## Section 2: Collar Energy Identity, Six-Face Propagation & Smooth Cutoff Upgrade -/

section CollarUpgrade

/-- Any coordinate hyperplane `{x : R3 | x k = c}` has `μBox3 L`-measure zero. -/
theorem ae_coord_ne_μBox3 {L : ℝ} (k : Fin 3) (c : ℝ) :
    ∀ᵐ x ∂(μBox3 L), x k ≠ c := by
  have hvol : volume {x : R3 | x k = c} = 0 := by
    have hfm : MeasurableSet {x : R3 | x k = c} :=
      (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).measurableSet
    have hpre : boxCoordEquiv b3 ⁻¹' {x : R3 | x k = c} =
        Set.univ.pi (fun m : Fin 3 => if m = k then {c} else Set.univ) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
      have hk : (boxCoordEquiv b3 v) k = v k := by
        have h := boxCoordEquiv_inner b3 v k
        rwa [show ⟪b3 k, boxCoordEquiv b3 v⟫ = (boxCoordEquiv b3 v) k by
          simp [b3, EuclideanSpace.inner_single_left]] at h
      rw [hk]
      constructor
      · intro h m; by_cases hmk : m = k <;> simp [hmk, h]
      · intro h; simpa using h k
    rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hfm.nullMeasurableSet, hpre,
      volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have hnull : (μBox3 L) {x : R3 | x k = c} = 0 := by
    refine le_antisymm ?_ bot_le
    calc (μBox3 L) {x : R3 | x k = c} ≤ volume {x : R3 | x k = c} := Measure.restrict_le_self _
      _ = 0 := hvol
  rw [ae_iff]
  simpa using hnull

/-- If `φ : R3 → ℝ` vanishes on the closed half-space `{x | s * x j ≤ R₀}` (`s = 1 ∨ s = -1`),
then `gradVec φ x = 0` for `μBox3 L`-a.e. `x` in `{x | s * x j ≤ R₀}`. -/
theorem ae_gradVec_zero_of_zero_halfspace {L R₀ s : ℝ} (hs : s = 1 ∨ s = -1) (j : Fin 3)
    {φ : R3 → ℝ} (hzero : ∀ x : R3, s * x j ≤ R₀ → φ x = 0) :
    ∀ᵐ x ∂(μBox3 L), s * x j ≤ R₀ → gradVec φ x = 0 := by
  have hne : ∀ᵐ x ∂(μBox3 L), x j ≠ s * R₀ := ae_coord_ne_μBox3 j (s * R₀)
  filter_upwards [hne] with x hxj hle
  have hlt : s * x j < R₀ := by
    refine lt_of_le_of_ne hle fun heq => hxj ?_
    rcases hs with rfl | rfl <;> linarith
  have hopen : IsOpen {z : R3 | s * z j < R₀} :=
    isOpen_lt (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous) continuous_const
  have hev : φ =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hlt) fun z hz => hzero z (le_of_lt hz)
  have hfd : fderiv ℝ φ x = 0 := by
    rw [hev.fderiv_eq]; simp
  funext m
  unfold gradVec
  rw [hfd]
  simp

/-- If `A = 1` a.e. outside `closedBall 0 R` and `gradVec φ = 0` a.e. on `closedBall 0 R`,
then `h1AnisoBilin L A u (embH1 φ) = h1AnisoBilin L 1 u (embH1 φ)`. -/
theorem h1AnisoBilin_eq_id_of_collar {L R : ℝ} (hL : 0 < L)
    {A : AnisoMatR 3}
    (hA_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A x = 1)
    (u : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hgrad0 : ∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec φ x = 0) :
    h1AnisoBilin L A u (embH1 L hL φ hφ) =
      h1AnisoBilin L (fun _ => 1) u (embH1 L hL φ hφ) := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  have hcoe := (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp
  filter_upwards [hA_collar, hgrad0, hcoe] with x hAx hgx hcx
  have hvec : (fun j : Fin 3 =>
      ((embH1 L hL φ hφ).1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = gradVec φ x := by
    funext j
    change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).toLp (jet4 φ) x) j.succ = _
    rw [hcx]; simp [jet4]
  rw [hvec]
  by_cases hmem : x ∈ Metric.closedBall (0 : R3) R
  · rw [hgx hmem, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [hAx hmem]

/-- The constant identity tensor `fun _ => 1` is `IsMeasurableAnisoElliptic L 1 1`. -/
theorem isMeasurableAnisoElliptic_id {L : ℝ} :
    IsMeasurableAnisoElliptic L 1 1 (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
  isMeasurableAnisoElliptic_const Matrix.isSymm_one fun v => by
    rw [Matrix.one_mulVec, one_mul]
    have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
      unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsq]
    exact ⟨le_rfl, le_rfl⟩

/-- **One-Sided Collar Upgrade & Six-Face Vanishing (`AH65` Core Theorem):**
fix `g ∈ C²(ℝ³)` and two measurable `L∞` uniformly elliptic symmetric anisotropic tensors `A₁, A₂`
both equal to `1` a.e. outside `closedBall 0 R` (`0 ≤ R`, `2 R < L`).
If `⟨Λ_{A₁} g, φ⟩ = ⟨Λ_{A₂} g, φ⟩` for every `φ ∈ C²(ℝ³)` vanishing outside the single-face open
patch `P = {L/2} × (a₁, b₁) × (a₂, b₂)`, then:
1. The difference of weak lifts `w = u₁ - u₂ ∈ H¹₀(Q_L)` vanishes a.e. on ALL SIX exterior slabs
   `{x ∈ Q_L | R < |x j|}` (`j ∈ Fin 3`), AND
2. `⟨Λ_{A₁} g, h⟩ = ⟨Λ_{A₂} g, h⟩` holds for **EVERY** `h ∈ C²(ℝ³)` (arbitrary full-boundary
   test trace!). -/
theorem weakAnisoDtNPairingMeas_eq_all_right_of_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hpatch_eq : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num)))) :
    ∀ (h : R3 → ℝ) (hh : ContDiff ℝ 2 h),
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  let eg : H1Box3 L := embH1 L hL g hg1
  let u₁ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₁ eg
  let u₂ : H1Box3 L := weakAnisoDirichletLiftMeas hL hc_min hE₂ eg
  let w : H1Box3 L := u₁ - u₂
  have hw_H10 : w ∈ H10Box3 L hL := by
    have h1_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₁ eg
    have h2_mem := weakAnisoDirichletLiftMeas_sub_mem hL hc_min hE₂ eg
    have hsub := (H10Box3 L hL).sub_mem h1_mem h2_mem
    have heq : (u₁ - eg) - (u₂ - eg) = w := by dsimp only [w]; abel
    rwa [heq] at hsub
  have hR_lo : -L / 2 ≤ R := by linarith
  have hR_hi : R < L / 2 := by linarith
  have hEid := isMeasurableAnisoElliptic_id (L := L)
  -- Helper: if `gradVec φ = 0` a.e. on `closedBall 0 R`, then
  -- `h1AnisoBilin 1 w (embH1 φ) = Λ_{A₁}(g, φ) - Λ_{A₂}(g, φ)`.
  have hbilin_diff : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ),
      (∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ hφ) =
        weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL φ hφ) -
          weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL φ hφ) := fun φ hφ hgr => by
    have hsub := h1AnisoBilin_sub_left_meas hL zero_lt_one hEid u₁ u₂ (embH1 L hL φ hφ)
    have h1e := h1AnisoBilin_eq_id_of_collar hL hA₁_collar u₁ hφ hgr
    have h2e := h1AnisoBilin_eq_id_of_collar hL hA₂_collar u₂ hφ hgr
    rw [hsub, ← h1e, ← h2e]
    rfl
  -- Helper: for any half-space `{s * x j ≤ R}` (`s = ±1`), any `φ ∈ C²` vanishing on `∂Q_L` and
  -- on `{s * x j ≤ R}` gives `h1AnisoBilin 1 w (embH1 φ) = 0`.
  have hharm_half : ∀ (j : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x j ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun j s hs φ hφ hbdry hzero => by
      have hgr : ∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec φ x = 0 := by
        filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) hs j hzero] with x hx hball
        refine hx ?_
        have hnorm : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hball
        have hxj : |x j| ≤ R := le_trans (PiLp.norm_apply_le x j) hnorm
        rcases hs with rfl | rfl
        · linarith [(abs_le.mp hxj).2]
        · linarith [(abs_le.mp hxj).1]
      rw [hbilin_diff φ (hφ.of_le (by norm_num)) hgr]
      have hmem : embH1 L hL φ (hφ.of_le (by norm_num)) ∈ H10Box3 L hL :=
        embH1_mem_H10Box3 hL hφ hbdry
      have hz1 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg
          (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₁ eg _ hmem
      have hz2 : weakAnisoDtNPairingMeas hL hc_min hE₂ eg
          (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
        weakAnisoDirichletLiftMeas_harmonic hL hc_min hE₂ eg _ hmem
      rw [hz1, hz2, sub_self]
  -- Step 1: Front slab `{x ∈ Q_L | R < x 0}` via `front_slab_vanish_of_patch_normal_zero`!
  have hvan_front : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    refine front_slab_vanish_of_patch_normal_zero hL hR_lo hR_hi ha₁ h1 hb₁ ha₂ h2 hb₂ hw_H10
      (fun φ hφ hbdry hzero => hharm_half 0 1 (Or.inl rfl) φ hφ hbdry
        (fun x hx => hzero x (by linarith)))
      (fun χ η₁ η₂ hχ hη₁ hη₂ hχ0 hη₁0 hη₂0 => ?_)
    let φ : R3 → ℝ := fun x => χ (x 0) * η₁ (x 1) * η₂ (x 2)
    have hφ2 : ContDiff ℝ 2 φ :=
      ((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hRmid_ge : R ≤ (R + L / 2) / 2 := by linarith
    have hφ_half : ∀ x : R3, (1 : ℝ) * x 0 ≤ R → φ x = 0 := fun x hx => by
      dsimp only [φ]
      rw [hχ0 (x 0) (by linarith), zero_mul, zero_mul]
    have hgr : ∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec φ x = 0 := by
      filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) (Or.inl rfl) 0 hφ_half]
        with x hx hball
      refine hx ?_
      have hnorm : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hball
      have hx0 : |x 0| ≤ R := le_trans (PiLp.norm_apply_le x 0) hnorm
      linarith [(abs_le.mp hx0).2]
    have hφ_patch : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ :=
      vanishesOutsidePatch3D_separable (by linarith) ha₁ hb₁ ha₂ hb₂ hχ0 hη₁0 hη₂0
    rw [hbilin_diff φ (hφ2.of_le (by norm_num)) hgr,
      hpatch_eq φ hφ2 hφ_patch, sub_self]
  -- Step 2: Generic face-propagation helper using `pullbackH1Face` +
  -- `front_slab_vanish_of_subbox_zero`!
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  have hface_harm : ∀ (j : Fin 3) (σ : Bool) (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, x 0 ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j σ w)
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := fun j σ φ hφ hbdry hzero => by
    rw [(pullbackH1Face_props hL j σ hw_H10).2.2 φ (hφ.of_le (by norm_num))]
    let ψ : R3 → ℝ := φ ∘ (faceIso j σ).symm
    have hψ2 : ContDiff ℝ 2 ψ :=
      hφ.comp (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have hψ_bdry : VanishesBoxBdryR L ψ :=
      vanishesBoxBdryR_comp_faceIso_symm hL j σ hφ.continuous hbdry
    let s : ℝ := if !σ then -1 else 1
    have hs : s = 1 ∨ s = -1 := by dsimp only [s]; split_ifs <;> simp
    have hψ_zero : ∀ y : R3, s * y j ≤ R → ψ y = 0 := fun y hy => by
      dsimp only [ψ]
      refine hzero ((faceIso j σ).symm y) ?_
      rw [faceIso_symm_apply]
      simpa [s, Equiv.swap_apply_left] using hy
    exact hharm_half j s hs ψ hψ2 hψ_bdry hψ_zero
  -- Helper: pull `w0 = 0` a.e. on `S_target` back to `pullbackH1Face j σ w = 0` a.e. on `Bbox`,
  -- then push forward `pullbackH1Face j σ w = 0` a.e. on `S_front` back to `w0 = 0` a.e. on
  -- `{x ∈ Q_L | R < sgn(σ) * x j}`!
  have hprop_face : ∀ (j : Fin 3) (σ : Bool)
      (a₁' b₁' a₂' b₂' : ℝ)
      (_ha₁' : -L / 2 ≤ a₁') (_h1' : a₁' < b₁') (_hb₁' : b₁' ≤ L / 2)
      (_ha₂' : -L / 2 ≤ a₂') (_h2' : a₂' < b₂') (_hb₂' : b₂' ≤ L / 2)
      (S_src : Set R3) (_hS_meas : MeasurableSet S_src)
      (_hS_sub : S_src ⊆ boxSetND b3 L)
      (_hvan_src : ∀ᵐ x ∂(volume.restrict S_src), (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0)
      (_hmap_sub : ∀ x : R3, x 0 ∈ Set.Ioo R₁ (L / 2) → x 1 ∈ Set.Ioo a₁' b₁' →
        x 2 ∈ Set.Ioo a₂' b₂' → faceIso j σ x ∈ S_src),
      ∀ᵐ x ∂(volume.restrict
          (boxSetND b3 L ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j})),
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 :=
    fun j σ a₁' b₁' a₂' b₂' ha₁' h1' hb₁' ha₂' h2' hb₂' S_src hS_meas hS_sub hvan_src hmap_sub => by
      let T := faceIso j σ
      let w' := pullbackH1Face hL j σ w
      let Bbox : Set R3 :=
        {x : R3 | x 0 ∈ Set.Ioo R₁ (L / 2) ∧ x 1 ∈ Set.Ioo a₁' b₁' ∧ x 2 ∈ Set.Ioo a₂' b₂'}
      have hBbox_sub : Bbox ⊆ boxSetND b3 L := fun x hx k => by
        rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]]
        fin_cases k
        · exact ⟨lt_of_le_of_lt (by dsimp only [R₁]; linarith) hx.1.1, hx.1.2.le⟩
        · exact ⟨lt_of_le_of_lt ha₁' hx.2.1.1, le_trans hx.2.1.2.le hb₁'⟩
        · exact ⟨lt_of_le_of_lt ha₂' hx.2.2.1, le_trans hx.2.2.2.le hb₂'⟩
      have hBbox_pre : Bbox ⊆ T ⁻¹' S_src := fun x hx => hmap_sub x hx.1 hx.2.1 hx.2.2
      have hmp_vol : MeasurePreserving T volume volume := T.measurePreserving
      have hvol_B : ∀ᵐ x ∂(volume.restrict Bbox),
          (w'.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hval_B := ae_mono (Measure.restrict_mono hBbox_sub le_rfl)
          (pullbackH1Face_props hL j σ hw_H10).2.1
        have hzero_comp : ∀ᵐ x ∂(volume.restrict (T ⁻¹' S_src)),
            (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
          have hmp_res : MeasurePreserving T
              (volume.restrict (T ⁻¹' S_src)) (volume.restrict S_src) :=
            hmp_vol.restrict_preimage hS_meas
          exact hmp_res.quasiMeasurePreserving.ae_eq_comp hvan_src
        have hzero_B := ae_mono (Measure.restrict_mono hBbox_pre le_rfl) hzero_comp
        filter_upwards [hval_B, hzero_B] with x hv hz
        rw [hv, hz]
      have hw'_front := front_slab_vanish_of_subbox_zero hL hR_lo hR_hi le_rfl hR₁_lt le_rfl
        ha₁' h1' hb₁' ha₂' h2' hb₂' (pullbackH1Face_props hL j σ hw_H10).1
        (hface_harm j σ) hvol_B
      -- Pull back from `S_front` via `T.symm` (maps `S_face` to `S_front`).
      let S_front : Set R3 := boxSetND b3 L ∩ {x : R3 | R < x 0}
      let S_face : Set R3 :=
        boxSetND b3 L ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j}
      let openBox : Set R3 := {x : R3 | ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2}
      have hSfront_meas : MeasurableSet S_front :=
        (measurableSet_boxSetND b3 L).inter
          (isOpen_lt continuous_const
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
      have hmp_symm : MeasurePreserving T.symm volume volume := T.symm.measurePreserving
      have hSf_sub : S_front ⊆ boxSetND b3 L := Set.inter_subset_left
      have hw'_eq : ∀ᵐ x ∂(volume.restrict S_front),
          (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hv := ae_mono (Measure.restrict_mono hSf_sub le_rfl)
          (pullbackH1Face_props hL j σ hw_H10).2.1
        filter_upwards [hv, hw'_front] with x h1x h2x
        rw [← h1x, h2x]
      have hsymm_ae : ∀ᵐ y ∂(volume.restrict (T.symm ⁻¹' S_front)),
          (w.1 y : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
        have hmp_res := hmp_symm.restrict_preimage hSfront_meas
        filter_upwards [hmp_res.quasiMeasurePreserving.ae_eq_comp hw'_eq] with y hy
        simpa [T.apply_symm_apply] using hy
      -- `S_face \ (T.symm ⁻¹' S_front)` lies inside the measure-zero boundary `boxSetND \ openBox`!
      have hopen_sub : openBox ∩ {x : R3 | R < (if !σ then (-1 : ℝ) else 1) * x j} ⊆
          T.symm ⁻¹' S_front := by
        intro y ⟨hyo, hyr⟩
        refine ⟨fun k => ?_, ?_⟩
        · rw [show ⟪b3 k, T.symm y⟫ = T.symm y k by simp [b3, EuclideanSpace.inner_single_left],
            faceIso_symm_apply]
          have hpk := hyo (Equiv.swap 0 j k)
          split_ifs <;> exact ⟨by linarith [hpk.1, hpk.2], by linarith [hpk.1, hpk.2]⟩
        · change R < T.symm y 0
          rw [faceIso_symm_apply]
          simpa [Equiv.swap_apply_left] using hyr
      have hdiff_null : volume (S_face \ (T.symm ⁻¹' S_front)) = 0 := by
        have hsub_bdry : S_face \ (T.symm ⁻¹' S_front) ⊆
            ⋃ k : Fin 3, {x : R3 | x k = L / 2} := by
          intro y ⟨hyf, hyn⟩
          by_cases hyo : y ∈ openBox
          · exact absurd (hopen_sub ⟨hyo, hyf.2⟩) hyn
          · simp only [openBox, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hyo
            obtain ⟨k, hk⟩ := hyo
            refine Set.mem_iUnion.mpr ⟨k, ?_⟩
            have hbk := hyf.1 k
            rw [show ⟪b3 k, y⟫ = y k by simp [b3, EuclideanSpace.inner_single_left]] at hbk
            rcases hk with hle | hge
            · exfalso; linarith [hbk.1]
            · exact le_antisymm hbk.2 hge
        refine measure_mono_null hsub_bdry (measure_iUnion_null fun k => ?_)
        have hfm : MeasurableSet {x : R3 | x k = L / 2} :=
          (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).measurableSet
        have hpre : boxCoordEquiv b3 ⁻¹' {x : R3 | x k = L / 2} =
            Set.univ.pi (fun m : Fin 3 => if m = k then {L / 2} else Set.univ) := by
          ext v; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
          have hvk : (boxCoordEquiv b3 v) k = v k := by
            have h := boxCoordEquiv_inner b3 v k
            rwa [show ⟪b3 k, boxCoordEquiv b3 v⟫ = (boxCoordEquiv b3 v) k by
              simp [b3, EuclideanSpace.inner_single_left]] at h
          rw [hvk]
          constructor
          · intro h m; by_cases hmk : m = k <;> simp [hmk, h]
          · intro h; simpa using h k
        rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hfm.nullMeasurableSet, hpre,
          volume_pi_pi]
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
      have hSface_meas : MeasurableSet S_face :=
        (measurableSet_boxSetND b3 L).inter
          (isOpen_lt continuous_const
            (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)).measurableSet
      have hle_meas : volume.restrict S_face ≤ volume.restrict (T.symm ⁻¹' S_front) := by
        intro s
        have hsub : s ∩ S_face ⊆ (s ∩ (T.symm ⁻¹' S_front)) ∪ (S_face \ (T.symm ⁻¹' S_front)) := by
          intro x ⟨hxs, hxf⟩
          by_cases hxp : x ∈ T.symm ⁻¹' S_front
          · exact Or.inl ⟨hxs, hxp⟩
          · exact Or.inr ⟨hxf, hxp⟩
        rw [Measure.restrict_apply' hSface_meas,
          Measure.restrict_apply' (T.symm.continuous.measurable hSfront_meas)]
        calc volume (s ∩ S_face)
            ≤ volume ((s ∩ (T.symm ⁻¹' S_front)) ∪ (S_face \ (T.symm ⁻¹' S_front))) :=
              measure_mono hsub
          _ ≤ volume (s ∩ (T.symm ⁻¹' S_front)) + volume (S_face \ (T.symm ⁻¹' S_front)) :=
              measure_union_le _ _
          _ = volume (s ∩ (T.symm ⁻¹' S_front)) := by rw [hdiff_null, add_zero]
      exact ae_mono hle_meas hsymm_ae
  -- Step 3: Propagate to all 4 lateral slabs from the front slab, then to the back slab from
  -- the `+x₁` slab!
  have hface_box : ∀ (j : Fin 3) (σ : Bool) (x : R3),
      (∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2) → faceIso j σ x ∈ boxSetND b3 L :=
    fun j σ x hx k => by
      rw [show ⟪b3 k, faceIso j σ x⟫ = faceIso j σ x k by
        simp [b3, EuclideanSpace.inner_single_left], faceIso_apply]
      have hp := hx (Equiv.swap 0 j k)
      split_ifs <;> exact ⟨by linarith [hp.1, hp.2], by linarith [hp.1, hp.2]⟩
  have hopen_of_coords : ∀ (x : R3), (-L / 2 < x 0 ∧ x 0 < L / 2) →
      (-L / 2 < x 1 ∧ x 1 < L / 2) → (-L / 2 < x 2 ∧ x 2 < L / 2) →
      ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2 := fun x h0 h1' h2' k => by
    fin_cases k
    · exact h0
    · exact h1'
    · exact h2'
  have hSfront_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 0}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hvan_1_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 1})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 1 true R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 1 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 1 true x 0; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  have hvan_1_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 1})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 1 false R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 1 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 1 false x 0; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  have hvan_2_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 2})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 2 true (-L / 2) (L / 2) R (L / 2) le_rfl (by linarith) le_rfl hR_lo hR_hi
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 2 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            hx1 ⟨by linarith [hx2.1], hx2.2⟩),
          by change R < faceIso 2 true x 0; rw [faceIso_apply]; simp [hx2.1]⟩)
    simpa using h
  have hvan_2_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 2})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 2 false (-L / 2) (L / 2) R (L / 2) le_rfl (by linarith) le_rfl hR_lo hR_hi
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 2 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            hx1 ⟨by linarith [hx2.1], hx2.2⟩),
          by change R < faceIso 2 false x 0; rw [faceIso_apply]; simp [hx2.1]⟩)
    simpa using h
  have hS1pos_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 1}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet
  have hvan_0_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 0 false R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 1}) hS1pos_meas Set.inter_subset_left hvan_1_pos
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 0 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 0 false x 1; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  -- Combine all 6 slabs: `w0 = 0` a.e. on the ENTIRE collar `{x ∈ Q_L | ∃ k, R < |x k|}`!
  have hvan_collar : ∀ᵐ x ∂(μBox3 L),
      (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2) →
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have to_imp : ∀ {S : Set R3}, MeasurableSet S →
        (∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ S)), (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) →
        ∀ᵐ x ∂(μBox3 L), x ∈ S → (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
      intro S hS hvan
      have heq : volume.restrict (boxSetND b3 L ∩ S) = (μBox3 L).restrict S := by
        rw [Set.inter_comm]; exact (Measure.restrict_restrict hS).symm
      rw [heq, ae_restrict_iff' hS] at hvan
      exact hvan
    have h0p := to_imp (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet hvan_front
    have h0n := to_imp (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.neg)).measurableSet hvan_0_neg
    have h1p := to_imp (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet hvan_1_pos
    have h1n := to_imp (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.neg)).measurableSet hvan_1_neg
    have h2p := to_imp (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet hvan_2_pos
    have h2n := to_imp (isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.neg)).measurableSet hvan_2_neg
    filter_upwards [h0p, h0n, h1p, h1n, h2p, h2n] with x f0p f0n f1p f1n f2p f2n hor
    rcases hor with h | h | h | h | h | h
    · exact f0p h
    · exact f0n h
    · exact f1p h
    · exact f1n h
    · exact f2p h
    · exact f2n h
  -- Step 4: Smooth interior cutoff `ψ_int` (`= 1` on `[-R', R']³`, `= 0` outside `(-R₁, R₁)³`)
  -- + `h10_green_laplacian_free_test` proves `Λ_{A₁}(g, h) = Λ_{A₂}(g, h)` for ALL `h ∈ C²(ℝ³)`!
  intro h hh
  let R' : ℝ := (R + R₁) / 2
  have hR'_pos : 0 < R' := by dsimp only [R', R₁]; linarith
  have hR'_lt : R' < R₁ := by dsimp only [R', R₁]; linarith
  let B : ContDiffBump (0 : ℝ) := ⟨R', R₁, hR'_pos, hR'_lt⟩
  let ψ_int : R3 → ℝ := fun x => B (x 0) * B (x 1) * B (x 2)
  have hψ_c2 : ContDiff ℝ 2 ψ_int :=
    (((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      ((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      ((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  let h_col : R3 → ℝ := fun x => (1 - ψ_int x) * h x
  have hhcol_c2 : ContDiff ℝ 2 h_col := (contDiff_const.sub hψ_c2).mul hh
  have hhcol_c1 : ContDiff ℝ 1 h_col := hhcol_c2.of_le (by norm_num)
  have hdiff_c2 : ContDiff ℝ 2 (fun x => h x - h_col x) := hh.sub hhcol_c2
  have hdiff_bdry : VanishesBoxBdryR L (fun x => h x - h_col x) := fun m y hy => by
    have hzero_pt : ∀ (r : ℝ), (r = L / 2 ∨ r = -L / 2) →
        ψ_int (boxPoint b3 m r y) = 0 := fun r hr => by
      have hm : boxPoint b3 m r y m = r := by
        have h' := boxPoint_inner_same b3 m r y
        rwa [show ⟪b3 m, boxPoint b3 m r y⟫ = boxPoint b3 m r y m by
          simp [b3, EuclideanSpace.inner_single_left]] at h'
      have hBm : B (boxPoint b3 m r y m) = 0 := by
        refine B.zero_of_le_dist ?_
        rw [hm, Real.dist_eq, sub_zero]
        dsimp only [B]
        rcases hr with rfl | rfl
        · rw [abs_of_pos (by linarith)]; exact hR₁_lt.le
        · rw [abs_of_neg (by linarith)]; linarith
      dsimp only [ψ_int]
      fin_cases m
      · have h0 : B (boxPoint b3 0 r y 0) = 0 := hBm
        change B (boxPoint b3 0 r y 0) * _ * _ = 0
        rw [h0, zero_mul, zero_mul]
      · have h1 : B (boxPoint b3 1 r y 1) = 0 := hBm
        change _ * B (boxPoint b3 1 r y 1) * _ = 0
        rw [h1, mul_zero, zero_mul]
      · have h2 : B (boxPoint b3 2 r y 2) = 0 := hBm
        change _ * _ * B (boxPoint b3 2 r y 2) = 0
        rw [h2, mul_zero]
    constructor
    · dsimp only [h_col]; rw [hzero_pt (L / 2) (Or.inl rfl)]; ring
    · dsimp only [h_col]; rw [hzero_pt (-L / 2) (Or.inr rfl)]; ring
  have htrace_mem : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 ∈
      H10Box3 L hL := by
    have heq : embH1 L hL h (hh.of_le (by norm_num)) - embH1 L hL h_col hhcol_c1 =
        embH1 L hL (fun x => h x - h_col x) (hdiff_c2.of_le (by norm_num)) := by
      rw [← embH1_sub hL (hh.of_le (by norm_num)) hhcol_c1]; rfl
    rw [heq]
    exact embH1_mem_H10Box3 hL hdiff_c2 hdiff_bdry
  have hcongr1 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₁
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  have hcongr2 := weakAnisoDtNPairingMeas_congr_trace hL hc_min hE₂
    (by simp : eg - eg ∈ H10Box3 L hL) htrace_mem
  rw [hcongr1, hcongr2]
  -- On the open cube `(-R', R')³ ⊇ closedBall 0 R`, `h_col = 0` identically, hence its gradient
  -- and Laplacian vanish everywhere on `(-R', R')³`!
  let openCube : Set R3 := {x : R3 | ∀ k : Fin 3, |x k| < R'}
  have hcube_open : IsOpen openCube := by
    have heq : openCube = ⋂ k : Fin 3, {x : R3 | |x k| < R'} := by ext x; simp [openCube]
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.abs) continuous_const
  have hhcol_cube : ∀ x ∈ openCube, h_col x = 0 := fun x hx => by
    have hBk : ∀ k : Fin 3, B (x k) = 1 := fun k => B.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (hx k).le)
    dsimp only [h_col, ψ_int]
    rw [hBk 0, hBk 1, hBk 2]; ring
  have hgrad_cube : ∀ x ∈ openCube, gradVec h_col x = 0 := fun x hx => by
    have hev : h_col =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hcube_open.mem_nhds hx) hhcol_cube
    have hfd : fderiv ℝ h_col x = 0 := by rw [hev.fderiv_eq]; simp
    funext m; unfold gradVec; rw [hfd]; simp
  have hlap_cube : ∀ x ∈ openCube,
      ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hev : (fun z => gradVec h_col z j) =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hcube_open.mem_nhds hx) fun z hz => by
        dsimp only; rw [hgrad_cube z hz]; rfl
    have hfd : fderiv ℝ (fun z => gradVec h_col z j) x = 0 := by rw [hev.fderiv_eq]; simp
    change fderiv ℝ (fun z => gradVec h_col z j) x (EuclideanSpace.single j (1 : ℝ)) = 0
    rw [hfd]; simp
  have hball_sub_cube : Metric.closedBall (0 : R3) R ⊆ openCube := fun x hx k => by
    have hnorm : ‖x‖ ≤ R := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hxk : |x k| ≤ R := le_trans (PiLp.norm_apply_le x k) hnorm
    dsimp only [R', R₁]; linarith
  have hgrad_ball : ∀ᵐ x ∂(μBox3 L), x ∈ Metric.closedBall (0 : R3) R → gradVec h_col x = 0 :=
    Eventually.of_forall fun x hx => hgrad_cube x (hball_sub_cube hx)
  have hdiff0 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL h_col hhcol_c1) -
      weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL h_col hhcol_c1) = 0 := by
    rw [← hbilin_diff h_col hhcol_c1 hgrad_ball,
      h10_green_laplacian_free_test hL hw_H10 hhcol_c2]
    suffices hint0 : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 by
      rw [hint0, neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hvan_collar] with x hx
    simp only [Pi.zero_apply]
    by_cases hxc : x ∈ openCube
    · rw [hlap_cube x hxc, mul_zero]
    · simp only [openCube, Set.mem_ofPred_eq, not_forall, not_lt] at hxc
      obtain ⟨k, hk⟩ := hxc
      have hR_lt_R' : R < R' := by dsimp only [R', R₁]; linarith
      have habs : R < |x k| := lt_of_lt_of_le hR_lt_R' hk
      have hor : R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < -x 1 ∨ R < x 2 ∨ R < -x 2 := by
        fin_cases k <;> rcases lt_or_ge (x _) 0 with hn | hp
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inl habs)
        · rw [abs_of_nonneg hp] at habs; exact Or.inl habs
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inr (Or.inr (Or.inl habs)))
        · rw [abs_of_nonneg hp] at habs; exact Or.inr (Or.inr (Or.inl habs))
        · rw [abs_of_neg hn] at habs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr habs))))
        · rw [abs_of_nonneg hp] at habs; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl habs))))
      rw [hx hor, zero_mul]
  exact sub_eq_zero.mp hdiff0

/-- **Double-Local Same-Patch → Full-Boundary Weak `H¹` Measurable Anisotropic DtN Upgrade
(`AH65` Main Reduction Theorem):**
for ANY two measurable `L∞` uniformly elliptic symmetric anisotropic tensors `A₁, A₂` agreeing
a.e. with `1` outside `closedBall 0 R` (`0 ≤ R`, `2 R < L`), equality of the double-local
same-patch weak `H¹(Q_L)` DtN pairings on an arbitrarily small open rectangle
`P = {L/2} × (a₁, b₁) × (a₂, b₂)` of one face forces **full-boundary** weak `H¹(Q_L)` DtN
equality `HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂`! -/
theorem hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hlocal : HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ := by
  -- Pass 1: upgrade the right slot from `P` to ALL `h ∈ C²(ℝ³)` for every `g` supported on `P`.
  have hpass1 : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ g →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) :=
    fun g h hg hh hgP =>
      weakAnisoDtNPairingMeas_eq_all_right_of_patch_known_collar hL hR hRL hc_min
        ha₁ h1 hb₁ ha₂ h2 hb₂ hE₁ hE₂ hA₁_collar hA₂_collar hg
        (fun φ hφ hφP => hlocal g φ hg hφ hgP hφP) h hh
  -- Pass 2: by symmetry of `weakAnisoDtNPairingMeas`, for ANY fixed `g ∈ C²(ℝ³)`, the right slot
  -- agrees on `P`, hence upgrades to ALL `h ∈ C²(ℝ³)`!
  intro g h hg hh
  refine weakAnisoDtNPairingMeas_eq_all_right_of_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hE₁ hE₂ hA₁_collar hA₂_collar hg (fun φ hφ hφP => ?_) h hh
  rw [weakAnisoDtNPairingMeas_symm hL hc_min hE₁, weakAnisoDtNPairingMeas_symm hL hc_min hE₂]
  exact hpass1 φ g hφ hg hφP

/-- Continuous-tensor counterpart of `hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar`:
upgrades `HasEqualWeakH1LocalPatchDtN` to full-boundary `HasEqualWeakH1AnisoDtN`. -/
theorem hasEqualWeakH1AnisoDtN_of_local_patch_known_collar
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hA₁_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hlocal : HasEqualWeakH1LocalPatchDtN hL hc_min a₁ b₁ a₂ b₂ hA₁_cont hA₂_cont hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ := by
  rw [← hasEqualWeakH1MeasurableAnisoDtN_iff_continuous hL hc_min hA₁_cont hA₂_cont hE₁ hE₂]
  exact hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂
    (isMeasurableAnisoElliptic_of_continuous hA₁_cont hE₁)
    (isMeasurableAnisoElliptic_of_continuous hA₂_cont hE₂)
    (Eventually.of_forall hA₁_collar) (Eventually.of_forall hA₂_collar)
    ((hasEqualWeakH1LocalPatchMeasurableDtN_iff_continuous hL hc_min a₁ b₁ a₂ b₂
      hA₁_cont hA₂_cont hE₁ hE₂).mpr hlocal)

end CollarUpgrade

/-! ## Section 3: Unconditional Small-Patch 3D Calderón Uniqueness Theorems & Capstone -/

section Applications

/-- **Unconditional Small-Patch 3D `C¹` Calderón Uniqueness with Known Collar (`AH65` + `AH60`):**
for ANY two `ContDiff ℝ 1` isotropic conductivities `γ₁, γ₂ : ℝ³ → ℝ` bounded in `[c_min, C_max]`
with `tsupport (γ_k - 1) ⊆ closedBall 0 R` (`0 ≤ R`, `2 R < L`) — requiring **ZERO second
derivatives**, **ZERO Hölder gradient modulus `α > 0`**, and **ZERO smallness restriction** —
equality of the double-local same-patch weak `H¹(Q_L)` DtN maps on ANY arbitrarily small open
rectangle `P = {L/2} × (a₁, b₁) × (a₂, b₂)` of one face forces **`γ₁ = γ₂` globally**! -/
theorem local_patch_c1_calderon_uniqueness_3D_H1
    {R L c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hlocal : HasEqualWeakH1LocalPatchDtN hL hc_min a₁ b₁ a₂ b₂
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ := by
  have hcol₁ : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → isoMat3 γ₁ x = 1 := fun x hx => by
    have hnot : x ∉ tsupport (fun z => γ₁ z - 1) := fun hm => hx (hsupp₁ hm)
    have h0 : γ₁ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₁ z - 1) hnot
    have h1x : γ₁ x = 1 := sub_eq_zero.mp h0
    simp [isoMat3, h1x]
  have hcol₂ : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → isoMat3 γ₂ x = 1 := fun x hx => by
    have hnot : x ∉ tsupport (fun z => γ₂ z - 1) := fun hm => hx (hsupp₂ hm)
    have h0 : γ₂ x - 1 = 0 := image_eq_zero_of_notMem_tsupport (f := fun z => γ₂ z - 1) hnot
    have h1x : γ₂ x = 1 := sub_eq_zero.mp h0
    simp [isoMat3, h1x]
  have hfull := hasEqualWeakH1AnisoDtN_of_local_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂
    (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
    (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) hcol₁ hcol₂ hlocal
  exact haberman_tataru_c1_calderon_3D_H1 hL hR hRL hc_min hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hfull

/-- **Unconditional Small-Patch 3D Measurable `L∞` Anisotropic Monotone Calderón Uniqueness
(`A₂ ⪰ 1` with Known Collar, `AH65` + `AH64`):**
for ANY measurable `L∞` uniformly elliptic symmetric anisotropic tensor `A₂` equal to `1` a.e.
outside `closedBall 0 R` (`0 ≤ R`, `2 R < L`) with `A₂(x) ⪰ 1` a.e. on `Q_L` (ZERO continuity or
differentiability!), equality of the double-local same-patch weak `H¹(Q_L)` DtN map with the
identity background `1` on ANY small open patch `P = {L/2} × (a₁, b₁) × (a₂, b₂)` forces
**`A₂ =ᵐ[μBox3 L] fun _ => 1`**! -/
theorem local_patch_measurable_aniso_monotone_ge_3D_H1
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    (hlocal : HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂
      (isMeasurableAnisoElliptic_const Matrix.isSymm_one (fun v => by
        rw [Matrix.one_mulVec]
        have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
          unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsq]
        have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        exact ⟨by nlinarith, by nlinarith⟩)) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤
        dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ∧
      dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤
        C_max * (∑ i : Fin 3, v i ^ 2) := fun v => by
    rw [Matrix.one_mulVec]
    have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
      unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsq]
    have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  have hfull := hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ (isMeasurableAnisoElliptic_const Matrix.isSymm_one hM_ell) hE₂
    (Eventually.of_forall fun _ _ => rfl) hA₂_collar hlocal
  exact measurable_aniso_calderon_monotone_ge_const_bg_3D_H1 hL hc_min Matrix.isSymm_one
    hM_ell hE₂ hmono hfull

/-- **Unconditional Small-Patch 3D Measurable `L∞` Anisotropic Monotone Calderón Uniqueness
(`A₂ ⪯ 1` with Known Collar, `AH65` + `AH64`):**
downward-monotone counterpart of `local_patch_measurable_aniso_monotone_ge_3D_H1`. -/
theorem local_patch_measurable_aniso_monotone_le_3D_H1
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((A₂ x).mulVec v) ≤ dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v))
    (hlocal : HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂
      (isMeasurableAnisoElliptic_const Matrix.isSymm_one (fun v => by
        rw [Matrix.one_mulVec]
        have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
          unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsq]
        have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        exact ⟨by nlinarith, by nlinarith⟩)) hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have hM_ell : ∀ v : Fin 3 → ℝ,
      c_min * (∑ i : Fin 3, v i ^ 2) ≤
        dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ∧
      dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤
        C_max * (∑ i : Fin 3, v i ^ 2) := fun v => by
    rw [Matrix.one_mulVec]
    have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
      unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsq]
    have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    exact ⟨by nlinarith, by nlinarith⟩
  have hfull := hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ (isMeasurableAnisoElliptic_const Matrix.isSymm_one hM_ell) hE₂
    (Eventually.of_forall fun _ _ => rfl) hA₂_collar hlocal
  exact measurable_aniso_calderon_monotone_le_const_bg_3D_H1 hL hc_min Matrix.isSymm_one
    hM_ell hE₂ hmono hfull

/-- **Master Capstone (`AH65` — Small-Patch Local-Data 3D Calderón Uniqueness with Known Collar):**
combines:
1. Double-local same-patch → full-boundary weak `H¹(Q_L)` DtN upgrade for arbitrary measurable
   `L∞` uniformly elliptic anisotropic tensors with known identity collar;
2. Arbitrary `C¹(ℝ³)` 3D isotropic Calderón uniqueness from ANY small single-face open patch
   `P × P` (zero `C^{1,α}`, zero `C²`, zero smallness);
3. Discontinuous `L∞` anisotropic monotone (`A ⪰ 1`) 3D Calderón uniqueness from ANY small patch;
4. Strict `C¹ \ ⋃_{α>0} C^{1,α}` separation (`haberman_tataru_c1_strict_separation_witness_3D`);
5. Non-vacuity witness (`corner_trace_dirichlet_solvable`) confirming the weak `H¹` framework
   admits corner-incompatible smooth traces (`cornerSqTrace`). -/
theorem small_patch_calderon_known_collar_3D_capstone :
    (∀ {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (_hR : 0 ≤ R) (_hRL : 2 * R < L)
      (hc_min : 0 < c_min),
      -L / 2 ≤ a₁ → a₁ < b₁ → b₁ ≤ L / 2 →
      -L / 2 ≤ a₂ → a₂ < b₂ → b₂ ≤ L / 2 →
      ∀ {A₁ A₂ : AnisoMatR 3}
        (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
        (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
        (∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1) →
        (∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1) →
        HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ hE₁ hE₂ →
        HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) ∧
    (∀ {R L c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (_hR : 0 ≤ R) (_hRL : 2 * R < L)
      (hc_min : 0 < c_min),
      -L / 2 ≤ a₁ → a₁ < b₁ → b₁ ≤ L / 2 →
      -L / 2 ≤ a₂ → a₂ < b₂ → b₂ ≤ L / 2 →
      ∀ {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂),
        tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R →
        tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R →
        ∀ (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
          (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max),
          HasEqualWeakH1LocalPatchDtN hL hc_min a₁ b₁ a₂ b₂
            (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
            (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂) →
          γ₁ = γ₂) ∧
    (∀ {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (_hR : 0 ≤ R) (_hRL : 2 * R < L)
      (hc_min : 0 < c_min) (_hc_le : c_min ≤ 1) (_hC_ge : 1 ≤ C_max),
      -L / 2 ≤ a₁ → a₁ < b₁ → b₁ ≤ L / 2 →
      -L / 2 ≤ a₂ → a₂ < b₂ → b₂ ≤ L / 2 →
      ∀ {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂),
        (∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1) →
        (∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
          dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤
            dotProduct v ((A₂ x).mulVec v)) →
        HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂
          (isMeasurableAnisoElliptic_const Matrix.isSymm_one (fun v => by
            rw [Matrix.one_mulVec]
            have hsq : dotProduct v v = ∑ i : Fin 3, v i ^ 2 := by
              unfold dotProduct; refine Finset.sum_congr rfl fun i _ => by ring
            rw [hsq]
            have hnn : 0 ≤ ∑ i : Fin 3, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
            exact ⟨by nlinarith, by nlinarith⟩)) hE₂ →
        A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
    (∃ γ : R3 → ℝ, ContDiff ℝ 1 γ ∧
      tsupport (fun x => γ x - 1) ⊆ Metric.closedBall (0 : R3) 1 ∧
      (∀ x : R3, (1 / 2 : ℝ) ≤ γ x ∧ γ x ≤ 3 / 2) ∧
      ∀ α : ℝ, 0 < α → ¬∃ L₁ : ℝ, ∀ x y : R3,
        ‖fderiv ℝ γ x - fderiv ℝ γ y‖ ≤ L₁ * ‖x - y‖ ^ α) ∧
    (∀ {L c_min C_max : ℝ} (hL : 0 < L) (_hc_min : 0 < c_min) {A : AnisoMatR 3}
      (_hA_cont : ∀ i j : Fin 3, Continuous (fun x => A x i j))
      (_hE : IsAnisoElliptic c_min C_max A),
      ∃! u : H1Box3 L,
        u - embH1 L hL (cornerSqTrace L) ((contDiff_cornerSqTrace L).of_le (by norm_num)) ∈
          H10Box3 L hL ∧
        ∀ v ∈ H10Box3 L hL, h1AnisoBilin L A u v = 0) := by
  refine ⟨?_, ?_, ?_, haberman_tataru_c1_strict_separation_witness_3D, ?_⟩
  · intro L R c_min C_max a₁ b₁ a₂ b₂ hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂
      A₁ A₂ hE₁ hE₂ hcol₁ hcol₂ hloc
    exact hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar hL hR hRL hc_min
      ha₁ h1 hb₁ ha₂ h2 hb₂ hE₁ hE₂ hcol₁ hcol₂ hloc
  · intro R L c_min C_max a₁ b₁ a₂ b₂ hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂
      γ₁ γ₂ hγ₁ hγ₂ hs₁ hs₂ hb₁' hb₂' hloc
    exact local_patch_c1_calderon_uniqueness_3D_H1 hL hR hRL hc_min
      ha₁ h1 hb₁ ha₂ h2 hb₂ hγ₁ hγ₂ hs₁ hs₂ hb₁' hb₂' hloc
  · intro L R c_min C_max a₁ b₁ a₂ b₂ hL hR hRL hc_min hc_le hC_ge ha₁ h1 hb₁ ha₂ h2 hb₂
      A₂ hE₂ hcol₂ hmono hloc
    exact local_patch_measurable_aniso_monotone_ge_3D_H1 hL hR hRL hc_min hc_le hC_ge
      ha₁ h1 hb₁ ha₂ h2 hb₂ hE₂ hcol₂ hmono hloc
  · intro L c_min C_max hL hc_min A hA_cont hE
    exact corner_trace_dirichlet_solvable hL hc_min hA_cont hE

end Applications

end MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
