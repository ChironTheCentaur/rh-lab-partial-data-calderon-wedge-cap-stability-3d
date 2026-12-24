/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D

/-!
# Arbitrary Open Patch / Tiny Disc Single-Face 3D Calderón with Known Collar (`AH88`)

Let `Q_L = (-L/2, L/2]³` and let `U ⊆ ℝ³` be **any open set** that meets the open front face
`{x 0 = L/2, |x 1| < L/2, |x 2| < L/2}` in at least one point. The local Cauchy data on `U` is the
weak `H¹(Q_L)` Dirichlet-to-Neumann pairing `⟨Λ_A g, h⟩` restricted to `C²` traces `g, h` that
**both vanish at every boundary point of `Q_L` outside `U`** (`VanishesOnBdryOutside3D`).

For two measurable `L∞` uniformly elliptic anisotropic tensors that both equal the identity a.e.
outside `closedBall 0 R` (`0 ≤ R`, `2 R < L`), equality of this local data forces equality of the
full-boundary weak `H¹` DtN map (`hasEqualWeakH1MeasurableAnisoDtN_of_open_patch_known_collar`),
and hence:

* `open_patch_c1_calderon_uniqueness_3D_H1`: `γ₁ = γ₂` for `C¹` isotropic conductivities
  (Haberman–Tataru, `AH60`);
* `open_patch_measurable_aniso_monotone_ge_3D_H1` / `..._le_3D_H1`: `A = 1` a.e. for measurable
  `L∞` anisotropic `A ⪰ 1` or `A ⪯ 1` (`AH64`).

The disc `Γ_r = B_r(p) ∩ {x 0 = L/2}` with `p` in the open front face and **any** `r > 0` is the
special case `U = Metric.ball p r` (`tiny_disc_c1_calderon_uniqueness_3D_H1` and friends). Only
the boundary points of `U` enter the data predicate, so `Metric.ball p r` and `Γ_r` define the
same data.

## Route

Every open `U` meeting the open front face contains a small open rectangle
`{L/2} × (a₁, b₁) × (a₂, b₂)` of that face (`exists_front_rect_subset_of_isOpen`). A trace vanishing
outside that rectangle vanishes outside `U`, so `U`-data contains rectangle-data, and the
rectangle case is `AH65` (`SmallPatchCalderonKnownCollar3D`).

## Honest scope

* **Known collar is assumed in every theorem**: both tensors equal the identity a.e. outside
  `closedBall 0 R` with `2 R < L`, exactly as in `AH65` and `AH70`. This is the Ammari–Uhlmann
  (2004) known-near-the-boundary setting. Uniqueness from an arbitrarily small patch with nothing
  known near the rest of `∂Q_L` is **open** in 3D and is **not** proved here.
* The patch must meet the **front face** `{x 0 = L/2}`; patches on the other five faces would need
  the conductivity transported under the cube symmetries and are not covered.
* The mathematical content beyond `AH65` is the passage from rectangles to arbitrary open patches
  and discs; no new unique-continuation argument is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Real
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D

/-! ## Section 1: Open-patch boundary predicate and local data -/

section Definitions

/-- `φ` vanishes at every boundary point of `Q_L = (-L/2, L/2]³` that lies outside `U`. -/
def VanishesOnBdryOutside3D (L : ℝ) (U : Set R3) (φ : R3 → ℝ) : Prop :=
  ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    (boxPoint b3 i (-L / 2) y ∉ U → φ (boxPoint b3 i (-L / 2) y) = 0) ∧
    (boxPoint b3 i (L / 2) y ∉ U → φ (boxPoint b3 i (L / 2) y) = 0)

/-- **Local Cauchy data on an open patch `U`** (measurable tensors): the weak `H¹(Q_L)` DtN
pairings of `A₁` and `A₂` agree for all `C²` traces `g, h` that BOTH vanish on `∂Q_L \ U`. -/
def HasEqualWeakH1OpenPatchMeasurableDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (U : Set R3) {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOnBdryOutside3D L U g →
    VanishesOnBdryOutside3D L U h →
    weakAnisoDtNPairingMeas hL hc_min hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairingMeas hL hc_min hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- Continuous-tensor counterpart of `HasEqualWeakH1OpenPatchMeasurableDtN`. -/
def HasEqualWeakH1OpenPatchDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    (U : Set R3) {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂) : Prop :=
  ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
    VanishesOnBdryOutside3D L U g →
    VanishesOnBdryOutside3D L U h →
    weakAnisoDtNPairing hL hc_min hA₁_cont hE₁
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num))) =
      weakAnisoDtNPairing hL hc_min hA₂_cont hE₂
        (embH1 L hL g (hg.of_le (by norm_num)))
        (embH1 L hL h (hh.of_le (by norm_num)))

/-- The open front face `{x 0 = L/2, |x 1| < L/2, |x 2| < L/2}` of `Q_L`. -/
def OpenFrontFace3D (L : ℝ) : Set R3 :=
  {x : R3 | x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2}

end Definitions

/-! ## Section 2: Open patches contain rectangles -/

section Geometry

theorem boxPoint_front_apply_zero (L : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 0 (L / 2) y 0 = L / 2 := by
  have h := boxPoint_inner_same b3 0 (L / 2) y
  rwa [show ⟪b3 0, boxPoint b3 0 (L / 2) y⟫ = boxPoint b3 0 (L / 2) y 0 by
    simp [b3, EuclideanSpace.inner_single_left]] at h

theorem boxPoint_front_apply_one (L : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 0 (L / 2) y 1 = y 0 := by
  have h := boxPoint_inner_succAbove b3 0 (L / 2) y 0
  rwa [show ⟪b3 ((0 : Fin 3).succAbove 0), boxPoint b3 0 (L / 2) y⟫ =
      boxPoint b3 0 (L / 2) y 1 by
    simp [b3, EuclideanSpace.inner_single_left]] at h

theorem boxPoint_front_apply_two (L : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 0 (L / 2) y 2 = y 1 := by
  have h := boxPoint_inner_succAbove b3 0 (L / 2) y 1
  rwa [show ⟪b3 ((0 : Fin 3).succAbove 1), boxPoint b3 0 (L / 2) y⟫ =
      boxPoint b3 0 (L / 2) y 2 by
    simp [b3, EuclideanSpace.inner_single_left]] at h

/-- If the open front rectangle `{L/2} × (a₁, b₁) × (a₂, b₂)` lies in `U`, every function that
vanishes outside that rectangle (in the sense of `AH65`) vanishes on `∂Q_L \ U`. -/
theorem vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D {L a₁ b₁ a₂ b₂ : ℝ} {U : Set R3}
    (hrect : ∀ y : Fin 2 → ℝ, y ∈ boxCube 2 L → a₁ < y 0 → y 0 < b₁ → a₂ < y 1 → y 1 < b₂ →
      boxPoint b3 0 (L / 2) y ∈ U)
    {φ : R3 → ℝ} (hφ : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ) :
    VanishesOnBdryOutside3D L U φ := by
  intro i y hy
  obtain ⟨hback, hfront⟩ := hφ i y hy
  refine ⟨fun _ => hback, fun hnot => hfront fun hi => ?_⟩
  subst hi
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2, h3, h4⟩ := hcon
  exact hnot (hrect y hy h1 h2 h3 h4)

/-- **Every open set meeting the open front face contains an open front rectangle.** -/
theorem exists_front_rect_subset_of_isOpen {L : ℝ} {U : Set R3} (hU : IsOpen U) {p : R3}
    (hpU : p ∈ U) (hp : p ∈ OpenFrontFace3D L) :
    ∃ a₁ b₁ a₂ b₂ : ℝ, -L / 2 ≤ a₁ ∧ a₁ < b₁ ∧ b₁ ≤ L / 2 ∧
      -L / 2 ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ L / 2 ∧
      ∀ y : Fin 2 → ℝ, y ∈ boxCube 2 L → a₁ < y 0 → y 0 < b₁ → a₂ < y 1 → y 1 < b₂ →
        boxPoint b3 0 (L / 2) y ∈ U := by
  obtain ⟨hp0, hp1, hp2⟩ := hp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hpU
  set δ : ℝ := min (ε / 2) (min (L / 2 - |p 1|) (L / 2 - |p 2|)) with hδ_def
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδ1 : δ ≤ L / 2 - |p 1| := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ L / 2 - |p 2| := (min_le_right _ _).trans (min_le_right _ _)
  have hab1 := abs_le.mp (le_refl |p 1|)
  have hab2 := abs_le.mp (le_refl |p 2|)
  refine ⟨p 1 - δ, p 1 + δ, p 2 - δ, p 2 + δ, by linarith [hab1.1], by linarith,
    by linarith [hab1.2], by linarith [hab2.1], by linarith, by linarith [hab2.2], ?_⟩
  intro y _ h1 h2 h3 h4
  apply hball
  rw [Metric.mem_ball, EuclideanSpace.dist_eq, Fin.sum_univ_three,
    boxPoint_front_apply_zero, boxPoint_front_apply_one, boxPoint_front_apply_two, hp0,
    Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
  have hy0 : |y 0 - p 1| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hy1 : |y 1 - p 2| < δ := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsq0 : |y 0 - p 1| ^ 2 < δ ^ 2 := by
    have := abs_nonneg (y 0 - p 1); nlinarith
  have hsq1 : |y 1 - p 2| ^ 2 < δ ^ 2 := by
    have := abs_nonneg (y 1 - p 2); nlinarith
  have hlt : (0 : ℝ) ^ 2 + |y 0 - p 1| ^ 2 + |y 1 - p 2| ^ 2 < ε ^ 2 := by
    have : δ ^ 2 ≤ (ε / 2) ^ 2 := pow_le_pow_left₀ hδ_pos.le hδε 2
    nlinarith
  calc Real.sqrt ((0 : ℝ) ^ 2 + |y 0 - p 1| ^ 2 + |y 1 - p 2| ^ 2)
      < Real.sqrt (ε ^ 2) := Real.sqrt_lt_sqrt (by positivity) hlt
    _ = ε := Real.sqrt_sq hε.le

end Geometry

/-! ## Section 3: Open-patch data forces full-boundary data -/

section Upgrade

/-- Open-patch data restricts to rectangle data for every front rectangle inside `U`. -/
theorem hasEqualWeakH1LocalPatchMeasurableDtN_of_open_patch {L c_min C_max a₁ b₁ a₂ b₂ : ℝ}
    (hL : 0 < L) (hc_min : 0 < c_min) {U : Set R3}
    (hrect : ∀ y : Fin 2 → ℝ, y ∈ boxCube 2 L → a₁ < y 0 → y 0 < b₁ → a₂ < y 1 → y 1 < b₂ →
      boxPoint b3 0 (L / 2) y ∈ U)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hU : HasEqualWeakH1OpenPatchMeasurableDtN hL hc_min U hE₁ hE₂) :
    HasEqualWeakH1LocalPatchMeasurableDtN hL hc_min a₁ b₁ a₂ b₂ hE₁ hE₂ :=
  fun g h hg hh hgP hhP => hU g h hg hh
    (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrect hgP)
    (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrect hhP)

/-- **`AH88` main reduction:** for measurable `L∞` uniformly elliptic tensors equal to `1` a.e.
outside `closedBall 0 R` (`0 ≤ R`, `2 R < L`), equal local data on ANY open `U` meeting the open
front face forces full-boundary weak `H¹(Q_L)` DtN equality. -/
theorem hasEqualWeakH1MeasurableAnisoDtN_of_open_patch_known_collar
    {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {U : Set R3} (hUo : IsOpen U) {p : R3} (hpU : p ∈ U) (hp : p ∈ OpenFrontFace3D L)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hU : HasEqualWeakH1OpenPatchMeasurableDtN hL hc_min U hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrect⟩ :=
    exists_front_rect_subset_of_isOpen hUo hpU hp
  exact hasEqualWeakH1MeasurableAnisoDtN_of_local_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hE₁ hE₂ hA₁_collar hA₂_collar
    (hasEqualWeakH1LocalPatchMeasurableDtN_of_open_patch hL hc_min hrect hE₁ hE₂ hU)

/-- Continuous-tensor counterpart of the open-patch reduction. -/
theorem hasEqualWeakH1AnisoDtN_of_open_patch_known_collar
    {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {U : Set R3} (hUo : IsOpen U) {p : R3} (hpU : p ∈ U) (hp : p ∈ OpenFrontFace3D L)
    {A₁ A₂ : AnisoMatR 3}
    (hA₁_cont : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hA₂_cont : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (hA₁_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ x : R3, x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hU : HasEqualWeakH1OpenPatchDtN hL hc_min U hA₁_cont hA₂_cont hE₁ hE₂) :
    HasEqualWeakH1AnisoDtN hL hc_min hA₁_cont hA₂_cont hE₁ hE₂ := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrect⟩ :=
    exists_front_rect_subset_of_isOpen hUo hpU hp
  exact hasEqualWeakH1AnisoDtN_of_local_patch_known_collar hL hR hRL hc_min
    ha₁ h1 hb₁ ha₂ h2 hb₂ hA₁_cont hA₂_cont hE₁ hE₂ hA₁_collar hA₂_collar
    (fun g h hg hh hgP hhP => hU g h hg hh
      (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrect hgP)
      (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrect hhP))

end Upgrade

/-! ## Section 4: Uniqueness from an arbitrary open patch and from a tiny disc -/

section Applications

/-- **`C¹` isotropic Calderón uniqueness from ANY open front patch with known collar**
(`AH88` + `AH65` + Haberman–Tataru `AH60`). -/
theorem open_patch_c1_calderon_uniqueness_3D_H1
    {R L c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {U : Set R3} (hUo : IsOpen U) {p : R3} (hpU : p ∈ U) (hp : p ∈ OpenFrontFace3D L)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hU : HasEqualWeakH1OpenPatchDtN hL hc_min U
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrect⟩ :=
    exists_front_rect_subset_of_isOpen hUo hpU hp
  exact local_patch_c1_calderon_uniqueness_3D_H1 hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂
    hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂
    (fun g h hg hh hgP hhP => hU g h hg hh
      (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrect hgP)
      (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrect hhP))

/-- **Measurable `L∞` anisotropic monotone (`A₂ ⪰ 1`) uniqueness from ANY open front patch with
known collar** (`AH88` + `AH65` + `AH64`). -/
theorem open_patch_measurable_aniso_monotone_ge_3D_H1
    {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    {U : Set R3} (hUo : IsOpen U) {p : R3} (hpU : p ∈ U) (hp : p ∈ OpenFrontFace3D L)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) ≤ dotProduct v ((A₂ x).mulVec v))
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hU : HasEqualWeakH1OpenPatchMeasurableDtN hL hc_min U hE₁ hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrect⟩ :=
    exists_front_rect_subset_of_isOpen hUo hpU hp
  exact local_patch_measurable_aniso_monotone_ge_3D_H1 hL hR hRL hc_min hc_le hC_ge
    ha₁ h1 hb₁ ha₂ h2 hb₂ hE₂ hA₂_collar hmono
    (hasEqualWeakH1LocalPatchMeasurableDtN_of_open_patch hL hc_min hrect hE₁ hE₂ hU)

/-- **Measurable `L∞` anisotropic monotone (`A₂ ⪯ 1`) uniqueness from ANY open front patch with
known collar** (`AH88` + `AH65` + `AH64`). -/
theorem open_patch_measurable_aniso_monotone_le_3D_H1
    {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ 1) (hC_ge : 1 ≤ C_max)
    {U : Set R3} (hUo : IsOpen U) {p : R3} (hpU : p ∈ U) (hp : p ∈ OpenFrontFace3D L)
    {A₂ : AnisoMatR 3} (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hmono : ∀ᵐ x ∂(μBox3 L), ∀ v : Fin 3 → ℝ,
      dotProduct v ((A₂ x).mulVec v) ≤ dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v))
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)))
    (hU : HasEqualWeakH1OpenPatchMeasurableDtN hL hc_min U hE₁ hE₂) :
    A₂ =ᵐ[μBox3 L] fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrect⟩ :=
    exists_front_rect_subset_of_isOpen hUo hpU hp
  exact local_patch_measurable_aniso_monotone_le_3D_H1 hL hR hRL hc_min hc_le hC_ge
    ha₁ h1 hb₁ ha₂ h2 hb₂ hE₂ hA₂_collar hmono
    (hasEqualWeakH1LocalPatchMeasurableDtN_of_open_patch hL hc_min hrect hE₁ hE₂ hU)

/-- **Tiny disc, `C¹` isotropic:** data on `Γ_r = B_r(p) ∩ {x 0 = L/2}` for ANY `r > 0` and ANY
`p` in the open front face determines a `C¹` conductivity with known collar. -/
theorem tiny_disc_c1_calderon_uniqueness_3D_H1
    {R L c_min C_max r : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {p : R3} (hp : p ∈ OpenFrontFace3D L) (hr : 0 < r)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hsupp₁ : tsupport (fun x => γ₁ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hsupp₂ : tsupport (fun x => γ₂ x - 1) ⊆ Metric.closedBall (0 : R3) R)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hU : HasEqualWeakH1OpenPatchDtN hL hc_min (Metric.ball p r)
      (continuous_isoMat3 hγ₁.continuous) (continuous_isoMat3 hγ₂.continuous)
      (isAnisoElliptic_isoMat3 hbnd₁) (isAnisoElliptic_isoMat3 hbnd₂)) :
    γ₁ = γ₂ :=
  open_patch_c1_calderon_uniqueness_3D_H1 hL hR hRL hc_min Metric.isOpen_ball
    (Metric.mem_ball_self hr) hp hγ₁ hγ₂ hsupp₁ hsupp₂ hbnd₁ hbnd₂ hU

/-- **Tiny disc, measurable `L∞` anisotropic:** full-boundary DtN equality from data on
`Γ_r = B_r(p) ∩ {x 0 = L/2}` for ANY `r > 0`, with known collar. -/
theorem tiny_disc_measurable_aniso_full_dtn_3D_H1
    {L R c_min C_max r : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {p : R3} (hp : p ∈ OpenFrontFace3D L) (hr : 0 < r)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₁ x = 1)
    (hA₂_collar : ∀ᵐ x ∂(μBox3 L), x ∉ Metric.closedBall (0 : R3) R → A₂ x = 1)
    (hU : HasEqualWeakH1OpenPatchMeasurableDtN hL hc_min (Metric.ball p r) hE₁ hE₂) :
    HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂ :=
  hasEqualWeakH1MeasurableAnisoDtN_of_open_patch_known_collar hL hR hRL hc_min
    Metric.isOpen_ball (Metric.mem_ball_self hr) hp hE₁ hE₂ hA₁_collar hA₂_collar hU

/-- **Non-vacuity of the tiny-disc data:** for every `p` in the open front face and every `r > 0`
there is a smooth trace that vanishes on `∂Q_L \ B_r(p)` but not at some point of
`Γ_r = B_r(p) ∩ {x 0 = L/2}`, so the disc data is not empty. -/
theorem exists_disc_trace_ne_zero {L r : ℝ} {p : R3} (hp : p ∈ OpenFrontFace3D L)
    (hr : 0 < r) :
    ∃ φ : R3 → ℝ, ContDiff ℝ 2 φ ∧ VanishesOnBdryOutside3D L (Metric.ball p r) φ ∧
      ∃ q ∈ Metric.ball p r, q 0 = L / 2 ∧ φ q ≠ 0 := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrect⟩ :=
    exists_front_rect_subset_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr) hp
  have hL : 0 < L := by
    obtain ⟨_, hp1, _⟩ := hp
    linarith [abs_nonneg (p 1)]
  let χ : ContDiffBump (L / 2) := ⟨L / 4, L / 2, by linarith, by linarith⟩
  let η₁ : ContDiffBump ((a₁ + b₁) / 2) := ⟨(b₁ - a₁) / 4, (b₁ - a₁) / 2, by linarith, by linarith⟩
  let η₂ : ContDiffBump ((a₂ + b₂) / 2) := ⟨(b₂ - a₂) / 4, (b₂ - a₂) / 2, by linarith, by linarith⟩
  refine ⟨fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2), ?_, ?_, ?_⟩
  · have hc : ∀ i : Fin 3, ContDiff ℝ 2 (fun x : R3 => x i) := fun i =>
      (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
    exact ((χ.contDiff.comp (hc 0)).mul (η₁.contDiff.comp (hc 1))).mul
      (η₂.contDiff.comp (hc 2))
  · refine vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrect ?_
    refine vanishesOutsidePatch3D_separable (R_cut := 0) (by linarith) ha₁ hb₁ ha₂ hb₂
      (fun t ht => χ.zero_of_le_dist ?_) (fun t ht => η₁.zero_of_le_dist ?_)
      (fun t ht => η₂.zero_of_le_dist ?_)
    · change L / 2 ≤ dist t (L / 2)
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
    · change (b₁ - a₁) / 2 ≤ dist t ((a₁ + b₁) / 2)
      rw [Real.dist_eq]
      rcases ht with ht | ht
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    · change (b₂ - a₂) / 2 ≤ dist t ((a₂ + b₂) / 2)
      rw [Real.dist_eq]
      rcases ht with ht | ht
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
  · set y : Fin 2 → ℝ := ![(a₁ + b₁) / 2, (a₂ + b₂) / 2] with hy_def
    have hy0 : y 0 = (a₁ + b₁) / 2 := rfl
    have hy1 : y 1 = (a₂ + b₂) / 2 := rfl
    have hy : y ∈ boxCube 2 L := by
      simp only [boxCube, Set.mem_univ_pi, Set.mem_Ioc]
      intro k
      fin_cases k
      · exact ⟨by simp [hy_def]; linarith, by simp [hy_def]; linarith⟩
      · exact ⟨by simp [hy_def]; linarith, by simp [hy_def]; linarith⟩
    refine ⟨boxPoint b3 0 (L / 2) y,
      hrect y hy (by rw [hy0]; linarith) (by rw [hy0]; linarith)
        (by rw [hy1]; linarith) (by rw [hy1]; linarith),
      boxPoint_front_apply_zero L y, ?_⟩
    change χ (boxPoint b3 0 (L / 2) y 0) * η₁ (boxPoint b3 0 (L / 2) y 1) *
      η₂ (boxPoint b3 0 (L / 2) y 2) ≠ 0
    rw [boxPoint_front_apply_zero, boxPoint_front_apply_one, boxPoint_front_apply_two, hy0, hy1,
      χ.one_of_mem_closedBall (Metric.mem_closedBall_self χ.rIn_pos.le),
      η₁.one_of_mem_closedBall (Metric.mem_closedBall_self η₁.rIn_pos.le),
      η₂.one_of_mem_closedBall (Metric.mem_closedBall_self η₂.rIn_pos.le)]
    norm_num

end Applications

end MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
