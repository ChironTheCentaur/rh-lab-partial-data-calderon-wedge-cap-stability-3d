/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D
public import MathlibExt.Analysis.Scattering.TinyPatchTwoFaceNoCollarCalderon3D

/-!
# Hidden plane + hidden spherical cap, data on two tiny patches (AH96, rung 6)

`PlaneCapCalderonInterior3D.plane_cap_calderon_3D_signed` proves uniqueness on the curvilinear
box `Ω = M(Q_L)`, `M = capMap ρ r L b₀ = inversion p r (· + b)`, `p = (0, 0, ρ)`, `ρ ≠ 0`, with
Dirichlet data on ALL of `∂Ω` and the Neumann output on the whole measured patch `M({z 0 = L/2})`.
Here both are shrunk to arbitrary open sets, by transporting `AH95`
(`TinyPatchTwoFaceNoCollarCalderon3D.tiny_patch_two_face_no_collar_calderon_3D_H1`, PR #1164)
through the same map `M` instead of `AH77`.

## Where input is allowed, where output is measured, what is known

* **Input (Dirichlet sources)**: `C²` functions `g` with `g = 0` on `∂Ω \ Γ_D`
  (`∂Ω = capBoundary = M(∂Q_L)`), where `Γ_D ⊂ ℝ³` is ANY open set meeting the open measured
  patch `capFrontFace = M({z 0 = L/2, |z 1|, |z 2| < L/2})`.
* **Output (Neumann receivers)**: the variational DtN pairing `capVarPair` is tested only against
  `C²` `φ` with `φ = 0` on `∂Ω \ Γ_N`, `Γ_N ⊂ ℝ³` ANY open set meeting `capFrontFace`.
  `Γ_D` and `Γ_N` may be arbitrarily small and disjoint (see the witness).
* **Hidden, nothing measured, no known values**: the plane piece `M({z 1 = −L/2}) ⊂ {x 1 = 0}`
  and the cap `M({z 2 = −L/2}) ⊂ {‖x‖ = |ρ|}`, and their common edge. Only the boundary
  conditions `∂₁ γ = 0` on the plane and the Robin condition `∂_x γ (x) = −γ (x)` on the sphere
  are assumed there (these make `λ γ ∘ M` evenly reflectable, as in rungs 3-5).
* **Known layer**: `γ = r²/‖x − p‖²` (the background `invFactor p r`, NOT `1`; a `γ = 1` layer is
  inconsistent with the Robin condition, `plane_cap_unit_collar_vacuous`) on `M` of AH77's wedge
  collar: the part of `M(ball 0 L)` with `z 1, z 2 ≥ −L/2` and
  `|z 0| ≥ L/2 − δ ∨ z 1 ≥ L/2 − δ ∨ z 2 ≥ L/2 − δ`. This layer touches the four accessible
  faces of `Ω` (measured patch included) but NOT the hidden plane or the hidden cap away from the
  layer's own edges.

## Main results

* `plane_cap_tiny_patch_calderon_3D`: the theorem for every `ρ ≠ 0` (`ρ > 0` exterior,
  `ρ < 0` interior).
* `plane_cap_tiny_patch_calderon_3D_interior`: `ρ = −s`, `Ω ⊂ ball 0 s`.
* `plane_cap_tiny_patch_calderon_3D_witness`: non-vacuity: the interior-case conductivity of
  rung 5b with two disjoint tiny open patches `capPatch (cubePatch (±1/4))`, and a point of the
  measured patch outside both.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapTinyPatchCalderon3D

open MeasureTheory Filter Topology Metric EuclideanGeometry
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.TinyPatchTwoFaceNoCollarCalderon3D

/-! ## Section 1: cube geometry -/

section Cube

private lemma abs_boxPoint_b3_le {L s : ℝ} (hs : |s| ≤ L / 2) {y : Fin 2 → ℝ}
    (hy : y ∈ boxCube 2 L) (j k : Fin 3) : |boxPoint b3 j s y k| ≤ L / 2 := by
  by_cases hk : k = j
  · subst hk
    rw [boxPoint_apply_self]; exact hs
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [boxPoint_apply_succAbove']
    have := hy i (Set.mem_univ i)
    exact abs_le.mpr ⟨by linarith [this.1], this.2⟩

/-- The six closed faces lie in the closed cube. -/
theorem cubeFaces_subset_closedBox3 {L : ℝ} (hL : 0 < L) : cubeFaces L ⊆ closedBox3 L := by
  rintro z ⟨j, y, hy, hz⟩
  have hpos : |L / 2| ≤ L / 2 := (abs_of_pos (half_pos hL)).le
  have hneg : |-L / 2| ≤ L / 2 := by rw [neg_div, abs_neg]; exact hpos
  refine mem_closedBox3_iff'.mpr fun k => ?_
  have h : |z k| ≤ L / 2 := by
    rcases hz with rfl | rfl
    · exact abs_boxPoint_b3_le hpos hy j k
    · exact abs_boxPoint_b3_le hneg hy j k
  exact ⟨by linarith [(abs_le.mp h).1], (abs_le.mp h).2⟩

/-- The open front face lies in the closed cube. -/
theorem openFrontFace3D_subset_closedBox3 {L : ℝ} (hL : 0 < L) :
    OpenFrontFace3D L ⊆ closedBox3 L := by
  rintro z ⟨h0, h1, h2⟩
  refine mem_closedBox3_iff'.mpr fun k => ?_
  fin_cases k
  · simp only [Fin.zero_eta, h0]; constructor <;> linarith
  · simp only [Fin.mk_one]
    exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
  · simp only [Fin.reduceFinMk]
    exact ⟨by linarith [(abs_lt.mp h2).1], by linarith [(abs_lt.mp h2).2]⟩

end Cube

/-! ## Section 2: the physical patches and their cube-frame preimages -/

section Patches

variable {ρ r L b₀ : ℝ}

/-- The open measured patch of `∂Ω`: `M` of the open front face
`{z 0 = L/2, |z 1|, |z 2| < L/2}`. -/
def capFrontFace (ρ r L b₀ : ℝ) : Set E3 := capMap ρ r L b₀ '' OpenFrontFace3D L

/-- The cube-frame preimage of a physical set `Γ`: `ball 0 L ∩ M⁻¹ Γ`. -/
def cubePre (ρ r L b₀ : ℝ) (Γ : Set E3) : Set E3 := ball (0 : E3) L ∩ capMap ρ r L b₀ ⁻¹' Γ

theorem continuousOn_capMap (hb : 2 * L < |b₀|) :
    ContinuousOn (capMap ρ r L b₀) (ball (0 : E3) L) := fun z hz => by
  have hne : z ≠ capPole ρ - capShift ρ r L b₀ := fun h =>
    shift_ne_pole' (ρ := ρ) (r := r) hb hz (by rw [h]; abel)
  exact (contDiffAt_planeCapMap (n := 0) hne).continuousAt.continuousWithinAt

theorem isOpen_cubePre (hb : 2 * L < |b₀|) {Γ : Set E3} (hΓ : IsOpen Γ) :
    IsOpen (cubePre ρ r L b₀ Γ) :=
  (continuousOn_capMap hb).isOpen_inter_preimage isOpen_ball hΓ

/-- Physical vanishing outside `Γ` on `∂Ω`, for the pull-back `capPull G`, from cube vanishing
outside `cubePre Γ` on `∂Q_L`. -/
theorem capPull_vanish (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|) {Γ : Set E3}
    {G : E3 → ℝ} (hG : VanishesOnBdryOutside3D L (cubePre ρ r L b₀ Γ) G) :
    ∀ x ∈ capBoundary (capPole ρ) r (capShift ρ r L b₀) L, x ∉ Γ →
      capPull (capPole ρ) hr hL (capShift ρ r L b₀) G x = 0 := by
  have hpb1 : L < ‖capPole ρ - capShift ρ r L b₀‖ := by
    have := norm_capPole_sub_capShift_gt (ρ := ρ) (r := r) hb; linarith
  rintro x ⟨z, hzF, rfl⟩ hx
  have hzb : z ∈ ball (0 : E3) L :=
    mem_ball_of_mem_closedBox3 hL (cubeFaces_subset_closedBox3 hL hzF)
  rw [capPull_planeCapMap hr hL hpb1 G hzb]
  have hzU : z ∉ cubePre ρ r L b₀ Γ := fun h => hx h.2
  obtain ⟨j, y, hy, hz | hz⟩ := hzF
  · subst hz; exact (hG j y hy).2 hzU
  · subst hz; exact (hG j y hy).1 hzU

/-- A point of `Γ ∩ capFrontFace` gives a point of `cubePre Γ ∩ OpenFrontFace3D L`. -/
theorem exists_cube_point (hL : 0 < L) {Γ : Set E3} {x : E3} (hx : x ∈ Γ)
    (hxF : x ∈ capFrontFace ρ r L b₀) :
    ∃ z, z ∈ cubePre ρ r L b₀ Γ ∧ z ∈ OpenFrontFace3D L := by
  obtain ⟨z, hz, rfl⟩ := hxF
  exact ⟨z, ⟨mem_ball_of_mem_closedBox3 hL (openFrontFace3D_subset_closedBox3 hL hz), hx⟩, hz⟩

end Patches

/-! ## Section 3: transport of the patch data -/

section Transport

variable {ρ r L b₀ : ℝ}

/-- **Physical tiny-patch data ⇒ AH95's cube-frame patch data** for `capHatCond`. -/
theorem cube_patch_data (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|) {c_min C_max : ℝ}
    (hc_min : 0 < c_min) {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpb : 2 * L < ‖capPole ρ - capShift ρ r L b₀‖)
    (hbnd₁ : ∀ z, c_min ≤ capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ₁ z ∧
      capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ₁ z ≤ C_max)
    (hbnd₂ : ∀ z, c_min ≤ capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ₂ z ∧
      capHatCond hL (capPole ρ) r (capShift ρ r L b₀) γ₂ z ≤ C_max)
    {ΓD ΓN : Set E3}
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capBoundary (capPole ρ) r (capShift ρ r L b₀) L, x ∉ ΓD → g x = 0) →
      (∀ x ∈ capBoundary (capPole ρ) r (capShift ρ r L b₀) L, x ∉ ΓN → φ x = 0) →
      capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₂ g φ) :
    ∀ (G H : E3 → ℝ) (hG : ContDiff ℝ 2 G) (hH : ContDiff ℝ 2 H),
      VanishesOnBdryOutside3D L (cubePre ρ r L b₀ ΓD) G →
      VanishesOnBdryOutside3D L (cubePre ρ r L b₀ ΓN) H →
      weakAnisoDtNPairing hL hc_min
          (continuous_isoMat3 (contDiff_capHatCond hL hpb hγ₁).continuous)
          (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL G (hG.of_le (by norm_num))) (embH1 L hL H (hH.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min
          (continuous_isoMat3 (contDiff_capHatCond hL hpb hγ₂).continuous)
          (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL G (hG.of_le (by norm_num))) (embH1 L hL H (hH.of_le (by norm_num))) := by
  set p := capPole ρ
  set b := capShift ρ r L b₀
  have hpb1 : L < ‖p - b‖ := by linarith
  intro G H hG hH hGD hHN
  rw [weakAnisoDtNPairing_eq_cubeVarPair hL hc_min (contDiff_capHatCond hL hpb hγ₁).continuous
      hbnd₁ hG hH,
    weakAnisoDtNPairing_eq_cubeVarPair hL hc_min (contDiff_capHatCond hL hpb hγ₂).continuous
      hbnd₂ hG hH]
  have hcube : ∀ (γ : E3 → ℝ), ContDiff ℝ 2 γ → ∀ K : E3 → ℝ, ContDiff ℝ 2 K →
      cubeVarQuad L (capHatCond hL p r b γ) K =
        capVarQuad (capDomain p r b L) (capBoundary p r b L) γ (capPull p hr hL b K) := by
    intro γ _ K hK
    rw [cubeVarQuad_congr (γ' := planeCapCond p r b γ) (fun z hz =>
      capHatCond_eq_of_mem_closedBox3 hL (boxSetND_subset_closedBox3 L hz)) K]
    exact cubeVarQuad_eq_capVarQuad hr hL hpb γ (contDiff_capPull hr hL b hK)
      (fun z hz => (capPull_planeCapMap hr hL hpb1 K hz).symm)
  have hd := hdata (capPull p hr hL b G) (capPull p hr hL b H) (contDiff_capPull hr hL b hG)
    (contDiff_capPull hr hL b hH) (capPull_vanish hr hL hb hGD) (capPull_vanish hr hL hb hHN)
  unfold capVarPair at hd
  rw [hcube γ₁ hγ₁ (G + H) (hG.add hH), hcube γ₁ hγ₁ (G - H) (hG.sub hH),
    hcube γ₂ hγ₂ (G + H) (hG.add hH), hcube γ₂ hγ₂ (G - H) (hG.sub hH), capPull_add, capPull_sub]
  exact hd

end Transport

/-! ## Section 4: the main theorem -/

/-- **Hidden plane + hidden spherical cap 3D Calderón uniqueness from two tiny patches.**
Frame: `p = capPole ρ = (0, 0, ρ)`, `ρ ≠ 0`, `M = capMap ρ r L b₀ = inversion p r (· + b)`,
`b = capShift ρ r L b₀`, `2L < |b₀|`; `Ω = M(Q_L)` (`capDomain`), `∂Ω = M(∂Q_L)` (`capBoundary`).
The hidden pieces are the plane piece `M({z 1 = −L/2}) ⊂ {x 1 = 0}` and the cap
`M({z 2 = −L/2}) ⊂ {‖x‖ = |ρ|}`.

* **Input allowed only on `Γ_D`**: sources `g` are `C²` with `g = 0` on `∂Ω \ Γ_D`.
* **Output measured only on `Γ_N`**: receivers `φ` are `C²` with `φ = 0` on `∂Ω \ Γ_N`.
* `Γ_D`, `Γ_N` are arbitrary open subsets of `ℝ³` that each meet the open measured patch
  `capFrontFace = M(open front face)`; they may be tiny and disjoint.
* **Known layer**: `γ_j = r²/‖x − p‖²` (`invFactor p r`) on `M` of AH77's wedge collar
  (`hcol`), a layer along the four accessible faces; nothing is known on the hidden plane or cap.
* On the hidden pieces only `∂₁ γ_j = 0` on `{x 1 = 0}` and the Robin condition
  `∂_x γ_j (x) = −γ_j (x)` on `{‖x‖ = |ρ|}` (both on `N = M(ball 0 L)`).

Conclusion: `γ₁ = γ₂` on `M(Q̄_L)`, hidden plane piece and hidden cap included. -/
theorem plane_cap_tiny_patch_calderon_3D {ρ r L δ b₀ : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hplane₁ : ∀ x ∈ capNbhd ρ r L b₀, x 1 = 0 →
      fderiv ℝ γ₁ x (EuclideanSpace.single 1 1) = 0)
    (hplane₂ : ∀ x ∈ capNbhd ρ r L b₀, x 1 = 0 →
      fderiv ℝ γ₂ x (EuclideanSpace.single 1 1) = 0)
    (hrobin₁ : ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| → fderiv ℝ γ₁ x x = -γ₁ x)
    (hrobin₂ : ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| → fderiv ℝ γ₂ x x = -γ₂ x)
    (hcol₁ : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₁ (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z))
    (hcol₂ : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₂ (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z))
    {ΓD ΓN : Set E3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN) {xD xN : E3}
    (hxD : xD ∈ ΓD) (hxN : xN ∈ ΓN)
    (hxD' : xD ∈ capFrontFace ρ r L b₀) (hxN' : xN ∈ capFrontFace ρ r L b₀)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capBoundary (capPole ρ) r (capShift ρ r L b₀) L, x ∉ ΓD → g x = 0) →
      (∀ x ∈ capBoundary (capPole ρ) r (capShift ρ r L b₀) L, x ∉ ΓN → φ x = 0) →
      capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole ρ) r (capShift ρ r L b₀) L)
          (capBoundary (capPole ρ) r (capShift ρ r L b₀) L) γ₂ g φ) :
    ∀ x ∈ capMap ρ r L b₀ '' closedBox3 L, γ₁ x = γ₂ x := by
  set p := capPole ρ
  set b := capShift ρ r L b₀
  have hpb : 2 * L < ‖p - b‖ := norm_capPole_sub_capShift_gt hb
  obtain ⟨m₁, M₁, hm₁, hB₁⟩ := exists_bounds_planeCapCond hL hr hpb hγ₁ hpos₁
  obtain ⟨m₂, M₂, hm₂, hB₂⟩ := exists_bounds_planeCapCond hL hr hpb hγ₂ hpos₂
  set c_min : ℝ := min (min 1 m₁) (min 1 m₂)
  set C_max : ℝ := max (max 1 M₁) (max 1 M₂)
  have hc_min : 0 < c_min := lt_min (lt_min one_pos hm₁) (lt_min one_pos hm₂)
  have hc_le : c_min ≤ C_max :=
    (min_le_left _ _).trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hbnd₁ : ∀ z, c_min ≤ capHatCond hL p r b γ₁ z ∧ capHatCond hL p r b γ₁ z ≤ C_max :=
    fun z => ⟨(min_le_left _ _).trans (capHatCond_bounds hL hB₁ z).1,
      (capHatCond_bounds hL hB₁ z).2.trans (le_max_left _ _)⟩
  have hbnd₂ : ∀ z, c_min ≤ capHatCond hL p r b γ₂ z ∧ capHatCond hL p r b γ₂ z ≤ C_max :=
    fun z => ⟨(min_le_right _ _).trans (capHatCond_bounds hL hB₂ z).1,
      (capHatCond_bounds hL hB₂ z).2.trans (le_max_right _ _)⟩
  have hnd1 : ∀ {γ : E3 → ℝ}, ContDiff ℝ 2 γ →
      (∀ x ∈ capNbhd ρ r L b₀, x 1 = 0 → fderiv ℝ γ x (EuclideanSpace.single 1 1) = 0) →
      ∀ z : E3, z 1 = -L / 2 → fderiv ℝ (capHatCond hL p r b γ) z (b3 1) = 0 :=
    fun hγ hpl z hz => fderiv_capHatCond_face hL hpb hγ (by decide)
      (planeCapCond_face_one hb hγ hpl) hz
  have hnd2 : ∀ {γ : E3 → ℝ}, ContDiff ℝ 2 γ →
      (∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| → fderiv ℝ γ x x = -γ x) →
      ∀ z : E3, z 2 = -L / 2 → fderiv ℝ (capHatCond hL p r b γ) z (b3 2) = 0 :=
    fun hγ hro z hz => fderiv_capHatCond_face hL hpb hγ (by decide)
      (planeCapCond_face_two_ne hρ hr hb hγ hro) hz
  have hwc : ∀ {γ : E3 → ℝ}, (∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z)) →
      HasWedgeCollar L δ (capHatCond hL p r b γ) :=
    fun hc => hasWedgeCollar_capHatCond hL fun z hz h1 h2 h3 =>
      planeCapCond_eq_one hr hb hz (hc z hz h1 h2 h3)
  obtain ⟨zD, hzD, hzD'⟩ := exists_cube_point hL hxD hxD'
  obtain ⟨zN, hzN, hzN'⟩ := exists_cube_point hL hxN hxN'
  have hAH95 := tiny_patch_two_face_no_collar_calderon_3D_H1 hL hδ hδL hc_min hc_le
    (contDiff_capHatCond hL hpb hγ₁) (contDiff_capHatCond hL hpb hγ₂) hbnd₁ hbnd₂
    (hnd1 hγ₁ hplane₁) (hnd2 hγ₁ hrobin₁) (hwc hcol₁)
    (hnd1 hγ₂ hplane₂) (hnd2 hγ₂ hrobin₂) (hwc hcol₂)
    (isOpen_cubePre hb hDo) (isOpen_cubePre hb hNo) hzD hzN hzD' hzN'
    (cube_patch_data hr hL hb hc_min hγ₁ hγ₂ hpb hbnd₁ hbnd₂ hdata)
  rintro x ⟨z, hz, rfl⟩
  have h := hAH95 z hz
  rw [capHatCond_eq_of_mem_closedBox3 hL hz, capHatCond_eq_of_mem_closedBox3 hL hz] at h
  unfold planeCapCond invCond at h
  have hzb := mem_ball_of_mem_closedBox3 hL hz
  have hpos := invFactor_pos hr (shift_ne_pole' (ρ := ρ) (r := r) hb hzb)
  exact mul_left_cancel₀ hpos.ne' h

/-- **Interior case** (`ρ = −s`, `s > 0`): `Ω = M(Q_L) ⊂ ball 0 s`
(`capMap_boxSetND_subset_ball`), hidden cap on `{‖x‖ = s}`, data on two tiny patches as in
`plane_cap_tiny_patch_calderon_3D`. -/
theorem plane_cap_tiny_patch_calderon_3D_interior {s r L δ b₀ : ℝ} (hs : 0 < s) (hr : r ≠ 0)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hplane₁ : ∀ x ∈ capNbhd (-s) r L b₀, x 1 = 0 →
      fderiv ℝ γ₁ x (EuclideanSpace.single 1 1) = 0)
    (hplane₂ : ∀ x ∈ capNbhd (-s) r L b₀, x 1 = 0 →
      fderiv ℝ γ₂ x (EuclideanSpace.single 1 1) = 0)
    (hrobin₁ : ∀ x ∈ capNbhd (-s) r L b₀, ‖x‖ = s → fderiv ℝ γ₁ x x = -γ₁ x)
    (hrobin₂ : ∀ x ∈ capNbhd (-s) r L b₀, ‖x‖ = s → fderiv ℝ γ₂ x x = -γ₂ x)
    (hcol₁ : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₁ (capMap (-s) r L b₀ z) = invFactor (capPole (-s)) r (capMap (-s) r L b₀ z))
    (hcol₂ : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₂ (capMap (-s) r L b₀ z) = invFactor (capPole (-s)) r (capMap (-s) r L b₀ z))
    {ΓD ΓN : Set E3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN) {xD xN : E3}
    (hxD : xD ∈ ΓD) (hxN : xN ∈ ΓN)
    (hxD' : xD ∈ capFrontFace (-s) r L b₀) (hxN' : xN ∈ capFrontFace (-s) r L b₀)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L, x ∉ ΓD → g x = 0) →
      (∀ x ∈ capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L, x ∉ ΓN → φ x = 0) →
      capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₂ g φ) :
    ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x := by
  have habs : |(-s)| = s := by rw [abs_neg, abs_of_pos hs]
  exact plane_cap_tiny_patch_calderon_3D (neg_ne_zero.mpr hs.ne') hr hL hδ hδL hb hγ₁ hγ₂
    hpos₁ hpos₂ hplane₁ hplane₂ (fun x hx hn => hrobin₁ x hx (by rw [hn, habs]))
    (fun x hx hn => hrobin₂ x hx (by rw [hn, habs])) hcol₁ hcol₂ hDo hNo hxD hxN hxD' hxN'
    hdata

/-! ## Section 5: non-vacuity with two disjoint tiny patches -/

section Witness

variable {ρ r L b₀ : ℝ}

/-- A small open box of half-width `L/20` about the front-face point `(L/2, t, 0)` (cube frame). -/
def cubePatch (L t : ℝ) : Set E3 :=
  {z : E3 | |z 0 - L / 2| < L / 20 ∧ |z 1 - t| < L / 20 ∧ |z 2| < L / 20}

theorem isOpen_cubePatch (L t : ℝ) : IsOpen (cubePatch L t) := by
  have hc : ∀ j : Fin 3, Continuous fun x : E3 => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact (isOpen_lt (((hc 0).sub continuous_const).abs) continuous_const).inter
    ((isOpen_lt (((hc 1).sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const))

/-- The physical patch `M(U)`, written as `{x ≠ p} ∩ (M⁻¹)⁻¹ U`. -/
def capPatch (ρ r L b₀ : ℝ) (U : Set E3) : Set E3 :=
  {x | x ≠ capPole ρ} ∩ planeCapMapInv (capPole ρ) r (capShift ρ r L b₀) ⁻¹' U

theorem isOpen_capPatch {U : Set E3} (hU : IsOpen U) : IsOpen (capPatch ρ r L b₀ U) := by
  have hcont : ContinuousOn (planeCapMapInv (capPole ρ) r (capShift ρ r L b₀))
      {x | x ≠ capPole ρ} := fun x hx =>
    (contDiffAt_planeCapMapInv (n := 0) hx).continuousAt.continuousWithinAt
  exact hcont.isOpen_inter_preimage isOpen_ne hU

theorem capMap_mem_capPatch_iff (hr : r ≠ 0) (hb : 2 * L < |b₀|) {U : Set E3} {z : E3}
    (hz : z ∈ ball (0 : E3) L) : capMap ρ r L b₀ z ∈ capPatch ρ r L b₀ U ↔ z ∈ U := by
  have hne : capMap ρ r L b₀ z ≠ capPole ρ := fun h =>
    shift_ne_pole' (ρ := ρ) (r := r) hb hz (by
      have := (planeCapMap_eq_pole_iff hr _ z).mp h
      rw [this]; abel)
  simp only [capPatch, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, hne, ne_eq,
    not_false_eq_true, true_and, planeCapMapInv_planeCapMap hr]

private lemma mem_ball_one {z : E3} (hz : ∀ j, |z j| ≤ 1 / 2) : z ∈ ball (0 : E3) 1 :=
  mem_ball_of_mem_closedBox3 one_pos (mem_closedBox3_iff'.mpr fun j =>
    ⟨by linarith [(abs_le.mp (hz j)).1], (abs_le.mp (hz j)).2⟩)

/-- **Non-vacuity of `plane_cap_tiny_patch_calderon_3D_interior`.** With `s = r = L = 1`,
`δ = 1/4`, `b₀ = 3`, the rung-5b conductivity `γ = capLift … (wedgePeakedCond 1 1)` satisfies
every conductivity hypothesis (take `γ₁ = γ₂ = γ`, so `hdata` holds by `rfl`), and the two
physical patches `Γ_D = capPatch (cubePatch 1 (−1/4))`, `Γ_N = capPatch (cubePatch 1 (1/4))` are
open, disjoint, each meets the measured patch `capFrontFace`, and the measured-patch point
`M(1/2, 0, 0)` lies in neither (so the data really are restricted). -/
theorem plane_cap_tiny_patch_calderon_3D_witness :
    let hr : (1 : ℝ) ≠ 0 := one_ne_zero
    let hL : (0 : ℝ) < 1 := one_pos
    let γ := capLift hr hL (-1) 3 (KenigSaloHybridSingleFaceNoCollar3D.wedgePeakedCond 1 1)
    let ΓD := capPatch (-1) 1 1 3 (cubePatch 1 (-1 / 4))
    let ΓN := capPatch (-1) 1 1 3 (cubePatch 1 (1 / 4))
    ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧
    (∀ x ∈ capNbhd (-1) 1 1 3, x 1 = 0 → fderiv ℝ γ x (EuclideanSpace.single 1 1) = 0) ∧
    (∀ x ∈ capNbhd (-1) 1 1 3, ‖x‖ = 1 → fderiv ℝ γ x x = -γ x) ∧
    (∀ z ∈ ball (0 : E3) 1, -1 / 2 ≤ z 1 → -1 / 2 ≤ z 2 →
      (1 / 2 - 1 / 4 ≤ |z 0| ∨ 1 / 2 - 1 / 4 ≤ z 1 ∨ 1 / 2 - 1 / 4 ≤ z 2) →
      γ (capMap (-1) 1 1 3 z) = invFactor (capPole (-1)) 1 (capMap (-1) 1 1 3 z)) ∧
    IsOpen ΓD ∧ IsOpen ΓN ∧ Disjoint ΓD ΓN ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (-1 / 4) 0) ∈ ΓD ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (-1 / 4) 0) ∈ capFrontFace (-1) 1 1 3 ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (1 / 4) 0) ∈ ΓN ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) (1 / 4) 0) ∈ capFrontFace (-1) 1 1 3 ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) 0 0) ∈ capFrontFace (-1) 1 1 3 ∧
    capMap (-1) 1 1 3 (mkR3 (1 / 2) 0 0) ∉ ΓD ∪ ΓN := by
  intro hr hL γ ΓD ΓN
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := plane_cap_calderon_3D_interior_witness
  have hb : 2 * (1 : ℝ) < |(3 : ℝ)| := by norm_num
  have hbD : mkR3 (1 / 2) (-1 / 4) 0 ∈ ball (0 : E3) 1 := mem_ball_one fun j => by
    fin_cases j <;> norm_num [mkR3]
  have hbN : mkR3 (1 / 2) (1 / 4) 0 ∈ ball (0 : E3) 1 := mem_ball_one fun j => by
    fin_cases j <;> norm_num [mkR3]
  have hb0 : mkR3 (1 / 2) 0 0 ∈ ball (0 : E3) 1 := mem_ball_one fun j => by
    fin_cases j <;> norm_num [mkR3]
  refine ⟨h1, h2, h3, h4, h5, isOpen_capPatch (isOpen_cubePatch _ _),
    isOpen_capPatch (isOpen_cubePatch _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hD hN => ?_
    have a := abs_lt.mp hD.2.2.1
    have c := abs_lt.mp hN.2.2.1
    linarith [a.2, c.1]
  · refine (capMap_mem_capPatch_iff hr hb hbD).mpr ⟨?_, ?_, ?_⟩ <;> norm_num
  · exact ⟨_, ⟨by simp, by norm_num, by norm_num⟩, rfl⟩
  · refine (capMap_mem_capPatch_iff hr hb hbN).mpr ⟨?_, ?_, ?_⟩ <;> norm_num
  · exact ⟨_, ⟨by simp, by norm_num, by norm_num⟩, rfl⟩
  · exact ⟨_, ⟨by simp, by norm_num, by norm_num⟩, rfl⟩
  · rintro (h | h)
    · have := abs_lt.mp ((capMap_mem_capPatch_iff hr hb hb0).mp h).2.1
      norm_num at this
    · have := abs_lt.mp ((capMap_mem_capPatch_iff hr hb hb0).mp h).2.1
      norm_num at this

end Witness

end MathlibExt.Analysis.Scattering.PlaneCapTinyPatchCalderon3D
