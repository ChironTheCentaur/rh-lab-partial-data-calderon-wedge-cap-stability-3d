/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KenigSaloHybridWedgeData3D
public import MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D

/-!
# Tiny-Patch 3D Calderón With No Collar on Two Adjacent Faces (`AH95`)

On the cube `Q_L`, two `C²` isotropic conductivities that equal `1` near the four faces
`{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}` (`HasWedgeCollar L δ`), with NO known values near or
on the two adjacent faces `{x 1 = -L/2}`, `{x 2 = -L/2}` and their edge, and with
`∂₁ γ = 0` on `{x 1 = -L/2}`, `∂₂ γ = 0` on `{x 2 = -L/2}`, are equal on all of `closedBox3 L`
if their weak `H¹` DtN pairings agree for `C²` sources vanishing on `∂Q_L` outside an open set
`Γ_D` and `C²` receivers vanishing on `∂Q_L` outside an open set `Γ_N`, where `Γ_D` and `Γ_N` each
meet the open front face `{x 0 = L/2}`. The two patches may be arbitrarily small and disjoint.

## Route

1. `AH88W` (`wedge_free_collar_patch_dtn_3D_H1`, PR #1047): patch data ⇒ equal pairings for all
   `C²` `g, h` vanishing on the two wedge faces (collar radius `R = L/2 - δ`).
2. That is exactly `HasEqualWeakH1SingleFaceWedgeDtN` (`KenigSaloHybridWedgeData3D`), the
   wedge-class data predicate that `AH77`'s proof (PR #1044) actually consumes.
3. `KenigSaloHybridWedgeData3D.kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1` (`AH77`'s
   theorem on that predicate) gives `γ₁ = γ₂` on `closedBox3 L`.

## Scope

* Conductivities: `C²`, bounds `c_min ≤ γ ≤ C_max`, known (`= 1`) near the four collared faces,
  zero normal derivative on the two wedge faces (an assumption on the unknowns there, inherited
  from `AH77`'s `C²` even reflection).
* Data: tiny, possibly disjoint, source and receiver patches meeting the open front face.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TinyPatchTwoFaceNoCollarCalderon3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D

/-! ## Section 1: Bridges -/

section Bridges

theorem boxPoint_b3_apply_same' (j : Fin 3) (s : ℝ) (y : Fin 2 → ℝ) :
    boxPoint b3 j s y j = s := by
  have h := boxPoint_inner_same b3 j s y
  rwa [show ⟪b3 j, boxPoint b3 j s y⟫ = boxPoint b3 j s y j by
    simp [b3, EuclideanSpace.inner_single_left]] at h

/-- The `AH77` wedge collar gives the `AH88W` four-face collar with `R = L/2 - δ`. -/
theorem wedgeFreeCollar3D_of_hasWedgeCollar {L δ : ℝ} {γ : R3 → ℝ}
    (hcol : HasWedgeCollar L δ γ) : WedgeFreeCollar3D L (L / 2 - δ) (isoMat3 γ) := by
  unfold WedgeFreeCollar3D
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  refine Filter.Eventually.of_forall fun x hx hR => ?_
  have hcoord : ∀ j : Fin 3, -L / 2 < x j := fun j => by
    have h := (hx j).1
    rwa [show ⟪b3 j, x⟫ = x j by simp [b3, EuclideanSpace.inner_single_left]] at h
  have h1 : γ x = 1 := hcol x (hcoord 1).le (hcoord 2).le (by
    rcases hR with h | h | h
    · exact Or.inl h.le
    · exact Or.inr (Or.inl h.le)
    · exact Or.inr (Or.inr h.le))
  ext i j
  simp [isoMat3, h1]

/-- A function vanishing on the two wedge planes vanishes on the two wedge faces. -/
theorem vanishesOnWedgeFaces3D_of_planes {L : ℝ} {g : R3 → ℝ}
    (h1 : ∀ x : R3, x 1 = -L / 2 → g x = 0) (h2 : ∀ x : R3, x 2 = -L / 2 → g x = 0) :
    VanishesOnWedgeFaces3D L g := fun y _ =>
  ⟨h1 _ (boxPoint_b3_apply_same' 1 _ y), h2 _ (boxPoint_b3_apply_same' 2 _ y)⟩

/-- A test vanishing on the five unmeasured faces vanishes on the two wedge faces. -/
theorem vanishesOnWedgeFaces3D_of_vanishesFive {L : ℝ} {φ : R3 → ℝ}
    (h : VanishesFiveUnmeasuredFaces3D L φ) : VanishesOnWedgeFaces3D L φ := fun y hy => by
  have hy' : ∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2) := fun i =>
    Set.Ioc_subset_Icc_self (hy i (Set.mem_univ i))
  exact ⟨(h.2.1 y hy').2, (h.2.2 y hy').2⟩

end Bridges

/-! ## Section 2: Tiny patches ⇒ wedge-class single-face data ⇒ uniqueness -/

section Main

/-- **`AH88W` ⇒ wedge-class single-face data.** -/
theorem hasEqualWeakH1SingleFaceWedgeDtN_of_patches
    {L δ c_min C_max : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hcol₁ : HasWedgeCollar L δ γ₁) (hcol₂ : HasWedgeCollar L δ γ₂)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) :
    KenigSaloHybridWedgeData3D.HasEqualWeakH1SingleFaceWedgeDtN hL hc_min hγ₁ hγ₂
      hbnd₁ hbnd₂ := by
  have hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁) :=
    isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₁)
      (isAnisoElliptic_isoMat3 hbnd₁)
  have hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂) :=
    isMeasurableAnisoElliptic_of_continuous (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hbnd₂)
  have hW := wedge_free_collar_patch_dtn_3D_H1 hL (R := L / 2 - δ) (by linarith) (by linarith)
    hc_min hDo hNo hpD hpN hpD' hpN' hE₁ hE₂ (wedgeFreeCollar3D_of_hasWedgeCollar hcol₁)
    (wedgeFreeCollar3D_of_hasWedgeCollar hcol₂) (fun g h hg hh hgD hhN => by
      rw [weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₁)
          (isAnisoElliptic_isoMat3 hbnd₁),
        weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₂)
          (isAnisoElliptic_isoMat3 hbnd₂)]
      exact hdata g h hg hh hgD hhN)
  intro g φ hg hφ hg1 hg2 hφ5
  have h := hW g φ hg hφ (vanishesOnWedgeFaces3D_of_planes hg1 hg2)
    (vanishesOnWedgeFaces3D_of_vanishesFive hφ5)
  rwa [weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₁)
      (isAnisoElliptic_isoMat3 hbnd₁),
    weakAnisoDtNPairingMeas_eq_continuous hL hc_min (continuous_isoMat3 hγ₂)
      (isAnisoElliptic_isoMat3 hbnd₂)] at h

/-- **`AH95` main theorem.** Tiny, possibly disjoint, open source and receiver patches on the
front face; known collar only near the four faces `{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}`;
no collar near or on `{x 1 = -L/2}`, `{x 2 = -L/2}` and their edge. Equal patch data ⇒
`γ₁ = γ₂` on all of `closedBox3 L`. -/
theorem tiny_patch_two_face_no_collar_calderon_3D_H1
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
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁.continuous)
          (isAnisoElliptic_isoMat3 hbnd₁)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂.continuous)
          (isAnisoElliptic_isoMat3 hbnd₂)
          (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x :=
  KenigSaloHybridWedgeData3D.kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1 hL hδ hδL
    hc_min hc_le hγ₁ hγ₂ hbnd₁ hbnd₂ hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂
    (hasEqualWeakH1SingleFaceWedgeDtN_of_patches hL hδ hδL hc_min hγ₁.continuous hγ₂.continuous
      hbnd₁ hbnd₂ hcol₁ hcol₂ hDo hNo hpD hpN hpD' hpN' hdata)

/-- The copied `AH77` theorem still gives `AH77`'s original statement (all-`g` single-face
data), so the copy only weakens the hypothesis. -/
theorem kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1_of_singleFace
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
    (hdtn : HasEqualWeakH1SingleFaceDtN hL hc_min hγ₁.continuous hγ₂.continuous hbnd₁ hbnd₂) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x :=
  KenigSaloHybridWedgeData3D.kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1 hL hδ hδL
    hc_min hc_le hγ₁ hγ₂ hbnd₁ hbnd₂ hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂
    (KenigSaloHybridWedgeData3D.hasEqualWeakH1SingleFaceWedgeDtN_of_singleFace hL hc_min
      hγ₁.continuous hγ₂.continuous hdtn)

end Main

/-! ## Section 3: Non-vacuity — the hypotheses hold for two tiny disjoint patches -/

section Witness

open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann in
/-- A small open box of half-width `1/10` about the front-face point `(3/2, t, 0)`. -/
def frontPatch (t : ℝ) : Set R3 :=
  {x : R3 | |x 0 - 3 / 2| < 1 / 10 ∧ |x 1 - t| < 1 / 10 ∧ |x 2| < 1 / 10}

theorem isOpen_frontPatch (t : ℝ) : IsOpen (frontPatch t) := by
  have hc : ∀ j : Fin 3, Continuous fun x : R3 => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  refine ((isOpen_lt (((hc 0).sub continuous_const).abs) continuous_const).inter
    ((isOpen_lt (((hc 1).sub continuous_const).abs) continuous_const).inter
      (isOpen_lt (hc 2).abs continuous_const)))

open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann in
/-- With `L = 3` and `δ = 3/4`, the wedge-peaked conductivity `γ = wedgePeakedCond 3 1` (value
`2` on the wedge edge, so not `1` there) satisfies every hypothesis on the conductivity in the
main theorem, and the two disjoint open boxes `frontPatch (-1/2)`, `frontPatch (1/2)` of
half-width `1/10` satisfy every hypothesis on the patches. -/
theorem tiny_patch_two_face_no_collar_witness :
    let γ := KenigSaloHybridWedgeData3D.wedgePeakedCond 3 1
    ContDiff ℝ 2 γ ∧ (∀ x, (1 : ℝ) ≤ γ x ∧ γ x ≤ 2) ∧
      (∀ x : R3, x 1 = -(3 : ℝ) / 2 → fderiv ℝ γ x (b3 1) = 0) ∧
      (∀ x : R3, x 2 = -(3 : ℝ) / 2 → fderiv ℝ γ x (b3 2) = 0) ∧
      HasWedgeCollar 3 ((3 : ℝ) / 4) γ ∧ γ (KenigSaloHybridWedgeData3D.wedgeEdgePoint 3) = 2 ∧
      IsOpen (frontPatch (-1 / 2)) ∧ IsOpen (frontPatch (1 / 2)) ∧
      Disjoint (frontPatch (-1 / 2)) (frontPatch (1 / 2)) ∧
      mkR3 (3 / 2) (-1 / 2) 0 ∈ frontPatch (-1 / 2) ∧ mkR3 (3 / 2) (1 / 2) 0 ∈ frontPatch (1 / 2) ∧
      mkR3 (3 / 2) (-1 / 2) 0 ∈ OpenFrontFace3D 3 ∧ mkR3 (3 / 2) (1 / 2) 0 ∈ OpenFrontFace3D 3 := by
  obtain ⟨hcd, hbnd, hnd1, hnd2, hcol, -, hval, -⟩ :=
    KenigSaloHybridWedgeData3D.kenig_salo_hybrid_single_face_no_collar_3D_witness
  refine ⟨hcd, hbnd, hnd1, hnd2, hcol, hval, isOpen_frontPatch _, isOpen_frontPatch _, ?_,
    ?_, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun x hD hN => ?_
    have h1 := (abs_lt.mp hD.2.1); have h2 := (abs_lt.mp hN.2.1)
    linarith [h1.2, h2.1]
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> simp
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num [abs_of_neg]
  · refine ⟨?_, ?_, ?_⟩ <;> norm_num

end Witness

end MathlibExt.Analysis.Scattering.TinyPatchTwoFaceNoCollarCalderon3D
