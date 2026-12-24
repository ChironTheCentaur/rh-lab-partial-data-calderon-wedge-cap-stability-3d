/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D

/-!
# Wedge-Free Collar Patch Data in 3D (`AH88W`, for the `AH91` wedge-sphere chain)

On the cube `Q_L = (-L/2, L/2]³`, let two measurable `L∞` uniformly elliptic tensors equal the
identity a.e. on the **four-face collar** `{R < |x 0|} ∪ {R < x 1} ∪ {R < x 2}` (`0 ≤ R`,
`2 R < L`), i.e. near the faces `{x 0 = ±L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}`. **Nothing** is
assumed on the core `{|x 0| ≤ R, x 1 ≤ R, x 2 ≤ R}`, which reaches the two **wedge faces**
`{x 1 = -L/2}` and `{x 2 = -L/2}`.

`wedge_free_collar_patch_dtn_3D_H1`: if the weak `H¹` DtN pairings agree for all `C²` sources `g`
vanishing on `∂Q_L` outside an open `Γ_D` and all `C²` receivers `h` vanishing on `∂Q_L` outside an
open `Γ_N`, where `Γ_D` and `Γ_N` each meet the open front face (they may be tiny or disjoint),
then the pairings agree for **all** `C²` `g, h` that vanish on the two wedge faces.

## Route

`AH65`'s slab argument (`SmallPatchCalderonKnownCollar3D`) restricted to the four collared slabs:
`w = u₁ - u₂ ∈ H¹₀(Q_L)` is harmonic on `{R < x 0}`, `{R < -x 0}`, `{R < x 1}`, `{R < x 2}`; it
vanishes on the front slab from the patch data, then on `{R < x 1}`, `{R < x 2}` and (through
`{R < x 1}`) the back slab, by `faceIso` pullbacks. The final cutoff
`ψ = B(x 0) (1 - B'(x 1)) (1 - B'(x 2))` equals `1` near the core and `0` near the four collared
faces, so `ψ h` has zero trace whenever `h` vanishes on the wedge faces, and `(1 - ψ) h` is
supported where `w = 0`. Separate source and receiver patches follow from the two-pass argument
and the symmetry of the pairing.

## Honest scope

* Conclusion is **data equality only**; no uniqueness is claimed (full-data uniqueness theorems in
  this library need a collar near all six faces).
* The known collar on the four other faces is assumed; the domain is the plain cube (no notch).
* Both patches must meet the open front face.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D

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
open MathlibExt.Analysis.Scattering.SmallPatchCalderonKnownCollar3D
open MathlibExt.Analysis.Scattering.TinyPatchSingleFaceCalderon3D

/-! ## Section 1: Collar, core and wedge-face predicates -/

section Definitions

/-- The unknown core `{|x 0| ≤ R, x 1 ≤ R, x 2 ≤ R}`; it reaches the wedge faces. -/
def WedgeCore3D (R : ℝ) (x : R3) : Prop := |x 0| ≤ R ∧ x 1 ≤ R ∧ x 2 ≤ R

/-- Four-face collar: `A = 1` a.e. where `R < |x 0|`, `R < x 1` or `R < x 2`. -/
def WedgeFreeCollar3D (L R : ℝ) (A : AnisoMatR 3) : Prop :=
  ∀ᵐ x ∂(μBox3 L), (R < |x 0| ∨ R < x 1 ∨ R < x 2) → A x = 1

/-- `φ` vanishes on the two wedge faces `{x 1 = -L/2}` and `{x 2 = -L/2}` of `∂Q_L`. -/
def VanishesOnWedgeFaces3D (L : ℝ) (φ : R3 → ℝ) : Prop :=
  ∀ (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    φ (boxPoint b3 1 (-L / 2) y) = 0 ∧ φ (boxPoint b3 2 (-L / 2) y) = 0

theorem not_wedgeCore3D {R : ℝ} {x : R3} (h : ¬ WedgeCore3D R x) :
    R < |x 0| ∨ R < x 1 ∨ R < x 2 := by
  unfold WedgeCore3D at h
  by_contra hc
  push Not at hc
  exact h ⟨hc.1, hc.2.1, hc.2.2⟩

/-- A function vanishing on `∂Q_L` outside any set vanishes on the wedge faces as soon as that
set misses them; in particular every front-face patch trace vanishes on the wedge faces. -/
theorem vanishesOnWedgeFaces3D_of_vanishesOutsidePatch3D {L a₁ b₁ a₂ b₂ : ℝ} {φ : R3 → ℝ}
    (hφ : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ) : VanishesOnWedgeFaces3D L φ :=
  fun y hy => ⟨(hφ 1 y hy).1, (hφ 2 y hy).1⟩

/-- Every trace vanishing on `∂Q_L` outside a set meeting only the open front face vanishes on
the wedge faces. -/
theorem vanishesOnWedgeFaces3D_of_vanishesOnBdryOutside3D {L : ℝ} {U : Set R3} {φ : R3 → ℝ}
    (hU : ∀ x ∈ U, x 1 ≠ -L / 2 ∧ x 2 ≠ -L / 2)
    (hφ : VanishesOnBdryOutside3D L U φ) : VanishesOnWedgeFaces3D L φ := by
  intro y hy
  have hc : ∀ (i : Fin 3), boxPoint b3 i (-L / 2) y i = -L / 2 := fun i => by
    have h := boxPoint_inner_same b3 i (-L / 2) y
    rwa [show ⟪b3 i, boxPoint b3 i (-L / 2) y⟫ = boxPoint b3 i (-L / 2) y i by
      simp [b3, EuclideanSpace.inner_single_left]] at h
  exact ⟨(hφ 1 y hy).1 fun hm => (hU _ hm).1 (hc 1),
    (hφ 2 y hy).1 fun hm => (hU _ hm).2 (hc 2)⟩

/-- If `A = 1` a.e. on the four-face collar and `gradVec φ = 0` a.e. on the core, then
`h1AnisoBilin L A u (embH1 φ) = h1AnisoBilin L 1 u (embH1 φ)`. -/
theorem h1AnisoBilin_eq_id_of_wedgeFreeCollar {L R : ℝ} (hL : 0 < L)
    {A : AnisoMatR 3} (hA : WedgeFreeCollar3D L R A)
    (u : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hgrad0 : ∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0) :
    h1AnisoBilin L A u (embH1 L hL φ hφ) =
      h1AnisoBilin L (fun _ => 1) u (embH1 L hL φ hφ) := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  have hcoe := (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp
  filter_upwards [hA, hgrad0, hcoe] with x hAx hgx hcx
  have hvec : (fun j : Fin 3 =>
      ((embH1 L hL φ hφ).1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = gradVec φ x := by
    funext j
    change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).toLp (jet4 φ) x) j.succ = _
    rw [hcx]; simp [jet4]
  rw [hvec]
  by_cases hmem : WedgeCore3D R x
  · rw [hgx hmem, Matrix.mulVec_zero, Matrix.mulVec_zero]
  · rw [hAx (not_wedgeCore3D hmem)]

end Definitions

/-! ## Section 2: One-sided upgrade with the four-face collar -/

section Upgrade

/-- **`AH88W` core:** fix `g ∈ C²(ℝ³)`. If `⟨Λ_{A₁} g, φ⟩ = ⟨Λ_{A₂} g, φ⟩` for every `φ ∈ C²`
vanishing outside the front rectangle `{L/2} × (a₁, b₁) × (a₂, b₂)`, then the same holds for every
`h ∈ C²` vanishing on the two wedge faces. -/
theorem weakAnisoDtNPairingMeas_eq_wedge_right_of_patch
    {L R c_min C_max a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁ : WedgeFreeCollar3D L R A₁) (hA₂ : WedgeFreeCollar3D L R A₂)
    {g : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hpatch_eq : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL φ (hφ.of_le (by norm_num)))) :
    ∀ (h : R3 → ℝ) (hh : ContDiff ℝ 2 h), VanishesOnWedgeFaces3D L h →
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
  -- Helper: if `gradVec φ = 0` a.e. on the unknown core, then
  -- `h1AnisoBilin 1 w (embH1 φ) = Λ_{A₁}(g, φ) - Λ_{A₂}(g, φ)`.
  have hbilin_diff : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ),
      (∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ hφ) =
        weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL φ hφ) -
          weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL φ hφ) := fun φ hφ hgr => by
    have hsub := h1AnisoBilin_sub_left_meas hL zero_lt_one hEid u₁ u₂ (embH1 L hL φ hφ)
    have h1e := h1AnisoBilin_eq_id_of_wedgeFreeCollar hL hA₁ u₁ hφ hgr
    have h2e := h1AnisoBilin_eq_id_of_wedgeFreeCollar hL hA₂ u₂ hφ hgr
    rw [hsub, ← h1e, ← h2e]
    rfl
  -- Helper: for any half-space `{s * x j ≤ R}` (`s = ±1`), any `φ ∈ C²` vanishing on `∂Q_L` and
  -- on `{s * x j ≤ R}` gives `h1AnisoBilin 1 w (embH1 φ) = 0`.
  have hharm_half : ∀ (j : Fin 3) (s : ℝ) (_hs : s = 1 ∨ s = -1)
      (_hcore : ∀ x : R3, WedgeCore3D R x → s * x j ≤ R)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, s * x j ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 :=
    fun j s hs hcore φ hφ hbdry hzero => by
      have hgr : ∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0 := by
        filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) hs j hzero] with x hx hc
        exact hx (hcore x hc)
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
      (fun φ hφ hbdry hzero => hharm_half 0 1 (Or.inl rfl)
        (fun x hx => by rw [one_mul]; exact (abs_le.mp hx.1).2) φ hφ hbdry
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
    have hgr : ∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec φ x = 0 := by
      filter_upwards [ae_gradVec_zero_of_zero_halfspace (L := L) (Or.inl rfl) 0 hφ_half]
        with x hx hc
      exact hx (by rw [one_mul]; exact (abs_le.mp hc.1).2)
    have hφ_patch : VanishesOutsidePatch3D L a₁ b₁ a₂ b₂ φ :=
      vanishesOutsidePatch3D_separable (by linarith) ha₁ hb₁ ha₂ hb₂ hχ0 hη₁0 hη₂0
    rw [hbilin_diff φ (hφ2.of_le (by norm_num)) hgr,
      hpatch_eq φ hφ2 hφ_patch, sub_self]
  -- Step 2: Generic face-propagation helper using `pullbackH1Face` +
  -- `front_slab_vanish_of_subbox_zero`!
  let R₁ : ℝ := (R + L / 2) / 2
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  have hface_harm : ∀ (j : Fin 3) (σ : Bool)
      (_hjσ : ∀ x : R3, WedgeCore3D R x → (if !σ then (-1 : ℝ) else 1) * x j ≤ R)
      (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ),
      VanishesBoxBdryR L φ → (∀ x : R3, x 0 ≤ R → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j σ w)
        (embH1 L hL φ (hφ.of_le (by norm_num))) = 0 := fun j σ hjσ φ hφ hbdry hzero => by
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
    exact hharm_half j s hs hjσ ψ hψ2 hψ_bdry hψ_zero
  -- Helper: pull `w0 = 0` a.e. on `S_target` back to `pullbackH1Face j σ w = 0` a.e. on `Bbox`,
  -- then push forward `pullbackH1Face j σ w = 0` a.e. on `S_front` back to `w0 = 0` a.e. on
  -- `{x ∈ Q_L | R < sgn(σ) * x j}`!
  have hprop_face : ∀ (j : Fin 3) (σ : Bool)
      (_hjσ : ∀ x : R3, WedgeCore3D R x → (if !σ then (-1 : ℝ) else 1) * x j ≤ R)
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
    fun j σ hjσ a₁' b₁' a₂' b₂' ha₁' h1' hb₁' ha₂' h2' hb₂' S_src hS_meas hS_sub hvan_src
      hmap_sub => by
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
        (hface_harm j σ hjσ) hvol_B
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
    have h := hprop_face 1 true (fun x hx => by simpa using hx.2.1) R (L / 2) (-L / 2) (L / 2)
      hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 1 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 1 true x 0; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  have hvan_2_pos : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < x 2})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 2 true (fun x hx => by simpa using hx.2.2) (-L / 2) (L / 2) R (L / 2)
      le_rfl (by linarith) le_rfl hR_lo hR_hi
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 0}) hSfront_meas Set.inter_subset_left hvan_front
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 2 true x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            hx1 ⟨by linarith [hx2.1], hx2.2⟩),
          by change R < faceIso 2 true x 0; rw [faceIso_apply]; simp [hx2.1]⟩)
    simpa using h
  have hS1pos_meas : MeasurableSet (boxSetND b3 L ∩ {x : R3 | R < x 1}) :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).measurableSet
  have hvan_0_neg : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R < -x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
    have h := hprop_face 0 false
      (fun x hx => by change (-1 : ℝ) * x 0 ≤ R; linarith [(abs_le.mp hx.1).1])
      R (L / 2) (-L / 2) (L / 2) hR_lo hR_hi le_rfl le_rfl (by linarith)
      le_rfl (boxSetND b3 L ∩ {x : R3 | R < x 1}) hS1pos_meas Set.inter_subset_left hvan_1_pos
      (fun x hx0 hx1 hx2 =>
        ⟨hface_box 0 false x (hopen_of_coords x
            ⟨by dsimp only [R₁] at hx0; linarith [hx0.1], hx0.2⟩
            ⟨by linarith [hx1.1], hx1.2⟩ hx2),
          by change R < faceIso 0 false x 1; rw [faceIso_apply]; simp [hx1.1]⟩)
    simpa using h
  -- Combine the 4 collared slabs.
  have hvan_collar : ∀ᵐ x ∂(μBox3 L),
      (R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2) →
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
    have h2p := to_imp (isOpen_lt continuous_const
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous).measurableSet hvan_2_pos
    filter_upwards [h0p, h0n, h1p, h2p] with x f0p f0n f1p f2p hor
    rcases hor with h | h | h | h
    · exact f0p h
    · exact f0n h
    · exact f1p h
    · exact f2p h
  -- One-sided cutoff `ψ = B(x 0) (1 - B'(x 1)) (1 - B'(x 2))`.
  intro h hh hwedge
  let R' : ℝ := (R + R₁) / 2
  have hR'_pos : 0 < R' := by dsimp only [R', R₁]; linarith
  have hR'_lt : R' < R₁ := by dsimp only [R', R₁]; linarith
  have hR_lt_R' : R < R' := by dsimp only [R', R₁]; linarith
  let B : ContDiffBump (0 : ℝ) := ⟨R', R₁, hR'_pos, hR'_lt⟩
  let B' : ContDiffBump (R₁ + L) := ⟨L, L + R₁ - R', hL, by linarith⟩
  -- `B' = 0` on `(-∞, R']` and `B' = 1` on `[R₁, L/2]`.
  have hB'_zero : ∀ t : ℝ, t ≤ R' → B' t = 0 := fun t ht => by
    refine B'.zero_of_le_dist ?_
    change L + R₁ - R' ≤ dist t (R₁ + L)
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  have hB'_one : B' (L / 2) = 1 := by
    refine B'.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (by linarith)]
    change -(L / 2 - (R₁ + L)) ≤ L
    linarith
  let ψ : R3 → ℝ := fun x => B (x 0) * (1 - B' (x 1)) * (1 - B' (x 2))
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    (((B.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (contDiff_const.sub
        ((B'.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff))).mul
      (contDiff_const.sub
        ((B'.contDiff (n := 2)).comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff))
  let h_col : R3 → ℝ := fun x => (1 - ψ x) * h x
  have hhcol_c2 : ContDiff ℝ 2 h_col := (contDiff_const.sub hψ_c2).mul hh
  have hhcol_c1 : ContDiff ℝ 1 h_col := hhcol_c2.of_le (by norm_num)
  have hdiff_c2 : ContDiff ℝ 2 (fun x => h x - h_col x) := hh.sub hhcol_c2
  have hcoord : ∀ (m : Fin 3) (r : ℝ) (y : Fin 2 → ℝ), boxPoint b3 m r y m = r := fun m r y => by
    have h' := boxPoint_inner_same b3 m r y
    rwa [show ⟪b3 m, boxPoint b3 m r y⟫ = boxPoint b3 m r y m by
      simp [b3, EuclideanSpace.inner_single_left]] at h'
  have hB_edge : ∀ r : ℝ, (r = L / 2 ∨ r = -L / 2) → B r = 0 := fun r hr => by
    refine B.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero]
    change R₁ ≤ |r|
    rcases hr with rfl | rfl
    · rw [abs_of_pos (by linarith)]; exact hR₁_lt.le
    · rw [abs_of_neg (by linarith)]; linarith
  have hdiff_bdry : VanishesBoxBdryR L (fun x => h x - h_col x) := fun m y hy => by
    have hform : ∀ x : R3, h x - h_col x = ψ x * h x := fun x => by dsimp only [h_col]; ring
    simp only [hform]
    fin_cases m
    · constructor
      · change B (boxPoint b3 0 (L / 2) y 0) * _ * _ * _ = 0
        rw [hcoord 0, hB_edge _ (Or.inl rfl)]; ring
      · change B (boxPoint b3 0 (-L / 2) y 0) * _ * _ * _ = 0
        rw [hcoord 0, hB_edge _ (Or.inr rfl)]; ring
    · constructor
      · change _ * (1 - B' (boxPoint b3 1 (L / 2) y 1)) * _ * _ = 0
        rw [hcoord 1, hB'_one]; ring
      · change ψ (boxPoint b3 1 (-L / 2) y) * h (boxPoint b3 1 (-L / 2) y) = 0
        rw [(hwedge y hy).1, mul_zero]
    · constructor
      · change _ * _ * (1 - B' (boxPoint b3 2 (L / 2) y 2)) * _ = 0
        rw [hcoord 2, hB'_one]; ring
      · change ψ (boxPoint b3 2 (-L / 2) y) * h (boxPoint b3 2 (-L / 2) y) = 0
        rw [(hwedge y hy).2, mul_zero]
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
  -- On the open region `V = {|x 0| < R', x 1 < R', x 2 < R'}` (containing the core), `h_col = 0`.
  let V : Set R3 := {x : R3 | |x 0| < R' ∧ x 1 < R' ∧ x 2 < R'}
  have hV_open : IsOpen V :=
    (isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.abs)
      continuous_const).inter
      ((isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous continuous_const).inter
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous continuous_const))
  have hhcol_V : ∀ x ∈ V, h_col x = 0 := fun x hx => by
    have hB0 : B (x 0) = 1 := B.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx.1.le)
    dsimp only [h_col, ψ]
    rw [hB0, hB'_zero _ hx.2.1.le, hB'_zero _ hx.2.2.le]; ring
  have hgrad_V : ∀ x ∈ V, gradVec h_col x = 0 := fun x hx => by
    have hev : h_col =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hV_open.mem_nhds hx) hhcol_V
    have hfd : fderiv ℝ h_col x = 0 := by rw [hev.fderiv_eq]; simp
    funext m; unfold gradVec; rw [hfd]; simp
  have hlap_V : ∀ x ∈ V,
      ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 := fun x hx => by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hev : (fun z => gradVec h_col z j) =ᶠ[𝓝 x] (0 : R3 → ℝ) :=
      Filter.eventually_of_mem (hV_open.mem_nhds hx) fun z hz => by
        dsimp only; rw [hgrad_V z hz]; rfl
    have hfd : fderiv ℝ (fun z => gradVec h_col z j) x = 0 := by rw [hev.fderiv_eq]; simp
    change fderiv ℝ (fun z => gradVec h_col z j) x (EuclideanSpace.single j (1 : ℝ)) = 0
    rw [hfd]; simp
  have hcore_sub_V : ∀ x : R3, WedgeCore3D R x → x ∈ V := fun x hx =>
    ⟨lt_of_le_of_lt hx.1 hR_lt_R', lt_of_le_of_lt hx.2.1 hR_lt_R',
      lt_of_le_of_lt hx.2.2 hR_lt_R'⟩
  have hgrad_core : ∀ᵐ x ∂(μBox3 L), WedgeCore3D R x → gradVec h_col x = 0 :=
    Eventually.of_forall fun x hx => hgrad_V x (hcore_sub_V x hx)
  have hdiff0 : weakAnisoDtNPairingMeas hL hc_min hE₁ eg (embH1 L hL h_col hhcol_c1) -
      weakAnisoDtNPairingMeas hL hc_min hE₂ eg (embH1 L hL h_col hhcol_c1) = 0 := by
    rw [← hbilin_diff h_col hhcol_c1 hgrad_core,
      h10_green_laplacian_free_test hL hw_H10 hhcol_c2]
    suffices hint0 : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        ∑ j : Fin 3, gradVec (fun z => gradVec h_col z j) x j = 0 by
      rw [hint0, neg_zero]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hvan_collar] with x hx
    simp only [Pi.zero_apply]
    by_cases hxV : x ∈ V
    · rw [hlap_V x hxV, mul_zero]
    · have hor : R < x 0 ∨ R < -x 0 ∨ R < x 1 ∨ R < x 2 := by
        simp only [V, Set.mem_ofPred_eq, not_and_or, not_lt] at hxV
        rcases hxV with h0 | h1x | h2x
        · rcases lt_or_ge (x 0) 0 with hn | hp
          · rw [abs_of_neg hn] at h0; exact Or.inr (Or.inl (by linarith))
          · rw [abs_of_nonneg hp] at h0; exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
      rw [hx hor, zero_mul]
  exact sub_eq_zero.mp hdiff0

end Upgrade

/-! ## Section 3: Separate source and receiver patches -/

section Main

/-- **`AH88W` main theorem:** four-face collar, separate open source patch `Γ_D` and receiver
patch `Γ_N` (each meeting the open front face; tiny or disjoint allowed). Equal patch data
`(Γ_D, Γ_N)` gives equal pairings for all `C²` `g, h` vanishing on the two wedge faces. -/
theorem wedge_free_collar_patch_dtn_3D_H1
    {L R c_min C_max : ℝ} (hL : 0 < L) (hR : 0 ≤ R) (hRL : 2 * R < L) (hc_min : 0 < c_min)
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN)
    {pD pN : R3} (hpD : pD ∈ ΓD) (hpN : pN ∈ ΓN)
    (hpD' : pD ∈ OpenFrontFace3D L) (hpN' : pN ∈ OpenFrontFace3D L)
    {A₁ A₂ : AnisoMatR 3}
    (hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁)
    (hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂)
    (hA₁ : WedgeFreeCollar3D L R A₁) (hA₂ : WedgeFreeCollar3D L R A₂)
    (hdata : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num)))) :
    ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnWedgeFaces3D L g → VanishesOnWedgeFaces3D L h →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) := by
  obtain ⟨a₁, b₁, a₂, b₂, ha₁, h1, hb₁, ha₂, h2, hb₂, hrectN⟩ :=
    exists_front_rect_subset_of_isOpen hNo hpN hpN'
  obtain ⟨c₁, d₁, c₂, d₂, hc₁, h1', hd₁, hc₂, h2', hd₂, hrectD⟩ :=
    exists_front_rect_subset_of_isOpen hDo hpD hpD'
  -- Pass 1: sources on `Γ_D`, receivers upgraded from the `Γ_N` rectangle to the wedge class.
  have hpass1 : ∀ (g h : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hh : ContDiff ℝ 2 h),
      VanishesOnBdryOutside3D L ΓD g → VanishesOnWedgeFaces3D L h →
      weakAnisoDtNPairingMeas hL hc_min hE₁
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) =
        weakAnisoDtNPairingMeas hL hc_min hE₂
          (embH1 L hL g (hg.of_le (by norm_num)))
          (embH1 L hL h (hh.of_le (by norm_num))) :=
    fun g h hg hh hgD hhw =>
      weakAnisoDtNPairingMeas_eq_wedge_right_of_patch hL hR hRL hc_min ha₁ h1 hb₁ ha₂ h2 hb₂
        hE₁ hE₂ hA₁ hA₂ hg
        (fun φ hφ hφP => hdata g φ hg hφ hgD
          (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrectN hφP)) h hh hhw
  -- Pass 2: any wedge-class source; the `Γ_D` rectangle in the right slot via symmetry.
  intro g h hg hh hgw hhw
  refine weakAnisoDtNPairingMeas_eq_wedge_right_of_patch hL hR hRL hc_min hc₁ h1' hd₁ hc₂ h2' hd₂
    hE₁ hE₂ hA₁ hA₂ hg (fun φ hφ hφP => ?_) h hh hhw
  rw [weakAnisoDtNPairingMeas_symm hL hc_min hE₁, weakAnisoDtNPairingMeas_symm hL hc_min hE₂]
  exact hpass1 φ g hφ hg (vanishesOnBdryOutside3D_of_vanishesOutsidePatch3D hrectD hφP) hgw

end Main

end MathlibExt.Analysis.Scattering.WedgeFreeCollarPatchCalderon3D
