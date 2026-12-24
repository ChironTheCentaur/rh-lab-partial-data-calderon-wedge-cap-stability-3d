/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
public import PartialDataCalderonWedgeCapStability3D

/-!
# Solution: Partial-Data 3D Calderón — Disjoint Tiny Patches, Plane+Cap Geometry, Log-Log Stability & Spherical Isakov
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace PartialDataCalderonWedgeCapStability3DChallenge
open MeasureTheory Metric Set Matrix FourierTransform
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

noncomputable def isoMat3 (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun x => γ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)

def mkR3 (x y z : ℝ) : R3 := WithLp.toLp 2 ![x, y, z]

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def closedBox3 (L : ℝ) : Set R3 :=
  boxCoordEquiv b3 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-L / 2) (L / 2))
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

def VanishesOnBdryOutside3D (L : ℝ) (U : Set R3) (φ : R3 → ℝ) : Prop :=
  ∀ (i : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    (boxPoint b3 i (-L / 2) y ∉ U → φ (boxPoint b3 i (-L / 2) y) = 0) ∧
    (boxPoint b3 i (L / 2) y ∉ U → φ (boxPoint b3 i (L / 2) y) = 0)

def OpenFrontFace3D (L : ℝ) : Set R3 :=
  {x : R3 | x 0 = L / 2 ∧ |x 1| < L / 2 ∧ |x 2| < L / 2}

def HasWedgeCollar (L δ : ℝ) (γ : R3 → ℝ) : Prop :=
  ∀ x : R3, -L / 2 ≤ x 1 → -L / 2 ≤ x 2 →
    (L / 2 - δ ≤ |x 0| ∨ L / 2 - δ ≤ x 1 ∨ L / 2 - δ ≤ x 2) → γ x = 1

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

def HasEqualWeakH1PatchAnisoDtN (L : ℝ) (ΓD ΓN : Set R3) (A₁ A₂ : AnisoMatR 3) : Prop :=
  ∀ (g h : R3 → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 2 h →
    VanishesOnBdryOutside3D L ΓD g → VanishesOnBdryOutside3D L ΓN h →
    ∀ (G H U₁ U₂ : H1Ambient L), IsH1Jet L g G → IsH1Jet L h H →
      IsWeakH1AnisoHarmonic L A₁ U₁ → U₁ - G ∈ H10Box3 L →
      IsWeakH1AnisoHarmonic L A₂ U₂ → U₂ - G ∈ H10Box3 L →
      h1AnisoBilin L A₁ U₁ H = h1AnisoBilin L A₂ U₂ H

noncomputable def invFactor (p : R3) (r : ℝ) (x : R3) : ℝ := (r / dist x p) ^ 2
noncomputable def capPole (ρ : ℝ) : R3 := EuclideanSpace.single 2 ρ
noncomputable def capPlaneLevel (ρ r : ℝ) : ℝ := ρ - r ^ 2 / (2 * ρ)
noncomputable def capShift (ρ r L b₀ : ℝ) : R3 := mkR3 b₀ (L / 2) (capPlaneLevel ρ r + L / 2)
noncomputable def capMap (ρ r L b₀ : ℝ) (z : R3) : R3 :=
  EuclideanGeometry.inversion (capPole ρ) r (z + capShift ρ r L b₀)
def capNbhd (ρ r L b₀ : ℝ) : Set R3 := capMap ρ r L b₀ '' ball (0 : R3) L
def cubeFaces (L : ℝ) : Set R3 :=
  {x | ∃ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L ∧
    (x = boxPoint b3 j (L / 2) y ∨ x = boxPoint b3 j (-L / 2) y)}
def capDomain (ρ r L b₀ : ℝ) : Set R3 := capMap ρ r L b₀ '' boxSetND b3 L
def capBoundary (ρ r L b₀ : ℝ) : Set R3 := capMap ρ r L b₀ '' cubeFaces L
def capFrontFace (ρ r L b₀ : ℝ) : Set R3 := capMap ρ r L b₀ '' OpenFrontFace3D L
noncomputable def capVarQuad (S Bd : Set R3) (γ g : R3 → ℝ) : ℝ :=
  sInf {E : ℝ | ∃ e : R3 → ℝ, ContDiff ℝ 2 e ∧ (∀ x ∈ Bd, e x = 0) ∧
    E = ∫ x in S, γ x * ⟪gradient (g + e) x, gradient (g + e) x⟫}
noncomputable def capVarPair (S Bd : Set R3) (γ g φ : R3 → ℝ) : ℝ :=
  (capVarQuad S Bd γ (g + φ) - capVarQuad S Bd γ (g - φ)) / 4

noncomputable def liouvillePotentialReal (γ : R3 → ℝ) (x : R3) : ℂ :=
  Laplacian.laplacian (fun y => ((Real.sqrt (γ y) : ℝ) : ℂ)) x / ((Real.sqrt (γ x) : ℝ) : ℂ)

noncomputable abbrev μDom (Ω : Set R3) : Measure R3 := volume.restrict Ω
noncomputable abbrev H1DomAmbient (Ω : Set R3) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μDom Ω)

def H1DomSet (Ω : Set R3) : Set (H1DomAmbient Ω) :=
  { U : H1DomAmbient Ω |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → HasCompactSupport φ → tsupport φ ⊆ Ω → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μDom Ω) = 0 }

def H10DomSet (Ω : Set R3) : Set (H1DomAmbient Ω) :=
  closure { U : H1DomAmbient Ω |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ HasCompactSupport e ∧ tsupport e ⊆ Ω ∧
      (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e }

def H10DomOffSet (Ω Γ : Set R3) : Set (H1DomAmbient Ω) :=
  closure (Submodule.span ℝ { U : H1DomAmbient Ω |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ Disjoint (tsupport e) Γ ∧
      (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e } : Set (H1DomAmbient Ω))

noncomputable def schrodBilinDom (Ω : Set R3) (q : R3 → ℝ) (U V : H1DomAmbient Ω) : ℝ :=
  ∫ x, (∑ i : Fin 3, (U x : EuclideanSpace ℝ (Fin 4)) i.succ *
          (V x : EuclideanSpace ℝ (Fin 4)) i.succ) ∂(μDom Ω) +
  ∫ x, (U x : EuclideanSpace ℝ (Fin 4)) 0 * (q x * (V x : EuclideanSpace ℝ (Fin 4)) 0) ∂(μDom Ω)

def IsSchrodWellPosedDom (Ω : Set R3) (q : R3 → ℝ) : Prop :=
  ∀ F : H1DomAmbient Ω, ∃! W ∈ H10DomSet Ω,
    ∀ V ∈ H10DomSet Ω, schrodBilinDom Ω q W V = ⟪F, V⟫

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j
    exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]
          ext x
          constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V
    constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

end H1Bridge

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
    (hdata : HasEqualWeakH1PatchAnisoDtN L ΓD ΓN (isoMat3 γ₁) (isoMat3 γ₂)) :
    ∀ x ∈ closedBox3 L, γ₁ x = γ₂ x := by
  refine MathlibExt.Analysis.Scattering.TinyPatchTwoFaceNoCollarCalderon3D.tiny_patch_two_face_no_collar_calderon_3D_H1
    hL hδ hδL hc_min hc_le hγ₁ hγ₂ hbnd₁ hbnd₂ hnd1₁ hnd2₁ hcol₁ hnd1₂ hnd2₂ hcol₂
    hDo hNo hpD hpN hpD' hpN' ?_
  intro g h hg hh hvg hvh
  let G := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL g (hg.of_le (by norm_num))
  let H := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL h (hh.of_le (by norm_num))
  let hc₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁.continuous
  let hc₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂.continuous
  let hE₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁
  let hE₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂
  let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hc₁ hE₁ G
  let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hc₂ hE₂ G
  have h1 := hdata g h hg hh hvg hvh G.1 H.1 U₁.1 U₂.1
    (isH1Jet_embH1 hL (hg.of_le (by norm_num)))
    (isH1Jet_embH1 hL (hh.of_le (by norm_num)))
    ((isWeakH1AnisoHarmonic_iff hL _ U₁.1).mpr ⟨U₁.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hc₁ hE₁ G⟩)
    ((mem_H10Box3_iff hL (U₁.1 - G.1)).mpr ⟨(U₁ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hc₁ hE₁ G⟩)
    ((isWeakH1AnisoHarmonic_iff hL _ U₂.1).mpr ⟨U₂.2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hc₂ hE₂ G⟩)
    ((mem_H10Box3_iff hL (U₂.1 - G.1)).mpr ⟨(U₂ - G).2,
      MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hc₂ hE₂ G⟩)
  exact h1

theorem plane_cap_tiny_patch_calderon_3D_interior {s r L δ b₀ : ℝ} (hs : 0 < s) (hr : r ≠ 0)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hplane₁ : ∀ x ∈ capNbhd (-s) r L b₀, x 1 = 0 → fderiv ℝ γ₁ x (EuclideanSpace.single 1 1) = 0)
    (hplane₂ : ∀ x ∈ capNbhd (-s) r L b₀, x 1 = 0 → fderiv ℝ γ₂ x (EuclideanSpace.single 1 1) = 0)
    (hrobin₁ : ∀ x ∈ capNbhd (-s) r L b₀, ‖x‖ = s → fderiv ℝ γ₁ x x = -γ₁ x)
    (hrobin₂ : ∀ x ∈ capNbhd (-s) r L b₀, ‖x‖ = s → fderiv ℝ γ₂ x x = -γ₂ x)
    (hcol₁ : ∀ z ∈ ball (0 : R3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₁ (capMap (-s) r L b₀ z) = invFactor (capPole (-s)) r (capMap (-s) r L b₀ z))
    (hcol₂ : ∀ z ∈ ball (0 : R3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₂ (capMap (-s) r L b₀ z) = invFactor (capPole (-s)) r (capMap (-s) r L b₀ z))
    {ΓD ΓN : Set R3} (hDo : IsOpen ΓD) (hNo : IsOpen ΓN) {xD xN : R3}
    (hxD : xD ∈ ΓD) (hxN : xN ∈ ΓN)
    (hxD' : xD ∈ capFrontFace (-s) r L b₀) (hxN' : xN ∈ capFrontFace (-s) r L b₀)
    (hdata : ∀ g φ : R3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capBoundary (-s) r L b₀, x ∉ ΓD → g x = 0) →
      (∀ x ∈ capBoundary (-s) r L b₀, x ∉ ΓN → φ x = 0) →
      capVarPair (capDomain (-s) r L b₀) (capBoundary (-s) r L b₀) γ₁ g φ =
        capVarPair (capDomain (-s) r L b₀) (capBoundary (-s) r L b₀) γ₂ g φ) :
    ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x :=
  MathlibExt.Analysis.Scattering.PlaneCapTinyPatchCalderon3D.plane_cap_tiny_patch_calderon_3D_interior
    hs hr hL hδ hδL hb hγ₁ hγ₂ hpos₁ hpos₂ hplane₁ hplane₂ hrobin₁ hrobin₂ hcol₁ hcol₂
    hDo hNo hxD hxN hxD' hxN' hdata

private lemma patchTest_vanishes_outside_front {R L : ℝ} (hR : 0 < R) (hRL : 2 * R < L)
    {y₀ : ℝ × ℝ} {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit L R)
    (hy1 : |y₀.1| ≤ MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₃ L R)
    (hy2 : |y₀.2| ≤ MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₃ L R) :
    VanishesOnBdryOutside3D L (OpenFrontFace3D L)
      (MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest L
        (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) y₀ r) := by
  have hu : 0 < MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit L R :=
    MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit_pos hRL
  have hR0lt : MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R < L / 2 :=
    MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀_lt hRL
  have hzero_y1 : ∀ x : R3, |x 1| = L / 2 →
      MathlibExt.Analysis.Scattering.SlabFacePairing3D.bumpTest r y₀.1 (x 1) = 0 := fun x hx => by
    unfold MathlibExt.Analysis.Scattering.SlabFacePairing3D.bumpTest
    rw [MathlibExt.Analysis.Scattering.SlabFacePairing3D.unitBump_eq_zero]
    · ring
    · rw [abs_mul, abs_inv, abs_of_pos hr0, inv_mul_eq_div, one_le_div hr0]
      have htri : |x 1| - |y₀.1| ≤ |x 1 - y₀.1| := abs_sub_abs_le_abs_sub _ _
      unfold MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₃ at hy1
      unfold MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit at hy1 hr
      linarith
  have hzero_y2 : ∀ x : R3, |x 2| = L / 2 →
      MathlibExt.Analysis.Scattering.SlabFacePairing3D.bumpTest r y₀.2 (x 2) = 0 := fun x hx => by
    unfold MathlibExt.Analysis.Scattering.SlabFacePairing3D.bumpTest
    rw [MathlibExt.Analysis.Scattering.SlabFacePairing3D.unitBump_eq_zero]
    · ring
    · rw [abs_mul, abs_inv, abs_of_pos hr0, inv_mul_eq_div, one_le_div hr0]
      have htri : |x 2| - |y₀.2| ≤ |x 2 - y₀.2| := abs_sub_abs_le_abs_sub _ _
      unfold MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₃ at hy2
      unfold MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit at hy2 hr
      linarith
  have hcoord : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ),
      boxPoint b3 j t y j = t := fun j t y => by
    have h : ⟪b3 j, boxPoint b3 j t y⟫ = t := by
      change ⟪b3 j, b3.repr.symm (WithLp.toLp 2 (j.insertNth t y))⟫ = t
      rw [← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      simp [Fin.insertNth_apply_same]
    simpa [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using h
  have hother : ∀ (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) (k : Fin 2),
      boxPoint b3 j t y (j.succAbove k) = y k := fun j t y k => by
    have h : ⟪b3 (j.succAbove k), boxPoint b3 j t y⟫ = y k := by
      change ⟪b3 (j.succAbove k), b3.repr.symm (WithLp.toLp 2 (j.insertNth t y))⟫ = y k
      rw [← b3.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
      simp [Fin.insertNth_apply_succAbove]
    simpa [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] using h
  have hpt : ∀ x : R3, (x 0 = -L / 2 ∨ |x 1| = L / 2 ∨ |x 2| = L / 2) →
      MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest L
        (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) y₀ r x = 0 := by
    intro x hx
    rcases hx with h0 | h1 | h2
    · exact MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest_eq_zero hR0lt y₀ r (by
        unfold MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀; linarith)
    · unfold MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest
      rw [hzero_y1 x h1]; ring
    · unfold MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest
      rw [hzero_y2 x h2]; ring
  intro i y hy
  have hL : 0 < L := by linarith
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · constructor
    · intro _
      exact hpt _ (Or.inl (hcoord 0 (-L / 2) y))
    · intro hnot
      have h0 : boxPoint b3 0 (L / 2) y 0 = L / 2 := hcoord 0 (L / 2) y
      have h1 : boxPoint b3 0 (L / 2) y 1 = y 0 := hother 0 (L / 2) y 0
      have h2 : boxPoint b3 0 (L / 2) y 2 = y 1 := hother 0 (L / 2) y 1
      have hy0 := hy 0 (mem_univ _)
      have hy1' := hy 1 (mem_univ _)
      have hle1 : |y 0| ≤ L / 2 := abs_le.mpr ⟨by linarith [hy0.1], hy0.2⟩
      have hle2 : |y 1| ≤ L / 2 := abs_le.mpr ⟨by linarith [hy1'.1], hy1'.2⟩
      by_cases h1lt : |y 0| < L / 2
      · by_cases h2lt : |y 1| < L / 2
        · exact absurd ⟨h0, by rwa [h1], by rwa [h2]⟩ hnot
        · exact hpt _ (Or.inr (Or.inr (by rw [h2]; exact le_antisymm hle2 (not_lt.mp h2lt))))
      · exact hpt _ (Or.inr (Or.inl (by rw [h1]; exact le_antisymm hle1 (not_lt.mp h1lt))))
  · constructor
    · intro _
      exact hpt _ (Or.inr (Or.inl (by rw [hcoord 1 (-L / 2) y, neg_div, abs_neg, abs_of_pos (by linarith)])))
    · intro _
      exact hpt _ (Or.inr (Or.inl (by rw [hcoord 1 (L / 2) y, abs_of_pos (by linarith)])))
  · constructor
    · intro _
      exact hpt _ (Or.inr (Or.inr (by rw [hcoord 2 (-L / 2) y, neg_div, abs_neg, abs_of_pos (by linarith)])))
    · intro _
      exact hpt _ (Or.inr (Or.inr (by rw [hcoord 2 (L / 2) y, abs_of_pos (by linarith)])))

theorem single_face_loglog_stability_3D_H1 {X : Set R3} (hX : MeasurableSet X)
    {R L c_min C_max M₁ M α S_H : ℝ}
    (hR : 0 < R) (hXsub : X ⊆ closedBall (0 : R3) R) (hRL : 2 * R < L)
    (hc_min : 0 < c_min) (hc_le : c_min ≤ C_max)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hα : 0 < α) (hSH : 0 ≤ S_H) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ε₀ < 1 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < ε₀ →
      ∀ {γ₁ γ₂ : R3 → ℝ}, ContDiff ℝ 2 γ₁ → ContDiff ℝ 2 γ₂ →
        (∀ x, 0 < γ₁ x) → (∀ x, 0 < γ₂ x) →
        tsupport (fun x => γ₁ x - 1) ⊆ X → tsupport (fun x => γ₂ x - 1) ⊆ X →
        (∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) → (∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) →
        (∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₁ x (b3 j)| ≤ M₁) →
        (∀ x ∈ boxSetND b3 L, ∀ j : Fin 3, |fderiv ℝ γ₂ x (b3 j)| ≤ M₁) →
        (∀ x, ‖liouvillePotentialReal γ₁ x‖ ≤ M) → (∀ x, ‖liouvillePotentialReal γ₂ x‖ ≤ M) →
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2) volume →
        (∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₁) ζ‖ ^ 2 ≤ S_H ^ 2) →
        Integrable (fun ζ : R3 => ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2) volume →
        (∫ ζ : R3, ‖ζ‖ ^ (2 * α) * ‖𝓕 (liouvillePotentialReal γ₂) ζ‖ ^ 2 ≤ S_H ^ 2) →
        (∀ (G : H1Ambient L), G ∈ H1Box3 L →
          ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesOnBdryOutside3D L (OpenFrontFace3D L) φ →
          ∀ (Φ U₁ U₂ : H1Ambient L), IsH1Jet L φ Φ →
            IsWeakH1AnisoHarmonic L (isoMat3 γ₁) U₁ → U₁ - G ∈ H10Box3 L →
            IsWeakH1AnisoHarmonic L (isoMat3 γ₂) U₂ → U₂ - G ∈ H10Box3 L →
            |h1AnisoBilin L (isoMat3 γ₁) U₁ Φ - h1AnisoBilin L (isoMat3 γ₂) U₂ Φ| ≤ ε * ‖G‖ * ‖Φ‖) →
        Real.sqrt (∫ x in boxSetND b3 L, (γ₁ x - γ₂ x) ^ 2) ≤
          C * Real.log (Real.log (1 / ε)) ^ (-(2 * α / (2 * α + 3))) := by
  have hL : 0 < L := by linarith
  set μ : ℝ := 1
  set K_loss := MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.singleFaceLossConst L R c_min C_max μ
  set A_small := max (8 * L) (max (16 * L ^ 2 * M / Real.pi)
    ((32 * Real.pi * L) ^ ((2 * α + 3) / (2 * α + 1))))
  set T : ℝ := max 1 (max (2 * Real.log K_loss / μ) (2 * A_small / μ))
  have hTpos : 0 < T := lt_of_lt_of_le one_pos (le_max_left _ _)
  set fc := MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRateConst L R
  have hfc : 0 < fc :=
    MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRateConst_pos hL hRL
  set u := MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit L R
  have hu : 0 < u :=
    MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit_pos hRL
  set capC : ℝ := MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D.capConst 2
    (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontD L R)
    (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontK₁ L R)
    (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontVol L R
      (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₂ L R))
  set B_cap : ℝ := max (|capC| + 1) 1
  have hBcap : 0 < B_cap := lt_of_lt_of_le one_pos (le_max_right _ _)
  set δ_rate : ℝ := min 1 (min ((u / 4) ^ 2) (1 / B_cap ^ 2))
  have hδrate : 0 < δ_rate := lt_min one_pos (lt_min (by positivity) (by positivity))
  set ε₁ : ℝ := Real.exp (-Real.exp T)
  set ε₂ : ℝ := (δ_rate / fc) ^ 4
  set ε₀ : ℝ := min (1 / 2) (min ε₁ ε₂)
  have hε₁_pos : 0 < ε₁ := Real.exp_pos _
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (lt_min hε₁_pos hε₂_pos)
  have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set C_out := max 1 (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.endToEndCalderonLogConst3D
    L c_min C_max M₁ M S_H * (μ / 2) ^ (-(2 * α / (2 * α + 3))))
  refine ⟨C_out, ε₀, lt_of_lt_of_le one_pos (le_max_left _ _), hε₀_pos, hε₀_lt1, ?_⟩
  intro ε hε0 hεlt γ₁ γ₂ hγ₁ hγ₂ hγ₁p hγ₂p hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂
    hq₁ hq₂ hsob₁i hsob₁l hsob₂i hsob₂l hdata
  have hε1 : ε < 1 := lt_trans hεlt hε₀_lt1
  have hε_le1 : ε ≤ ε₁ := (le_of_lt hεlt).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_le2 : ε ≤ ε₂ := (le_of_lt hεlt).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1div : Real.exp (Real.exp T) ≤ 1 / ε := by
    rw [le_div_iff₀ hε0]
    have hmul : Real.exp (Real.exp T) * ε₁ = 1 := by
      unfold ε₁; rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (Real.exp T)]
  have hlog1 : Real.exp T ≤ Real.log (1 / ε) := by
    have := Real.log_le_log (Real.exp_pos _) h1div
    rwa [Real.log_exp] at this
  have hlog2 : T ≤ Real.log (Real.log (1 / ε)) := by
    have := Real.log_le_log (Real.exp_pos _) hlog1
    rwa [Real.log_exp] at this
  have hLL : 0 < Real.log (Real.log (1 / ε)) := lt_of_lt_of_le hTpos hlog2
  have hbig : 2 * Real.log K_loss / μ ≤ Real.log (Real.log (1 / ε)) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hlog2
  have hsmall : A_small ≤ μ / 2 * Real.log (Real.log (1 / ε)) := by
    have hT2 : 2 * A_small / μ ≤ Real.log (Real.log (1 / ε)) :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlog2
    simp only [μ] at hT2 ⊢; linarith
  have hfr_le : MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRate L R ε ≤ δ_rate := by
    unfold MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRate
    have hpow : ε ^ (1 / 4 : ℝ) ≤ δ_rate / fc := by
      have h1 : ε ^ (1 / 4 : ℝ) ≤ ε₂ ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow hε0.le hε_le2 (by norm_num)
      have h2 : ε₂ ^ (1 / 4 : ℝ) = δ_rate / fc := by
        unfold ε₂
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h2] at h1
    calc fc * ε ^ (1 / 4 : ℝ) ≤ fc * (δ_rate / fc) := mul_le_mul_of_nonneg_left hpow hfc.le
      _ = δ_rate := mul_div_cancel₀ _ hfc.ne'
  have hsm : MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.FaceRateSmall L R ε := by
    refine ⟨hfr_le.trans (min_le_left _ _), ?_, ?_⟩
    · have hsq : Real.sqrt (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRate L R ε) ≤ u / 4 := by
        calc Real.sqrt _ ≤ Real.sqrt ((u / 4) ^ 2) :=
              Real.sqrt_le_sqrt (hfr_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
          _ = u / 4 := Real.sqrt_sq (by positivity)
      unfold MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontD
        MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₂
      linarith
    · have hsq : Real.sqrt (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRate L R ε) ≤ 1 / B_cap := by
        calc Real.sqrt _ ≤ Real.sqrt (1 / B_cap ^ 2) :=
              Real.sqrt_le_sqrt (hfr_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
          _ = 1 / B_cap := by
              rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hBcap.le]
      have hc_le_B : capC + 1 ≤ B_cap := le_trans (by linarith [le_abs_self capC]) (le_max_left _ _)
      have hsr0 : 0 ≤ Real.sqrt (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRate L R ε) :=
        Real.sqrt_nonneg _
      have h1 : (capC + 1) * Real.sqrt (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.faceRate L R ε) ≤
          B_cap * (1 / B_cap) := by
        calc (capC + 1) * Real.sqrt _ ≤ B_cap * Real.sqrt _ := mul_le_mul_of_nonneg_right hc_le_B hsr0
          _ ≤ B_cap * (1 / B_cap) := mul_le_mul_of_nonneg_left hsq hBcap.le
      rwa [mul_one_div_cancel hBcap.ne'] at h1
  have hdata_patch : ∀ (g : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)
      (y₀ : ℝ × ℝ) (r : ℝ), 0 < r →
      r ≤ MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossUnit L R →
      |y₀.1| ≤ MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₃ L R →
      |y₀.2| ≤ MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.frontR₃ L R →
      |MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDtNPairing hL hc_min
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁.continuous)
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁) g
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL
            (MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest L
              (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) y₀ r)
            ((MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.contDiff_patchTest L
              (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) y₀ r).of_le (by simp))) -
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDtNPairing hL hc_min
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂.continuous)
          (MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂) g
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL
            (MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest L
              (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) y₀ r)
            ((MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.contDiff_patchTest L
              (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) y₀ r).of_le (by simp)))| ≤
      ε * Real.sqrt (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValNormSq L g +
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradNormSq L g) *
        MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTestConst L
          (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) r := by
    intro g y₀ r hr0 hr hy1 hy2
    set φ := MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTest L
      (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) y₀ r
    have hφ2 : ContDiff ℝ 2 φ :=
      (MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.contDiff_patchTest L _ y₀ r).of_le (by simp)
    let Φ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL φ (hφ2.of_le (by norm_num))
    let hc₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₁.continuous
    let hc₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.continuous_isoMat3 hγ₂.continuous
    let hE₁ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₁
    let hE₂ := MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D.isAnisoElliptic_isoMat3 hbnd₂
    let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hc₁ hE₁ g
    let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc_min hc₂ hE₂ g
    have hstep := hdata g.1 ((mem_H1Box3_iff L g.1).mpr g.2) φ hφ2
      (patchTest_vanishes_outside_front hR hRL hr0 hr hy1 hy2) Φ.1 U₁.1 U₂.1
      (isH1Jet_embH1 hL (hφ2.of_le (by norm_num)))
      ((isWeakH1AnisoHarmonic_iff hL _ U₁.1).mpr ⟨U₁.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hc₁ hE₁ g⟩)
      ((mem_H10Box3_iff hL (U₁.1 - g.1)).mpr ⟨(U₁ - g).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hc₁ hE₁ g⟩)
      ((isWeakH1AnisoHarmonic_iff hL _ U₂.1).mpr ⟨U₂.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc_min hc₂ hE₂ g⟩)
      ((mem_H10Box3_iff hL (U₂.1 - g.1)).mpr ⟨(U₂ - g).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc_min hc₂ hE₂ g⟩)
    have hg_norm : ‖g.1‖ = Real.sqrt (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValNormSq L g +
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradNormSq L g) := by
      have hsq := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1_norm_sq_eq L g
      rw [← hsq, Real.sqrt_sq (norm_nonneg g)]; rfl
    have hΦ_norm : ‖Φ.1‖ ≤ MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTestConst L
        (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) r := by
      have hsq := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1_norm_sq_eq L Φ
      have hle := MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.norm_patchTest_le hL
        (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀_lt hRL) y₀ hr0
      rw [← hsq, Real.sqrt_sq (norm_nonneg Φ)] at hle
      exact hle
    change |h1AnisoBilin L (isoMat3 γ₁) U₁.1 Φ.1 - h1AnisoBilin L (isoMat3 γ₂) U₂.1 Φ.1| ≤ _
    calc |h1AnisoBilin L (isoMat3 γ₁) U₁.1 Φ.1 - h1AnisoBilin L (isoMat3 γ₂) U₂.1 Φ.1|
        ≤ ε * ‖g.1‖ * ‖Φ.1‖ := hstep
      _ ≤ ε * Real.sqrt (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1ValNormSq L g +
            MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1GradNormSq L g) *
          MathlibExt.Analysis.Scattering.SlabFaceAssembly3D.patchTestConst L
            (MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.lossR₀ L R) r := by
          rw [hg_norm]
          exact mul_le_mul_of_nonneg_left hΦ_norm (mul_nonneg hε0.le (Real.sqrt_nonneg _))
  have hmain := MathlibExt.Analysis.Scattering.PartialDataSingleFaceLoss3D.single_face_loglog_stability_3D
    hX hR hXsub hRL hc_min hc_le hM₁ hM hα hSH one_pos hε0 hε1 hLL hbig hsmall hsm
    hγ₁ hγ₂ hγ₁p hγ₂p hsupp₁ hsupp₂ hbnd₁ hbnd₂ hgrad₁ hgrad₂ hq₁ hq₂
    hsob₁i hsob₁l hsob₂i hsob₂l hdata_patch
  exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
    (Real.rpow_nonneg hLL.le _))

private lemma mem_H1DomSet_iff (Ω : Set R3) (U : H1DomAmbient Ω) :
    U ∈ H1DomSet Ω ↔ U ∈ MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω := by
  let U' : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1DomAmbient Ω := U
  have hinner : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) (j : Fin 3),
      ⟪U', MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.ibpTestLpDom Ω φ
            (hφ.of_le (by norm_num)) hc j⟫ =
        ∫ x, ((U' x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
              (U' x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μDom Ω) := by
    intro φ hφ hc j
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j).memLp_of_hasCompactSupport (μ := μDom Ω)
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.hasCompactSupport_ibpTestVec hc j)).coeFn_toLp]
      with x hx
    dsimp only [MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.ibpTestLpDom]
    rw [hx, inner_vec_ibpTestVec]
    rfl
  constructor
  · intro hU φ hφ hT j
    exact (hinner φ hφ hT.1 j).trans (hU φ hφ hT.1 hT.2 j)
  · intro hU φ hφ hc hsub j
    exact (hinner φ hφ hc j).symm.trans (hU φ hφ ⟨hc, hsub⟩ j)

private lemma mem_H10DomSet_iff {Ω : Set R3} (hΩ : MeasurableSet Ω) (U : H1DomAmbient Ω) :
    U ∈ H10DomSet Ω ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω) ∈
          MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ := by
  let U' : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1DomAmbient Ω := U
  have hset : ({ V : H1DomAmbient Ω |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ HasCompactSupport e ∧ tsupport e ⊆ Ω ∧
          (V : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
        Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) := by
    ext V
    constructor
    · rintro ⟨e, he, hc, hsub, hae⟩
      have hm := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_hasCompactSupport
        Ω (he.of_le (by norm_num)) hc
      refine ⟨MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.embH1Dom e (he.of_le (by norm_num)) hm,
        ⟨e, he, ⟨hc, hsub⟩, rfl⟩, Lp.ext (hm.coeFn_toLp.trans hae.symm)⟩
    · rintro ⟨W, ⟨e, he, hT, rfl⟩, rfl⟩
      have hm := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_hasCompactSupport
        Ω (he.of_le (by norm_num)) hT.1
      exact ⟨e, he, hT.1, hT.2, hm.coeFn_toLp⟩
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
        Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
        Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) := by
    apply Set.Subset.antisymm
    · obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
        (isClosed_closure (s := (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
          Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω))))
      have himg : Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.h10PreDom Ω :
            Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) =
          t ∩ (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω : Set (H1DomAmbient Ω)) := by
        rw [← ht_eq]; ext x; constructor
        · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
        · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
      exact (himg ▸ ht_closed.inter
        (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.isClosed_H1Dom Ω)).closure_subset_iff.mpr
        (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  change U' ∈ closure _ ↔ _
  rw [hset, hcl]
  constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma schrodFormDom_eq_schrodBilinDom {Ω : Set R3} {q : R3 → ℝ}
    {qL : Lp ℝ ⊤ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q)
    (u v : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω) :
    MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom Ω qL u v =
      schrodBilinDom Ω q u.1 v.1 := by
  rw [MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom_apply]
  unfold schrodBilinDom
  congr 1
  · rw [MeasureTheory.L2.inner_def]
    have hu := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.coeFn_compLp u.1
    have hv := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.coeFn_compLp v.1
    have hgp : ∀ w : EuclideanSpace ℝ (Fin 4),
        (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM w).ofLp =
          fun i : Fin 3 => w i.succ := fun _ => rfl
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with x hux hvx
    change ⟪(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLp u.1 : R3 → EuclideanSpace ℝ (Fin 3)) x,
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.gradProjCLM.compLp v.1 : R3 → EuclideanSpace ℝ (Fin 3)) x⟫ = _
    rw [hux, hvx, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, hgp]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · refine integral_congr_ae ?_
    filter_upwards [hqL] with x hx
    rw [hx]

private lemma isDomWellPosed_of_challenge {Ω : Set R3} (hΩ : MeasurableSet Ω)
    {q : R3 → ℝ} {qL : Lp ℝ ⊤ (μDom Ω)} (hqL : qL =ᵐ[μDom Ω] q)
    (hwp : IsSchrodWellPosedDom Ω q) :
    MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.SchrodWellPosedDom hΩ qL := by
  refine ⟨MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom_symm Ω qL, fun ℓ => ?_⟩
  let y : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ :=
    (InnerProductSpace.toDual ℝ (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ)).symm ℓ
  have hy_eq : ∀ v : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ,
      ⟪y.1.1, v.1.1⟫ = ℓ v := fun v =>
    InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)
      (E := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10Dom hΩ) (y := ℓ) (x := v)
  obtain ⟨W, ⟨hW0, hW_eq⟩, hW_uniq⟩ := hwp y.1.1
  obtain ⟨hW_dom, hW_mem⟩ := (mem_H10DomSet_iff hΩ W).mp hW0
  refine ⟨⟨⟨W, hW_dom⟩, hW_mem⟩, fun v => ?_, fun w hw => ?_⟩
  · rw [schrodFormDom_eq_schrodBilinDom hqL, ← hy_eq v]
    exact hW_eq v.1.1 ((mem_H10DomSet_iff hΩ v.1.1).mpr ⟨v.1.2, v.2⟩)
  · apply Subtype.ext; apply Subtype.ext
    refine hW_uniq w.1.1 ⟨(mem_H10DomSet_iff hΩ w.1.1).mpr ⟨w.1.2, w.2⟩, fun V hV => ?_⟩
    obtain ⟨hV_dom, hV_mem⟩ := (mem_H10DomSet_iff hΩ V).mp hV
    have h1 := hw ⟨⟨V, hV_dom⟩, hV_mem⟩
    rw [schrodFormDom_eq_schrodBilinDom hqL, ← hy_eq ⟨⟨V, hV_dom⟩, hV_mem⟩] at h1
    exact h1

private lemma mem_H10DomOffSet_of_H10DomOff {Ω Γ : Set R3} (hb : Bornology.IsBounded Ω)
    (u : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)
    (hu : u ∈ MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H10DomOff hb Γ) :
    u.1 ∈ H10DomOffSet Ω Γ := by
  let S_amb : Set (H1DomAmbient Ω) := { U : H1DomAmbient Ω |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ Disjoint (tsupport e) Γ ∧
      (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μDom Ω] jet4 e }
  let S_dom : Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω) :=
    { U : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω |
      ∃ (e : R3 → ℝ) (he : ContDiff ℝ 2 e), Disjoint (tsupport e) Γ ∧
        U = MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.embH1Dom e (he.of_le (by norm_num))
          (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_isBounded hb (he.of_le (by norm_num))) }
  have himg : Subtype.val '' (Submodule.span ℝ S_dom :
      Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) ⊆
      (Submodule.span ℝ S_amb : Set (H1DomAmbient Ω)) := by
    rintro _ ⟨v, hv, rfl⟩
    have hmap : v.1 ∈ (Submodule.span ℝ S_dom).map
        (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω).subtype := ⟨v, hv, rfl⟩
    rw [Submodule.map_span] at hmap
    refine Submodule.span_mono ?_ hmap
    rintro _ ⟨w, ⟨e, he, hdisj, rfl⟩, rfl⟩
    exact ⟨e, he, hdisj,
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.memLp_jet4_of_isBounded hb
        (he.of_le (by norm_num))).coeFn_toLp⟩
  have hcl : Subtype.val '' closure (Submodule.span ℝ S_dom :
      Set (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.H1Dom Ω)) ⊆
      closure (Submodule.span ℝ S_amb : Set (H1DomAmbient Ω)) :=
    (image_closure_subset_closure_image continuous_subtype_val).trans (closure_mono himg)
  exact hcl ⟨u, hu, rfl⟩

theorem spherical_isakov_partial_data_uniqueness_3D {Ω : Set R3} (hΩ : MeasurableSet Ω)
    (hb : Bornology.IsBounded Ω) {c p : R3} {ρ : ℝ} (hρ : 0 < ρ)
    (hΩc : Ω ⊆ Metric.ball c ρ) (hcΩ : c ∉ closure Ω)
    (hpS : p ∈ Metric.sphere c ρ) (hpΩ : p ∉ closure Ω)
    {q₁ q₂ : R3 → ℝ} {M : ℝ} (hq₁m : Measurable q₁) (hq₂m : Measurable q₂)
    (hq₁M : ∀ x ∈ Ω, |q₁ x| ≤ M) (hq₂M : ∀ x ∈ Ω, |q₂ x| ≤ M)
    (hwp₁ : IsSchrodWellPosedDom Ω q₁) (hwp₂ : IsSchrodWellPosedDom Ω q₂)
    (hdata : ∀ G H U₁ U₂ : H1DomAmbient Ω,
      G ∈ H10DomOffSet Ω (Metric.sphere c ρ) → H ∈ H10DomOffSet Ω (Metric.sphere c ρ) →
      U₁ ∈ H1DomSet Ω → U₁ - G ∈ H10DomSet Ω → (∀ E ∈ H10DomSet Ω, schrodBilinDom Ω q₁ U₁ E = 0) →
      U₂ ∈ H1DomSet Ω → U₂ - G ∈ H10DomSet Ω → (∀ E ∈ H10DomSet Ω, schrodBilinDom Ω q₂ U₂ E = 0) →
      schrodBilinDom Ω q₁ U₁ H = schrodBilinDom Ω q₂ U₂ H) :
    q₁ =ᵐ[μDom Ω] q₂ := by
  have hm₁ : MemLp q₁ ⊤ (μDom Ω) :=
    memLp_top_of_bound hq₁m.aestronglyMeasurable M
      ((ae_restrict_iff' hΩ).mpr (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]; exact hq₁M x hx))
  have hm₂ : MemLp q₂ ⊤ (μDom Ω) :=
    memLp_top_of_bound hq₂m.aestronglyMeasurable M
      ((ae_restrict_iff' hΩ).mpr (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs]; exact hq₂M x hx))
  let q₁L : Lp ℝ ⊤ (μDom Ω) := hm₁.toLp q₁
  let q₂L : Lp ℝ ⊤ (μDom Ω) := hm₂.toLp q₂
  have hq₁L : q₁L =ᵐ[μDom Ω] q₁ := hm₁.coeFn_toLp
  have hq₂L : q₂L =ᵐ[μDom Ω] q₂ := hm₂.coeFn_toLp
  have hB₁ : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.IsDomWellPosedForm hΩ
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom Ω q₁L) :=
    isDomWellPosed_of_challenge hΩ hq₁L hwp₁
  have hB₂ : MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.IsDomWellPosedForm hΩ
      (MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.schrodFormDom Ω q₂L) :=
    isDomWellPosed_of_challenge hΩ hq₂L hwp₂
  refine MathlibExt.Analysis.Scattering.SphericalIsakovUniqueness3D.spherical_isakov_partial_data_uniqueness
    (hΩ := hΩ) hb hρ hΩc hcΩ hpS hpΩ hq₁m hq₂m hq₁M hq₂M hq₁L hq₂L (hB₁ := hB₁) (hB₂ := hB₂) ?_
  intro g hg h hh
  let U₁ := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom hB₁ g
  let U₂ := MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom hB₂ g
  rw [MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_eq_left hB₁,
    MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDtNPairingDom_eq_left hB₂,
    schrodFormDom_eq_schrodBilinDom hq₁L, schrodFormDom_eq_schrodBilinDom hq₂L]
  refine hdata g.1 h.1 U₁.1 U₂.1 (mem_H10DomOffSet_of_H10DomOff hb g hg)
    (mem_H10DomOffSet_of_H10DomOff hb h hh)
    ((mem_H1DomSet_iff Ω U₁.1).mpr U₁.2)
    ((mem_H10DomSet_iff hΩ (U₁.1 - g.1)).mpr ⟨(U₁ - g).2,
      MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_sub_mem hB₁ g⟩)
    (fun E hE => by
      obtain ⟨hEd, hE0⟩ := (mem_H10DomSet_iff hΩ E).mp hE
      rw [← schrodFormDom_eq_schrodBilinDom hq₁L U₁ ⟨E, hEd⟩]
      exact MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_harmonic hB₁ g ⟨E, hEd⟩ hE0)
    ((mem_H1DomSet_iff Ω U₂.1).mpr U₂.2)
    ((mem_H10DomSet_iff hΩ (U₂.1 - g.1)).mpr ⟨(U₂ - g).2,
      MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_sub_mem hB₂ g⟩)
    (fun E hE => by
      obtain ⟨hEd, hE0⟩ := (mem_H10DomSet_iff hΩ E).mp hE
      rw [← schrodFormDom_eq_schrodBilinDom hq₂L U₂ ⟨E, hEd⟩]
      exact MathlibExt.Analysis.Scattering.DomainSobolevH1DtN3D.weakDirichletLiftDom_harmonic hB₂ g ⟨E, hEd⟩ hE0)

end PartialDataCalderonWedgeCapStability3DChallenge
end
