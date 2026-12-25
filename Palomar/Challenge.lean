/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: Partial-Data 3D Calderón — Disjoint Tiny Patches, Plane+Cap Geometry, Log-Log Stability & Spherical Isakov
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

/-- **Two-Face No-Collar 3D Calderón Uniqueness from Two Arbitrarily Tiny Disjoint Front Patches:**
for `C²` conductivities `γ₁, γ₂` with uniform positive bounds `0 < c_min ≤ γᵢ ≤ C_max`, the two
adjacent hidden faces `{x 1 = -L/2}` and `{x 2 = -L/2}` (and their common edge) are exempt from
the prescribed collar; instead, both conductivities satisfy zero normal derivatives
`fderiv ℝ γᵢ x (b3 1) = 0` on `{x 1 = -L/2}` and `fderiv ℝ γᵢ x (b3 2) = 0` on `{x 2 = -L/2}`,
and under `HasWedgeCollar L δ γᵢ` both equal `1` wherever `-L/2 ≤ x 1`, `-L/2 ≤ x 2`, and at least
one of `|x 0| ≥ L/2 - δ`, `x 1 ≥ L/2 - δ`, or `x 2 ≥ L/2 - δ` holds (the remaining 4-face δ-collar).
Equal weak `H¹` DtN pairings `HasEqualWeakH1PatchAnisoDtN` for `C²` Dirichlet/Neumann data supported
on arbitrary open patches `ΓD, ΓN` (possibly disjoint) meeting `OpenFrontFace3D L` force
`γ₁ = γ₂` on `closedBox3 L`. -/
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
  sorry

/-- **Curved Hidden Plane + Spherical Cap 3D Calderón Uniqueness from Two Tiny Disjoint Patches:**
on the Kelvin-inverted curvilinear cube `capDomain (-s) r L b₀ ⊆ B(0, s)` bounded by a hidden plane
`{x 1 = 0}` and hidden spherical cap `{‖x‖ = s}`, suppose positive `C²` conductivities `γ₁, γ₂`
satisfy three boundary/collar conditions: (1) vanishing planar normal derivative
`fderiv ℝ γᵢ x (EuclideanSpace.single 1 1) = 0` on `capNbhd (-s) r L b₀ ∩ {x 1 = 0}`;
(2) spherical Robin condition `fderiv ℝ γᵢ x x = -γᵢ x` on `capNbhd (-s) r L b₀ ∩ {‖x‖ = s}`; and
(3) prescribed conductivity `γᵢ (capMap (-s) r L b₀ z) = invFactor (capPole (-s)) r (capMap (-s) r L b₀ z)`
on the Kelvin-transformed 4-face δ-collar (`z ∈ ball 0 L`, `-L/2 ≤ z 1`, `-L/2 ≤ z 2`,
`|z 0| ≥ L/2 - δ ∨ z 1 ≥ L/2 - δ ∨ z 2 ≥ L/2 - δ`). Equal variational DtN pairings `capVarPair`
for `C²` data vanishing on `capBoundary` outside open patches `ΓD, ΓN` meeting `capFrontFace`
force `γ₁ = γ₂` on `capMap (-s) r L b₀ '' closedBox3 L`. -/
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
    ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x := by
  sorry

/-- **Unconditional Single-Face Log-Log Stability for the 3D Calderón Problem (Heck–Wang):**
for fixed `(R, L, c_min, C_max, M₁, M, α, S_H)` with `2 * R < L`, there exist `C > 0` and
`ε₀ ∈ (0, 1)` such that whenever positive `C²` conductivities `γ₁, γ₂` have deviations `γᵢ - 1`
supported in `X ⊆ closedBall 0 R` (so `γᵢ = 1` outside `X`) and satisfy the uniform a priori bounds
`0 < c_min ≤ γᵢ ≤ C_max`, first-partial bound `|fderiv ℝ γᵢ x (b3 j)| ≤ M₁` on `Q_L`, pointwise
potential bound `‖liouvillePotentialReal γᵢ x‖ ≤ M`, and Fourier `H^α` integrability & bound
`∫ ‖ζ‖^{2α} ‖𝓕(liouvillePotentialReal γᵢ)(ζ)‖² ≤ S_H²`, and their weak `H¹` bilinear pairings
differ by at most `ε * ‖G‖ * ‖Φ‖` (scaled by ambient `L²(Q_L; ℝ⁴)` jet norms `‖G‖, ‖Φ‖`) over all
Dirichlet inputs `G ∈ H1Box3 L` and all `C²` Neumann tests `φ` (jet `Φ`) vanishing on
`∂Q_L \ OpenFrontFace3D L`, then `‖γ₁ - γ₂‖_{L²(Q_L)} ≤ C · (log log (1/ε))^{-2α/(2α+3)}`. -/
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
  sorry

/-- **Isakov (2007) Spherical Partial-Data 3D Calderón Uniqueness (Measurable-Set Jet Formulation):**
for any bounded measurable set `Ω ⊆ ball c ρ` (`ρ > 0`, with NO openness assumption on `Ω` and NO
requirement that `closure Ω` meet `sphere c ρ`) satisfying `c, p ∉ closure Ω` with `p ∈ sphere c ρ`,
and bounded measurable potentials `q₁, q₂` with well-posed Schrödinger forms `IsSchrodWellPosedDom Ω qᵢ`,
the partial-data hypothesis is formulated directly in `L²(Ω; ℝ⁴)` jet spaces rather than via a
boundary trace operator: both data arguments `G, H` lie in `H10DomOffSet Ω (sphere c ρ)` (the
closed span of jets of `C²` functions whose topological support is disjoint from `sphere c ρ`),
solutions satisfy `Uᵢ ∈ H1DomSet Ω`, `Uᵢ - G ∈ H10DomSet Ω`, and `schrodBilinDom Ω qᵢ Uᵢ E = 0` for
all `E ∈ H10DomSet Ω` (note that if `Ω` has empty interior, `H10DomSet Ω` reduces to `{0}` and
`Uᵢ = G`). Equal pairings `schrodBilinDom Ω q₁ U₁ H = schrodBilinDom Ω q₂ U₂ H` imply `q₁ =ᵐ q₂` on `Ω`. -/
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
  sorry

end PartialDataCalderonWedgeCapStability3DChallenge
end
