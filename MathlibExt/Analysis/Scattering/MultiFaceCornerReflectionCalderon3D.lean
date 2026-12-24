/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D
public import MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D

/-!
# Multi-Face Corner Reflection and KSU Pole Symmetry for 3D Calderón (AH75)

Geometric reflection layer for the Kenig–Salo (2013) hybrid partial-data Calderón problem on the
cube `Q_L = [-L/2, L/2]³`, with the unmeasured flat faces `{x j = -L/2}` reflected away.

## Architecture

1. **Section 1 — Coordinate reflections across `{x j = -L/2}`.** `reflNeg j L`, the fold
   `negFold L t = |t + L/2| - L/2`, and the even reflection `evenReflNeg j L γ`, conjugated to
   `AH67`'s `evenReflect0` by the coordinate isometry `swapNeg j`. `contDiff_evenReflNeg`: the
   even reflection is `C²` when `∂_j γ = 0` on `{x j = -L/2}`.
2. **Section 2 — 2-face wedge and 3-face corner even reflections.** `wedgeReflect L γ`
   (faces `{x 1 = -L/2}`, `{x 2 = -L/2}`) and `cornerReflect L γ` (all three faces
   `{x j = -L/2}`): `C²` (`contDiff_wedgeReflect`, `contDiff_cornerReflect`), invariant under
   every reflection of the group, equal to `γ` on the original octant side, bounds preserved, and
   `cornerReflect L γ - 1` supported in the closed cube `|x j + L/2| ≤ L - δ` of the doubled
   corner cube `[-3L/2, L/2]³` when `γ = 1` within `δ` of the three measured faces
   (`HasMeasuredFacesCollar`; ZERO collar on the three unmeasured faces).
3. **Section 3 — Odd test functions and 3-face local DtN data.** `cornerOdd L φ` vanishes on all
   three unmeasured faces, so it is an admissible Dirichlet input and Neumann test for the
   3-face local data `HasEqualWeakH1CornerFaceDtN`.
4. **Section 4 — Corner-peaked witness.** `cornerPeakedCond L c` is `C²`, `1 + c` at the corner
   `(-L/2, -L/2, -L/2)` (on all three unmeasured faces), has `∂_j γ = 0` on each `{x j = -L/2}`,
   equals `1` within `L/2` of the measured faces, and its corner reflection is `C²`.
5. **Section 5 — Linear-phase obstruction.** For a linear CGO phase `e^{τ⟪ω, x⟫}`, the
   reflected cross term carries the real exponent `τ ω j (2 x j + L)`; a direction fixed by both
   wedge reflections lies on the edge axis, and one fixed by all three corner reflections is `0`.
   This is why `AH67`'s Isakov argument does not extend to two or three orthogonal faces.
6. **Section 6 — KSU pole symmetry (`AH75b`).** The pole `wedgePole a L = (a, -L/2, -L/2)`
   lies on both reflection planes; `‖x - x_*‖`, the KSU logarithmic weight `-log ‖x - x_*‖`, and
   `AH70`'s smoothed weight `ksuPhi` (shifted so its pole is `x_*`) are invariant under
   `reflNeg 1 L` and `reflNeg 2 L`. On the cube, `{x 0 = L/2}` is the only front face for
   `x_*`, the faces `{x 0 = -L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}` are back faces, and the reflection
   faces are tangent (`(x - x_*) · ν = 0`). The wedge-reflected conductivity on the doubled box
   `[-L/2, L/2] × [-3L/2, L/2]²` is `C²`, symmetric, and `= 1` near its outer boundary.
7. **Section 7 — Weak `H¹` single-face DtN lift to the doubled box.** The doubled box
   `D = [-L/2, L/2] × [-3L/2, L/2]²` is carried onto the centred cube `(-L, L]³` by the affine
   chart `dblT L y = (y 0 / 2, y 1 - L/2, y 2 - L/2)`, so the existing `H1Box3 (2 * L)` framework
   applies with the transported conductivity `dblMat L γ = γ̃ ∘ T · diag(2, 1/2, 1/2)` (`γ̃` the
   wedge reflection; elliptic with constants `c_min / 2`, `2 C_max`). For Dirichlet data `g` odd
   under both wedge reflections, `dblDtNQuad_eq_four_mul_isoDtNQuad` proves the doubled-box weak
   DtN form is exactly `4 ×` the `Q_L` one: `≥` by symmetrising competitors and change of
   variables, `≤` by killing the plane traces of a `Q_L` competitor, flattening it near the
   reflection planes, odd extension and dominated convergence. Polarisation gives the pairing
   identity `dblDtNPairing_eq_four_mul_isoDtNPairing`, and `wedge_doubled_box_single_face_dtn_lift`
   lifts `AH70`'s `HasEqualWeakH1SingleFaceDtN` (measured only on `{x 0 = L/2}`) to
   `HasEqualWeakH1DoubledBoxDtN` (doubly-odd data, test functions vanishing on the five
   unmeasured faces of `D`), ready for `AH77`.

## Honest scope

Proved here: the reflection geometry, `C²` regularity, symmetry, support, odd test functions, the
pole symmetry, the witness, and the weak `H¹` single-face DtN lift to the doubled box
(Section 7). NOT proved here:
* **3-face corner Calderón uniqueness** from 3-face local data. The Isakov route of `AH67` needs a
  CGO real direction fixed by every reflection (Section 5 shows none exists for the corner, and
  only the edge axis for the wedge), so the corner case needs the KSU logarithmic weight with the
  reflection-symmetric pole of Section 6, i.e. the Kenig–Salo hybrid Carleman argument (`AH77`).
* **The lift for data that are not doubly odd.** Section 7 lifts the single-face DtN equality
  for Dirichlet and test data odd under both wedge reflections (the class the reflection argument
  produces); even or mixed-parity data on `D` are not covered.

Section 7 uses only continuity and bounds of `γ`: the zero collar and `∂_j γ = 0` on the
reflected faces are needed for the `C²` reflection of Section 2, not for the lift.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D

open MeasureTheory Filter Topology Real
open scoped BigOperators RealInnerProductSpace

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.IsakovPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D

/-! ## Section 1: Coordinate Reflections Across `{x j = -L/2}` -/

section CoordinateReflection

lemma b3_apply' (j k : Fin 3) : (b3 j) k = if k = j then 1 else 0 := by
  simp [b3, EuclideanSpace.basisFun_apply]

lemma b3_apply_ne {j k : Fin 3} (h : k ≠ j) : (b3 j) k = 0 := by
  rw [b3_apply', ite_eq_right h]

lemma b3_apply_self (j : Fin 3) : (b3 j) j = 1 := by
  rw [b3_apply', ite_eq_left rfl]

/-- Reflection across the hyperplane `{x j = -L/2}`: `x j ↦ -L - x j`. -/
def reflNeg (j : Fin 3) (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun k => if k = j then -L - x k else x k

lemma reflNeg_apply (j : Fin 3) (L : ℝ) (x : R3) (k : Fin 3) :
    reflNeg j L x k = if k = j then -L - x k else x k := rfl

lemma reflNeg_apply_self (j : Fin 3) (L : ℝ) (x : R3) : reflNeg j L x j = -L - x j := by
  rw [reflNeg_apply, ite_eq_left rfl]

lemma reflNeg_apply_ne {j k : Fin 3} (h : k ≠ j) (L : ℝ) (x : R3) : reflNeg j L x k = x k := by
  rw [reflNeg_apply, ite_eq_right h]

lemma reflNeg_involutive (j : Fin 3) (L : ℝ) (x : R3) : reflNeg j L (reflNeg j L x) = x := by
  ext k
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, reflNeg_apply_self]; ring
  · rw [reflNeg_apply_ne hk, reflNeg_apply_ne hk]

lemma reflNeg_eq_self {j : Fin 3} {L : ℝ} {x : R3} (hx : x j = -L / 2) : reflNeg j L x = x := by
  ext k
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, hx]; ring
  · rw [reflNeg_apply_ne hk]

lemma reflNeg_comm (j k : Fin 3) (L : ℝ) (x : R3) :
    reflNeg j L (reflNeg k L x) = reflNeg k L (reflNeg j L x) := by
  ext i
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij; subst hik; rfl
  · subst hij; rw [reflNeg_apply_self, reflNeg_apply_ne hik, reflNeg_apply_ne hik,
      reflNeg_apply_self]
  · subst hik; rw [reflNeg_apply_ne hij, reflNeg_apply_self, reflNeg_apply_self,
      reflNeg_apply_ne hij]
  · rw [reflNeg_apply_ne hij, reflNeg_apply_ne hik, reflNeg_apply_ne hik, reflNeg_apply_ne hij]

lemma reflNeg_eq_sub (j : Fin 3) (L : ℝ) (x : R3) :
    reflNeg j L x = x - (2 * x j + L) • b3 j := by
  ext k
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, b3_apply_self]; ring
  · rw [reflNeg_apply_ne hk, b3_apply_ne hk]; ring

lemma contDiff_reflNeg (j : Fin 3) (L : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (reflNeg j L) := by
  have hproj : ContDiff ℝ n (fun x : R3 => x j) := (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  have h : ContDiff ℝ n (fun x : R3 => x - (2 * x j + L) • b3 j) :=
    contDiff_id.sub ((((contDiff_const (c := (2 : ℝ))).mul hproj).add
      (contDiff_const (c := L))).smul (contDiff_const (c := b3 j)))
  rw [show reflNeg j L = fun x => x - (2 * x j + L) • b3 j from funext (reflNeg_eq_sub j L)]
  exact h

/-- The reflection across `{x j = -L/2}` preserves distances to every point of that plane. -/
lemma norm_reflNeg_sub {j : Fin 3} {L : ℝ} {p : R3} (hp : p j = -L / 2) (x : R3) :
    ‖reflNeg j L x - p‖ = ‖x - p‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PiLp.sub_apply, PiLp.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, hp]; ring
  · rw [reflNeg_apply_ne hk]

/-- The 1D fold `t ↦ |t + L/2| - L/2` onto `[-L/2, ∞)`. -/
def negFold (L t : ℝ) : ℝ := if -L / 2 ≤ t then t else -L - t

lemma negFold_eq_abs (L t : ℝ) : negFold L t = |t + L / 2| - L / 2 := by
  unfold negFold
  split_ifs with h
  · rw [abs_of_nonneg (by linarith)]; ring
  · rw [abs_of_neg (by linarith)]; ring

lemma negFold_ge (L t : ℝ) : -L / 2 ≤ negFold L t := by
  rw [negFold_eq_abs]; linarith [abs_nonneg (t + L / 2)]

lemma negFold_of_ge {L t : ℝ} (h : -L / 2 ≤ t) : negFold L t = t := by
  unfold negFold; rw [ite_eq_left h]

lemma negFold_reflect (L t : ℝ) : negFold L (-L - t) = negFold L t := by
  rw [negFold_eq_abs, negFold_eq_abs, show -L - t + L / 2 = -(t + L / 2) by ring, abs_neg]

/-- Even reflection of `γ` across `{x j = -L/2}`: keeps `γ` on `{x j ≥ -L/2}` (the cube side). -/
def evenReflNeg (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) : ℝ :=
  if -L / 2 ≤ x j then γ x else γ (reflNeg j L x)

/-- Coordinatewise fold in the `j` coordinate. -/
def foldNeg (j : Fin 3) (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun k => if k = j then negFold L (x k) else x k

lemma evenReflNeg_eq_fold (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    evenReflNeg j L γ x = γ (foldNeg j L x) := by
  unfold evenReflNeg
  split_ifs with h
  · congr 1
    ext k
    change x k = if k = j then negFold L (x k) else x k
    by_cases hk : k = j
    · subst hk; rw [ite_eq_left rfl, negFold_of_ge h]
    · rw [ite_eq_right hk]
  · congr 1
    ext k
    change (if k = j then -L - x k else x k) = if k = j then negFold L (x k) else x k
    by_cases hk : k = j
    · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl]; unfold negFold; rw [ite_eq_right h]
    · rw [ite_eq_right hk, ite_eq_right hk]

lemma evenReflNeg_of_ge {j : Fin 3} {L : ℝ} {γ : R3 → ℝ} {x : R3} (h : -L / 2 ≤ x j) :
    evenReflNeg j L γ x = γ x := by
  unfold evenReflNeg; rw [ite_eq_left h]

lemma evenReflNeg_reflNeg (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    evenReflNeg j L γ (reflNeg j L x) = evenReflNeg j L γ x := by
  rw [evenReflNeg_eq_fold, evenReflNeg_eq_fold]
  congr 1
  ext k
  change (if k = j then negFold L (reflNeg j L x k) else reflNeg j L x k) =
    if k = j then negFold L (x k) else x k
  by_cases hk : k = j
  · subst hk; rw [ite_eq_left rfl, ite_eq_left rfl, reflNeg_apply_self, negFold_reflect]
  · rw [ite_eq_right hk, ite_eq_right hk, reflNeg_apply_ne hk]

/-- For `k ≠ j`, the even reflection in `j` commutes with the reflection in `k`. -/
lemma evenReflNeg_reflNeg_ne {j k : Fin 3} (hkj : k ≠ j) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    evenReflNeg j L γ (reflNeg k L x) = evenReflNeg j L (fun z => γ (reflNeg k L z)) x := by
  unfold evenReflNeg
  rw [reflNeg_apply_ne hkj.symm, reflNeg_comm]

/-- A function invariant under `reflNeg k L` stays invariant after even reflection in `j ≠ k`. -/
lemma evenReflNeg_invariant_of_ne {j k : Fin 3} (hkj : k ≠ j) {L : ℝ} {γ : R3 → ℝ}
    (hγ : ∀ z, γ (reflNeg k L z) = γ z) (x : R3) :
    evenReflNeg j L γ (reflNeg k L x) = evenReflNeg j L γ x := by
  rw [evenReflNeg_reflNeg_ne hkj, funext hγ]

lemma evenReflNeg_bounds {j : Fin 3} {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (x : R3) :
    c_min ≤ evenReflNeg j L γ x ∧ evenReflNeg j L γ x ≤ C_max := by
  rw [evenReflNeg_eq_fold]; exact hbnd _

/-- Coordinate isometry `x ↦ -(x ∘ swap 0 j)`, carrying `{x j ≥ -L/2}` to `{x 0 ≤ L/2}`. -/
def swapNegLM (j : Fin 3) : R3 →ₗ[ℝ] R3 where
  toFun x := WithLp.toLp 2 fun k => -x (Equiv.swap 0 j k)
  map_add' x y := by ext k; simp only [PiLp.add_apply]; ring
  map_smul' c x := by ext k; simp only [PiLp.smul_apply, smul_eq_mul,
    RingHom.id_apply]; ring

/-- `swapNegLM j` as a continuous linear map. -/
def swapNeg (j : Fin 3) : R3 →L[ℝ] R3 := LinearMap.toContinuousLinearMap (swapNegLM j)

lemma swapNeg_apply (j : Fin 3) (x : R3) (k : Fin 3) :
    swapNeg j x k = -x (Equiv.swap 0 j k) := rfl

lemma swapNeg_swapNeg (j : Fin 3) (x : R3) : swapNeg j (swapNeg j x) = x := by
  ext k; rw [swapNeg_apply, swapNeg_apply, Equiv.swap_apply_self, neg_neg]

lemma swapNeg_apply_zero (j : Fin 3) (x : R3) : swapNeg j x 0 = -x j := by
  rw [swapNeg_apply, Equiv.swap_apply_left]

lemma swapNeg_apply_self (j : Fin 3) (x : R3) : swapNeg j x j = -x 0 := by
  rw [swapNeg_apply, Equiv.swap_apply_right]

lemma swapNeg_b3_zero (j : Fin 3) : swapNeg j (b3 0) = -(b3 j) := by
  ext k
  rw [swapNeg_apply, PiLp.neg_apply, b3_apply', b3_apply']
  have hiff : Equiv.swap 0 j k = 0 ↔ k = j := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  by_cases hk : k = j
  · rw [ite_eq_left (hiff.mpr hk), ite_eq_left hk]
  · rw [ite_eq_right (fun h => hk (hiff.mp h)), ite_eq_right hk]

private lemma reflect0_apply_ne (L : ℝ) (x : R3) {i : Fin 3} (hi : i ≠ 0) :
    reflect0 L x i = x i := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · exact absurd rfl hi
  · exact reflect0_apply_1 L x
  · exact reflect0_apply_2 L x

lemma swapNeg_reflect0_swapNeg (j : Fin 3) (L : ℝ) (x : R3) :
    swapNeg j (reflect0 L (swapNeg j x)) = reflNeg j L x := by
  ext k
  rw [swapNeg_apply]
  by_cases hk : k = j
  · subst hk
    rw [Equiv.swap_apply_right, reflect0_apply_0, swapNeg_apply_zero, reflNeg_apply_self]; ring
  · have hi : Equiv.swap 0 j k ≠ 0 := by
      intro h; exact hk ((Equiv.swap_apply_eq_iff.mp h).trans (Equiv.swap_apply_left 0 j))
    rw [reflect0_apply_ne L _ hi, swapNeg_apply, Equiv.swap_apply_self, neg_neg,
      reflNeg_apply_ne hk]

/-- Conjugation of `evenReflNeg j` to `AH67`'s `evenReflect0` across `{x 0 = L/2}`. -/
lemma evenReflNeg_eq_conj (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) :
    evenReflNeg j L γ = fun x => evenReflect0 L (fun z => γ (swapNeg j z)) (swapNeg j x) := by
  funext x
  unfold evenReflNeg
  have h0 := swapNeg_apply_zero j x
  split_ifs with hx
  · rw [evenReflect0_of_le (by rw [h0]; linarith), swapNeg_swapNeg]
  · rw [evenReflect0_of_ge (by rw [h0]; linarith), swapNeg_reflect0_swapNeg]

/-- **`C²` even reflection across `{x j = -L/2}`:** if `γ` is `C²` and `∂_j γ = 0` on the whole
hyperplane `{x j = -L/2}` (values and tangential derivatives there arbitrary), the even
reflection `evenReflNeg j L γ` is `C²` on `ℝ³`. -/
theorem contDiff_evenReflNeg {j : Fin 3} {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd : ∀ x : R3, x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) :
    ContDiff ℝ 2 (evenReflNeg j L γ) := by
  rw [evenReflNeg_eq_conj]
  have hF : ContDiff ℝ 2 (fun z => γ (swapNeg j z)) := hγ.comp (swapNeg j).contDiff
  refine (contDiff_evenReflect0 hF fun y => ?_).comp (swapNeg j).contDiff
  set p := boxPoint b3 0 (L / 2) y
  have hp0 : p 0 = L / 2 := (boxPoint_0_apply (L / 2) y).1
  have hfd : fderiv ℝ (fun z => γ (swapNeg j z)) p =
      (fderiv ℝ γ (swapNeg j p)).comp (swapNeg j) := by
    change fderiv ℝ (γ ∘ swapNeg j) p = _
    rw [fderiv_comp p (hγ.differentiable (by norm_num) _) (swapNeg j).differentiableAt,
      ContinuousLinearMap.fderiv]
  have hpj : swapNeg j p j = -L / 2 := by rw [swapNeg_apply_self, hp0]; ring
  rw [hfd, ContinuousLinearMap.comp_apply, swapNeg_b3_zero, map_neg, hnd _ hpj, neg_zero]

/-- Directional derivative as the derivative along a line. -/
lemma fderiv_apply_eq_deriv_line {f : R3 → ℝ} {x : R3} (v : R3) (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x v = deriv (fun t : ℝ => f (x + t • v)) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  exact h.deriv.symm

/-- Even reflection in `j` preserves vanishing of the `k`-derivative on `{x k = c}`, `k ≠ j`:
moving along `b3 k` never changes the `j`-side. -/
theorem fderiv_evenReflNeg_tangent {j k : Fin 3} (hkj : k ≠ j) {L c : ℝ} {γ : R3 → ℝ}
    (hγ : Differentiable ℝ γ) (hd : Differentiable ℝ (evenReflNeg j L γ))
    (hnd : ∀ x : R3, x k = c → fderiv ℝ γ x (b3 k) = 0) :
    ∀ x : R3, x k = c → fderiv ℝ (evenReflNeg j L γ) x (b3 k) = 0 := by
  intro x hx
  rw [fderiv_apply_eq_deriv_line _ (hd x)]
  have hline_j : ∀ t : ℝ, (x + t • b3 k) j = x j := fun t => by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_apply_ne hkj.symm, mul_zero, add_zero]
  by_cases hxj : -L / 2 ≤ x j
  · have heq : (fun t : ℝ => evenReflNeg j L γ (x + t • b3 k)) = fun t => γ (x + t • b3 k) :=
      funext fun t => evenReflNeg_of_ge (by rw [hline_j]; exact hxj)
    rw [heq, ← fderiv_apply_eq_deriv_line _ (hγ x)]; exact hnd x hx
  · have hR : ∀ t : ℝ, reflNeg j L (x + t • b3 k) = reflNeg j L x + t • b3 k := fun t => by
      ext i
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      by_cases hi : i = j
      · subst hi
        rw [reflNeg_apply_self, reflNeg_apply_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          b3_apply_ne hkj.symm]; ring
      · rw [reflNeg_apply_ne hi, reflNeg_apply_ne hi, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]
    have heq : (fun t : ℝ => evenReflNeg j L γ (x + t • b3 k)) =
        fun t => γ (reflNeg j L x + t • b3 k) := funext fun t => by
      unfold evenReflNeg; rw [ite_eq_right (by rw [hline_j]; exact hxj), hR]
    rw [heq, ← fderiv_apply_eq_deriv_line _ (hγ _)]
    exact hnd _ (by rw [reflNeg_apply_ne hkj]; exact hx)

end CoordinateReflection

/-! ## Section 2: 2-Face Wedge and 3-Face Corner Even Reflections -/

section WedgeAndCorner

/-- **2-face orthogonal wedge even reflection** across `{x 1 = -L/2}` and `{x 2 = -L/2}`. -/
def wedgeReflect (L : ℝ) (γ : R3 → ℝ) : R3 → ℝ :=
  evenReflNeg 1 L (evenReflNeg 2 L γ)

/-- **3-face orthogonal corner even reflection** across `{x 0 = -L/2}`, `{x 1 = -L/2}`,
`{x 2 = -L/2}`. -/
def cornerReflect (L : ℝ) (γ : R3 → ℝ) : R3 → ℝ :=
  evenReflNeg 0 L (evenReflNeg 1 L (evenReflNeg 2 L γ))

/-- The corner fold `x ↦ (|x j + L/2| - L/2)_j` onto the octant `{x j ≥ -L/2}`. -/
def cornerFold (L : ℝ) (x : R3) : R3 := WithLp.toLp 2 fun k => negFold L (x k)

/-- The wedge fold (coordinates `1` and `2` only). -/
def wedgeFold (L : ℝ) (x : R3) : R3 :=
  WithLp.toLp 2 fun k => if k = 0 then x k else negFold L (x k)

lemma cornerReflect_eq_fold (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    cornerReflect L γ x = γ (cornerFold L x) := by
  unfold cornerReflect
  rw [evenReflNeg_eq_fold, evenReflNeg_eq_fold, evenReflNeg_eq_fold]
  congr 1
  ext k
  change (if k = 2 then negFold L (foldNeg 1 L (foldNeg 0 L x) k) else
    foldNeg 1 L (foldNeg 0 L x) k) = negFold L (x k)
  change (if k = 2 then negFold L (if k = 1 then negFold L (foldNeg 0 L x k) else
    foldNeg 0 L x k) else (if k = 1 then negFold L (foldNeg 0 L x k) else foldNeg 0 L x k)) =
      negFold L (x k)
  change (if k = 2 then negFold L (if k = 1 then negFold L (if k = 0 then negFold L (x k) else
    x k) else (if k = 0 then negFold L (x k) else x k)) else (if k = 1 then negFold L
      (if k = 0 then negFold L (x k) else x k) else (if k = 0 then negFold L (x k) else x k))) =
      negFold L (x k)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp

lemma wedgeReflect_eq_fold (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    wedgeReflect L γ x = γ (wedgeFold L x) := by
  unfold wedgeReflect
  rw [evenReflNeg_eq_fold, evenReflNeg_eq_fold]
  congr 1
  ext k
  change (if k = 2 then negFold L (if k = 1 then negFold L (x k) else x k) else
    (if k = 1 then negFold L (x k) else x k)) = if k = 0 then x k else negFold L (x k)
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;> simp

lemma cornerFold_apply (L : ℝ) (x : R3) (k : Fin 3) : cornerFold L x k = negFold L (x k) := rfl

lemma wedgeFold_apply_zero (L : ℝ) (x : R3) : wedgeFold L x 0 = x 0 := rfl

lemma wedgeFold_apply_ne {k : Fin 3} (hk : k ≠ 0) (L : ℝ) (x : R3) :
    wedgeFold L x k = negFold L (x k) := by
  change (if k = 0 then x k else negFold L (x k)) = _; rw [ite_eq_right hk]

lemma cornerFold_reflNeg (j : Fin 3) (L : ℝ) (x : R3) :
    cornerFold L (reflNeg j L x) = cornerFold L x := by
  ext k
  rw [cornerFold_apply, cornerFold_apply]
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, negFold_reflect]
  · rw [reflNeg_apply_ne hk]

lemma cornerFold_of_mem {L : ℝ} {x : R3} (hx : ∀ j, -L / 2 ≤ x j) : cornerFold L x = x := by
  ext k; rw [cornerFold_apply, negFold_of_ge (hx k)]

/-- Corner reflection is invariant under each of the three face reflections. -/
theorem cornerReflect_reflNeg (j : Fin 3) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    cornerReflect L γ (reflNeg j L x) = cornerReflect L γ x := by
  rw [cornerReflect_eq_fold, cornerReflect_eq_fold, cornerFold_reflNeg]

/-- Wedge reflection is invariant under both wedge face reflections. -/
theorem wedgeReflect_reflNeg {j : Fin 3} (hj : j ≠ 0) (L : ℝ) (γ : R3 → ℝ) (x : R3) :
    wedgeReflect L γ (reflNeg j L x) = wedgeReflect L γ x := by
  rw [wedgeReflect_eq_fold, wedgeReflect_eq_fold]
  congr 1
  ext k
  by_cases hk0 : k = 0
  · subst hk0; rw [wedgeFold_apply_zero, wedgeFold_apply_zero, reflNeg_apply_ne hj.symm]
  · rw [wedgeFold_apply_ne hk0, wedgeFold_apply_ne hk0]
    by_cases hk : k = j
    · subst hk; rw [reflNeg_apply_self, negFold_reflect]
    · rw [reflNeg_apply_ne hk]

/-- Corner reflection equals `γ` on the octant side `{x j ≥ -L/2, ∀ j}` (containing `Q_L`). -/
theorem cornerReflect_of_mem {L : ℝ} {γ : R3 → ℝ} {x : R3} (hx : ∀ j, -L / 2 ≤ x j) :
    cornerReflect L γ x = γ x := by
  rw [cornerReflect_eq_fold, cornerFold_of_mem hx]

/-- Wedge reflection equals `γ` on `{x 1 ≥ -L/2, x 2 ≥ -L/2}` (containing `Q_L`). -/
theorem wedgeReflect_of_mem {L : ℝ} {γ : R3 → ℝ} {x : R3} (h1 : -L / 2 ≤ x 1)
    (h2 : -L / 2 ≤ x 2) : wedgeReflect L γ x = γ x := by
  unfold wedgeReflect; rw [evenReflNeg_of_ge h1, evenReflNeg_of_ge h2]

theorem cornerReflect_bounds {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (x : R3) :
    c_min ≤ cornerReflect L γ x ∧ cornerReflect L γ x ≤ C_max := by
  rw [cornerReflect_eq_fold]; exact hbnd _

theorem wedgeReflect_bounds {L c_min C_max : ℝ} {γ : R3 → ℝ}
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (x : R3) :
    c_min ≤ wedgeReflect L γ x ∧ wedgeReflect L γ x ≤ C_max := by
  rw [wedgeReflect_eq_fold]; exact hbnd _

/-- **`C²` 2-face wedge reflection** from `∂₁ γ = 0` on `{x 1 = -L/2}` and `∂₂ γ = 0` on
`{x 2 = -L/2}`. -/
theorem contDiff_wedgeReflect {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0) :
    ContDiff ℝ 2 (wedgeReflect L γ) := by
  have hI : ContDiff ℝ 2 (evenReflNeg 2 L γ) := contDiff_evenReflNeg hγ hnd₂
  exact contDiff_evenReflNeg hI (fderiv_evenReflNeg_tangent (by decide)
    (hγ.differentiable (by norm_num)) (hI.differentiable (by norm_num)) hnd₁)

/-- **`C²` 3-face corner reflection** from `∂_j γ = 0` on each `{x j = -L/2}`: ZERO collar and
arbitrary unknown values of `γ` on all three unmeasured faces. -/
theorem contDiff_cornerReflect {L : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hnd : ∀ (j : Fin 3) (x : R3), x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) :
    ContDiff ℝ 2 (cornerReflect L γ) := by
  have hd : Differentiable ℝ γ := hγ.differentiable (by norm_num)
  have hI2 : ContDiff ℝ 2 (evenReflNeg 2 L γ) := contDiff_evenReflNeg hγ (hnd 2)
  have hd2 : Differentiable ℝ (evenReflNeg 2 L γ) := hI2.differentiable (by norm_num)
  have hI1 : ContDiff ℝ 2 (evenReflNeg 1 L (evenReflNeg 2 L γ)) :=
    contDiff_evenReflNeg hI2 (fderiv_evenReflNeg_tangent (by decide) hd hd2 (hnd 1))
  have hd1 : Differentiable ℝ (evenReflNeg 1 L (evenReflNeg 2 L γ)) :=
    hI1.differentiable (by norm_num)
  exact contDiff_evenReflNeg hI1 (fderiv_evenReflNeg_tangent (by decide) hd2 hd1
    (fderiv_evenReflNeg_tangent (by decide) hd hd2 (hnd 0)))

/-- **Measured-faces collar, ZERO collar on the unmeasured faces:** on the octant side
`{x j ≥ -L/2}`, `γ = 1` within `δ` of the three measured faces `{x j = L/2}` and beyond them,
and is unconstrained near and ON the three unmeasured faces `{x j = -L/2}`. -/
def HasMeasuredFacesCollar (L δ : ℝ) (γ : R3 → ℝ) : Prop :=
  ∀ x : R3, (∀ j, -L / 2 ≤ x j) → (∃ j, L / 2 - δ ≤ x j) → γ x = 1

theorem cornerReflect_eq_one_of_far {L δ : ℝ} {γ : R3 → ℝ} (hcol : HasMeasuredFacesCollar L δ γ)
    {x : R3} (hx : ∃ j, L - δ ≤ |x j + L / 2|) : cornerReflect L γ x = 1 := by
  rw [cornerReflect_eq_fold]
  refine hcol _ (fun j => by rw [cornerFold_apply]; exact negFold_ge L _) ?_
  obtain ⟨j, hj⟩ := hx
  exact ⟨j, by rw [cornerFold_apply, negFold_eq_abs]; linarith⟩

/-- The closed sub-cube `{|x j + L/2| ≤ r, ∀ j}` of the doubled corner cube `[-3L/2, L/2]³`. -/
def cornerSubCube (L r : ℝ) : Set R3 := {x : R3 | ∀ j : Fin 3, |x j + L / 2| ≤ r}

theorem isClosed_cornerSubCube (L r : ℝ) : IsClosed (cornerSubCube L r) := by
  have h : cornerSubCube L r = ⋂ j : Fin 3, {x : R3 | |x j + L / 2| ≤ r} := by
    ext x; simp [cornerSubCube]
  rw [h]
  exact isClosed_iInter fun j => isClosed_le
    (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.add continuous_const).abs) continuous_const

/-- **Compact reflected perturbation:** with the measured-faces collar, `cornerReflect L γ - 1`
is supported in the closed cube `|x j + L/2| ≤ L - δ`, strictly inside the doubled corner cube
`[-3L/2, L/2]³` (half-side `L`). -/
theorem tsupport_cornerReflect_sub_one_subset {L δ : ℝ} {γ : R3 → ℝ}
    (hcol : HasMeasuredFacesCollar L δ γ) :
    tsupport (fun x => cornerReflect L γ x - 1) ⊆ cornerSubCube L (L - δ) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_cornerSubCube L (L - δ))
  by_contra hnot
  apply hx
  simp only [cornerSubCube, Set.mem_ofPred_eq, not_forall, not_le] at hnot
  obtain ⟨j, hj⟩ := hnot
  change cornerReflect L γ x - 1 = 0
  rw [cornerReflect_eq_one_of_far hcol ⟨j, hj.le⟩, sub_self]

/-- Wedge collar: on `{x 1, x 2 ≥ -L/2}`, `γ = 1` within `δ` of `{x 0 = ±L/2}`, `{x 1 = L/2}`,
`{x 2 = L/2}` and beyond, unconstrained near and ON `{x 1 = -L/2}` and `{x 2 = -L/2}`. -/
def HasWedgeCollar (L δ : ℝ) (γ : R3 → ℝ) : Prop :=
  ∀ x : R3, -L / 2 ≤ x 1 → -L / 2 ≤ x 2 →
    (L / 2 - δ ≤ |x 0| ∨ L / 2 - δ ≤ x 1 ∨ L / 2 - δ ≤ x 2) → γ x = 1

/-- The closed sub-box `|x 0| ≤ r₀`, `|x 1 + L/2| ≤ r`, `|x 2 + L/2| ≤ r` of the doubled wedge box
`[-L/2, L/2] × [-3L/2, L/2]²`. -/
def wedgeSubBox (L r₀ r : ℝ) : Set R3 :=
  {x : R3 | |x 0| ≤ r₀ ∧ |x 1 + L / 2| ≤ r ∧ |x 2 + L / 2| ≤ r}

theorem isClosed_wedgeSubBox (L r₀ r : ℝ) : IsClosed (wedgeSubBox L r₀ r) := by
  have hc : ∀ j : Fin 3, Continuous fun x : R3 => x j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
  exact (isClosed_le (hc 0).abs continuous_const).inter
    ((isClosed_le ((hc 1).add continuous_const).abs continuous_const).inter
      (isClosed_le ((hc 2).add continuous_const).abs continuous_const))

/-- With the wedge collar, `wedgeReflect L γ - 1` is supported strictly inside the doubled box
`[-L/2, L/2] × [-3L/2, L/2]²`. -/
theorem tsupport_wedgeReflect_sub_one_subset {L δ : ℝ} {γ : R3 → ℝ} (hcol : HasWedgeCollar L δ γ) :
    tsupport (fun x => wedgeReflect L γ x - 1) ⊆ wedgeSubBox L (L / 2 - δ) (L - δ) := by
  refine closure_minimal (fun x hx => ?_) (isClosed_wedgeSubBox L _ _)
  by_contra hnot
  apply hx
  have h1 := negFold_ge L (x 1)
  have h2 := negFold_ge L (x 2)
  have hval : wedgeReflect L γ x = 1 := by
    rw [wedgeReflect_eq_fold]
    refine hcol _ (by rw [wedgeFold_apply_ne (by decide)]; exact h1)
      (by rw [wedgeFold_apply_ne (by decide)]; exact h2) ?_
    rw [wedgeFold_apply_zero, wedgeFold_apply_ne (by decide), wedgeFold_apply_ne (by decide),
      negFold_eq_abs, negFold_eq_abs]
    simp only [wedgeSubBox, Set.mem_ofPred_eq, not_and_or, not_le] at hnot
    rcases hnot with h | h | h
    · left; linarith
    · right; left; linarith
    · right; right; linarith
  change wedgeReflect L γ x - 1 = 0
  rw [hval, sub_self]

end WedgeAndCorner

/-! ## Section 3: Odd Test Functions and 3-Face Local DtN Data -/

section OddTestsAndCornerData

/-- Odd reflection of a test function across `{x j = -L/2}`. -/
def oddReflNeg (j : Fin 3) (L : ℝ) (φ : R3 → ℝ) (x : R3) : ℝ := φ x - φ (reflNeg j L x)

/-- Corner-odd test function: odd under all three face reflections. -/
def cornerOdd (L : ℝ) (φ : R3 → ℝ) : R3 → ℝ :=
  oddReflNeg 0 L (oddReflNeg 1 L (oddReflNeg 2 L φ))

lemma contDiff_oddReflNeg {j : Fin 3} {L : ℝ} {φ : R3 → ℝ} {n : WithTop ℕ∞}
    (hφ : ContDiff ℝ n φ) : ContDiff ℝ n (oddReflNeg j L φ) :=
  hφ.sub (hφ.comp (contDiff_reflNeg j L))

lemma contDiff_cornerOdd {L : ℝ} {φ : R3 → ℝ} {n : WithTop ℕ∞} (hφ : ContDiff ℝ n φ) :
    ContDiff ℝ n (cornerOdd L φ) :=
  contDiff_oddReflNeg (contDiff_oddReflNeg (contDiff_oddReflNeg hφ))

lemma oddReflNeg_eq_zero_of_self {j : Fin 3} {L : ℝ} {φ : R3 → ℝ} {x : R3} (hx : x j = -L / 2) :
    oddReflNeg j L φ x = 0 := by
  unfold oddReflNeg; rw [reflNeg_eq_self hx, sub_self]

lemma oddReflNeg_eq_zero_of_ne {j k : Fin 3} (hkj : k ≠ j) {L c : ℝ} {φ : R3 → ℝ}
    (hφ : ∀ z : R3, z k = c → φ z = 0) {x : R3} (hx : x k = c) : oddReflNeg j L φ x = 0 := by
  unfold oddReflNeg
  rw [hφ x hx, hφ _ (by rw [reflNeg_apply_ne hkj]; exact hx), sub_self]

/-- **Corner-odd tests vanish on all three unmeasured faces.** -/
theorem cornerOdd_eq_zero (L : ℝ) (φ : R3 → ℝ) (j : Fin 3) {x : R3} (hx : x j = -L / 2) :
    cornerOdd L φ x = 0 := by
  unfold cornerOdd
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · exact oddReflNeg_eq_zero_of_self hx
  · exact oddReflNeg_eq_zero_of_ne (by decide) (fun z hz => oddReflNeg_eq_zero_of_self hz) hx
  · exact oddReflNeg_eq_zero_of_ne (by decide) (fun z hz => oddReflNeg_eq_zero_of_ne
      (by decide) (fun w hw => oddReflNeg_eq_zero_of_self hw) hz) hx

lemma boxPoint_apply_self (j : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) : boxPoint b3 j t y j = t := by
  have h := boxPoint_inner_same b3 j t y
  rwa [show ⟪b3 j, boxPoint b3 j t y⟫ = boxPoint b3 j t y j by
    simp [b3, EuclideanSpace.inner_single_left]] at h

/-- `g` vanishes on the three unmeasured faces `{x j = -L/2}` of `Q_L`. -/
def VanishesNegFaces3 (L : ℝ) (g : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) →
    g (boxPoint b3 j (-L / 2) y) = 0

/-- **3-face (50%-boundary) local partial-data weak `H¹(Q_L)` DtN equality:** equal pairings for
every `C²` Dirichlet input `g` and Neumann test `φ` both vanishing on the three unmeasured faces
`{x j = -L/2}`; only the three faces `{x j = +L/2}` are measured. -/
def HasEqualWeakH1CornerFaceDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    VanishesNegFaces3 L g → VanishesNegFaces3 L φ →
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num)))

theorem vanishesNegFaces3_cornerOdd (L : ℝ) (φ : R3 → ℝ) : VanishesNegFaces3 L (cornerOdd L φ) :=
  fun j y _ => cornerOdd_eq_zero L φ j (boxPoint_apply_self j _ y)

/-- **Corner-odd functions are admissible 3-face data:** equal 3-face local DtN data give equal
pairings on every pair of corner-odd `C²` inputs. -/
theorem weakAnisoDtNPairing_cornerOdd_eq {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hdtn : HasEqualWeakH1CornerFaceDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂)
    {g φ : R3 → ℝ} (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ) :
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₁) (isAnisoElliptic_isoMat3 hbnd₁)
      (embH1 L hL (cornerOdd L g) ((contDiff_cornerOdd hg).of_le (by norm_num)))
      (embH1 L hL (cornerOdd L φ) ((contDiff_cornerOdd hφ).of_le (by norm_num))) =
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ₂) (isAnisoElliptic_isoMat3 hbnd₂)
      (embH1 L hL (cornerOdd L g) ((contDiff_cornerOdd hg).of_le (by norm_num)))
      (embH1 L hL (cornerOdd L φ) ((contDiff_cornerOdd hφ).of_le (by norm_num))) :=
  hdtn _ _ (contDiff_cornerOdd hg) (contDiff_cornerOdd hφ) (vanishesNegFaces3_cornerOdd L g)
    (vanishesNegFaces3_cornerOdd L φ)

end OddTestsAndCornerData

/-! ## Section 4: Corner-Peaked Witness (`γ ≠ 1` on All Three Unmeasured Faces) -/

section CornerPeakedWitness

/-- `C²` conductivity peaked at the corner `(-L/2, -L/2, -L/2)`:
`1 + c ∏_j b(x j + L/2)` with `AH67`'s `C²` bump `b = isakovBump1D (L/2)`. -/
def cornerPeakedCond (L c : ℝ) (x : R3) : ℝ :=
  1 + c * (isakovBump1D (L / 2) (x 0 + L / 2) * isakovBump1D (L / 2) (x 1 + L / 2) *
    isakovBump1D (L / 2) (x 2 + L / 2))

/-- The corner point `(-L/2, -L/2, -L/2)`, lying on all three unmeasured faces. -/
def negCorner (L : ℝ) : R3 := mk3 (-L / 2) (-L / 2) (-L / 2)

theorem contDiff_cornerPeakedCond {L : ℝ} (hL : 0 < L) (c : ℝ) :
    ContDiff ℝ 2 (cornerPeakedCond L c) := by
  have hb := contDiff_isakovBump1D (half_pos hL)
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 fun x : R3 => isakovBump1D (L / 2) (x j + L / 2) :=
    fun j => hb.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.add contDiff_const)
  exact contDiff_const.add (contDiff_const.mul (((hc 0).mul (hc 1)).mul (hc 2)))

theorem cornerPeakedCond_bounds {L c : ℝ} (hL : 0 < L) (hc : 0 < c) (x : R3) :
    1 ≤ cornerPeakedCond L c x ∧ cornerPeakedCond L c x ≤ 1 + c := by
  have hb := fun t => isakovBump1D_bounds (r := L / 2) (t := t) (half_pos hL)
  obtain ⟨h0, h0'⟩ := hb (x 0 + L / 2)
  obtain ⟨h1, h1'⟩ := hb (x 1 + L / 2)
  obtain ⟨h2, h2'⟩ := hb (x 2 + L / 2)
  have hp : 0 ≤ isakovBump1D (L / 2) (x 0 + L / 2) * isakovBump1D (L / 2) (x 1 + L / 2) *
      isakovBump1D (L / 2) (x 2 + L / 2) := by positivity
  have hp' : isakovBump1D (L / 2) (x 0 + L / 2) * isakovBump1D (L / 2) (x 1 + L / 2) *
      isakovBump1D (L / 2) (x 2 + L / 2) ≤ 1 := by
    exact (mul_le_mul (mul_le_mul h0' h1' h1 zero_le_one) h2' h2 (by norm_num)).trans
      (by norm_num)
  unfold cornerPeakedCond
  constructor <;> nlinarith

theorem cornerPeakedCond_negCorner {L : ℝ} (hL : 0 < L) (c : ℝ) :
    cornerPeakedCond L c (negCorner L) = 1 + c := by
  unfold cornerPeakedCond negCorner
  simp only [mk3_0, mk3_1, mk3_2, show -L / 2 + L / 2 = 0 by ring,
    isakovBump1D_zero (half_pos hL)]
  ring

theorem negCorner_apply (L : ℝ) (j : Fin 3) : negCorner L j = -L / 2 := by
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rfl

theorem cornerPeakedCond_collar {L : ℝ} (hL : 0 < L) (c : ℝ) :
    HasMeasuredFacesCollar L (L / 2) (cornerPeakedCond L c) := by
  intro x _ ⟨j, hj⟩
  have hz : isakovBump1D (L / 2) (x j + L / 2) = 0 :=
    isakovBump1D_eq_zero_of_ge (by rw [abs_of_nonneg (by linarith)]; linarith)
  unfold cornerPeakedCond
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;> rw [hz] <;> ring

private lemma hasDerivAt_bump_shift {L : ℝ} (hL : 0 < L) :
    HasDerivAt (fun t : ℝ => isakovBump1D (L / 2) t) 0 0 := by
  have h := ((contDiff_isakovBump1D (half_pos hL)).differentiable (by norm_num) 0).hasDerivAt
  rwa [deriv_isakovBump1D_zero (half_pos hL)] at h

/-- **Zero normal derivative on each unmeasured face:** `∂_j γ = 0` on `{x j = -L/2}`. -/
theorem cornerPeakedCond_normal_deriv {L : ℝ} (hL : 0 < L) (c : ℝ) (j : Fin 3) (x : R3)
    (hx : x j = -L / 2) : fderiv ℝ (cornerPeakedCond L c) x (b3 j) = 0 := by
  rw [fderiv_apply_eq_deriv_line _
    ((contDiff_cornerPeakedCond hL c).differentiable (by norm_num) x)]
  have hcoord : ∀ (t : ℝ) (k : Fin 3), (x + t • b3 j) k + L / 2 =
      if k = j then t else x k + L / 2 := fun t k => by
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, b3_apply']
    split_ifs with h
    · subst h; rw [hx]; ring
    · ring
  have hB := hasDerivAt_bump_shift hL
  set B := isakovBump1D (L / 2)
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · have heq : (fun t : ℝ => cornerPeakedCond L c (x + t • b3 0)) =
        fun t => 1 + c * (B t * B (x 1 + L / 2) * B (x 2 + L / 2)) := funext fun t => by
      unfold cornerPeakedCond; rw [hcoord, hcoord, hcoord]; simp [B]
    rw [heq]
    have h := ((hB.mul_const (B (x 1 + L / 2))).mul_const (B (x 2 + L / 2))).const_mul c
      |>.const_add 1
    rw [h.deriv]; ring
  · have heq : (fun t : ℝ => cornerPeakedCond L c (x + t • b3 1)) =
        fun t => 1 + c * (B (x 0 + L / 2) * B t * B (x 2 + L / 2)) := funext fun t => by
      unfold cornerPeakedCond; rw [hcoord, hcoord, hcoord]; simp [B]
    rw [heq]
    have h := ((hB.const_mul (B (x 0 + L / 2))).mul_const (B (x 2 + L / 2))).const_mul c
      |>.const_add 1
    rw [h.deriv]; ring
  · have heq : (fun t : ℝ => cornerPeakedCond L c (x + t • b3 2)) =
        fun t => 1 + c * (B (x 0 + L / 2) * B (x 1 + L / 2) * B t) := funext fun t => by
      unfold cornerPeakedCond; rw [hcoord, hcoord, hcoord]; simp [B]
    rw [heq]
    have h := (hB.const_mul (B (x 0 + L / 2) * B (x 1 + L / 2))).const_mul c |>.const_add 1
    rw [h.deriv]; ring

/-- **Corner-peaked witness:** `C²`, `1 ≤ γ ≤ 1 + c`, `γ = 1 + c ≠ 1` at the corner lying on all
three unmeasured faces, `∂_j γ = 0` on each `{x j = -L/2}`, the measured-faces collar with
`δ = L/2`, and a `C²` corner reflection whose perturbation is supported in the closed cube
`|x j + L/2| ≤ L/2` inside `[-3L/2, L/2]³`. -/
theorem corner_peaked_witness {L c : ℝ} (hL : 0 < L) (hc : 0 < c) :
    let γ := cornerPeakedCond L c
    ContDiff ℝ 2 γ ∧ (∀ x, 1 ≤ γ x ∧ γ x ≤ 1 + c) ∧
    (∀ j : Fin 3, negCorner L j = -L / 2) ∧ γ (negCorner L) ≠ 1 ∧
    (∀ (j : Fin 3) (x : R3), x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) ∧
    HasMeasuredFacesCollar L (L / 2) γ ∧ ContDiff ℝ 2 (cornerReflect L γ) ∧
    tsupport (fun x => cornerReflect L γ x - 1) ⊆ cornerSubCube L (L - L / 2) := by
  refine ⟨contDiff_cornerPeakedCond hL c, cornerPeakedCond_bounds hL hc, negCorner_apply L,
    by rw [cornerPeakedCond_negCorner hL]; linarith, cornerPeakedCond_normal_deriv hL c,
    cornerPeakedCond_collar hL c,
    contDiff_cornerReflect (contDiff_cornerPeakedCond hL c) (cornerPeakedCond_normal_deriv hL c),
    tsupport_cornerReflect_sub_one_subset (cornerPeakedCond_collar hL c)⟩

end CornerPeakedWitness

/-! ## Section 5: Linear-Phase Obstruction for Multi-Face Isakov Reflection -/

section LinearPhaseObstruction

/-- **Reflected cross-term exponent:** for the linear phase `⟪ω, ·⟫`,
`⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = ω j (2 x j + L)`. In Isakov's 4-term product this is the real
exponent (times `τ`) left in the cross term; it is bounded in `τ` only if `ω j = 0`. -/
theorem inner_sub_inner_reflNeg (ω : R3) (j : Fin 3) (L : ℝ) (x : R3) :
    ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = ω j * (2 * x j + L) := by
  rw [← inner_sub_right, reflNeg_eq_sub, sub_sub_cancel, real_inner_smul_right,
    show ⟪ω, b3 j⟫ = ω j by simp [b3, EuclideanSpace.inner_single_right]]
  ring

/-- **Wedge obstruction:** a CGO direction whose cross terms stay bounded under both wedge
reflections (`ω 1 = ω 2 = 0`) is a multiple of the edge axis `b3 0`. -/
theorem wedge_bounded_direction_on_edge {ω : R3}
    (h : ∀ (j : Fin 3), j ≠ 0 → ∀ (L : ℝ) (x : R3), ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = 0) :
    ω = ω 0 • b3 0 := by
  have hz : ∀ j : Fin 3, j ≠ 0 → ω j = 0 := fun j hj => by
    have h1 := h j hj 0 (b3 j)
    rw [inner_sub_inner_reflNeg, b3_apply_self] at h1
    linarith
  ext k
  rw [PiLp.smul_apply, smul_eq_mul, b3_apply']
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right hk, hz k hk, mul_zero]

/-- **Corner obstruction:** no nonzero CGO direction keeps all three corner cross terms bounded,
so `AH67`'s linear-phase Isakov argument cannot treat three orthogonal unmeasured faces. -/
theorem corner_bounded_direction_eq_zero {ω : R3}
    (h : ∀ (j : Fin 3) (L : ℝ) (x : R3), ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = 0) : ω = 0 := by
  ext k
  have h1 := h k 0 (b3 k)
  rw [inner_sub_inner_reflNeg, b3_apply_self] at h1
  rw [PiLp.zero_apply]; linarith

/-- In the wedge case the CGO frequency `ξ = Im ζ₁ + Im ζ₂` must be orthogonal to the edge axis
(`ξ 0 = 0`), so Isakov's argument only reaches the plane `{ξ 0 = 0}` of Fourier space. -/
theorem wedge_frequency_on_plane {ω A₁ A₂ : R3} (hω : ω = ω 0 • b3 0) (hω0 : ω 0 ≠ 0)
    (h₁ : ⟪ω, A₁⟫ = 0) (h₂ : ⟪ω, A₂⟫ = 0) : (A₁ + A₂) 0 = 0 := by
  have hin : ∀ A : R3, ⟪ω, A⟫ = ω 0 * A 0 := fun A => by
    conv_lhs => rw [hω]
    rw [real_inner_smul_left, show ⟪b3 0, A⟫ = A 0 by simp [b3, EuclideanSpace.inner_single_left]]
  rw [hin] at h₁ h₂
  rw [PiLp.add_apply]
  have e1 : A₁ 0 = 0 := (mul_eq_zero.mp h₁).resolve_left hω0
  have e2 : A₂ 0 = 0 := (mul_eq_zero.mp h₂).resolve_left hω0
  rw [e1, e2, add_zero]

end LinearPhaseObstruction

/-! ## Section 6: Kenig–Salo `ℤ/2 × ℤ/2` KSU Pole Symmetry (`AH75b`) -/

section KSUPoleSymmetry

/-- The 2-face-symmetric shifted KSU pole `x_* = (a, -L/2, -L/2)`, on both reflection planes. -/
def wedgePole (a L : ℝ) : R3 := mk3 a (-L / 2) (-L / 2)

lemma wedgePole_apply_1 (a L : ℝ) : wedgePole a L 1 = -L / 2 := rfl
lemma wedgePole_apply_2 (a L : ℝ) : wedgePole a L 2 = -L / 2 := rfl

/-- `|x - x_*|` is invariant under both wedge reflections. -/
theorem norm_reflNeg_sub_wedgePole {j : Fin 3} (hj : j ≠ 0) (a L : ℝ) (x : R3) :
    ‖reflNeg j L x - wedgePole a L‖ = ‖x - wedgePole a L‖ := by
  refine norm_reflNeg_sub ?_ x
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact wedgePole_apply_1 a L
  · exact wedgePole_apply_2 a L

/-- `|x - x_*|²` is invariant under both wedge reflections. -/
theorem norm_sq_reflNeg_sub_wedgePole {j : Fin 3} (hj : j ≠ 0) (a L : ℝ) (x : R3) :
    ‖reflNeg j L x - wedgePole a L‖ ^ 2 = ‖x - wedgePole a L‖ ^ 2 := by
  rw [norm_reflNeg_sub_wedgePole hj]

/-- The KSU logarithmic Carleman weight `-log |x - x_*|`. -/
def ksuWedgeLogWeight (a L : ℝ) (x : R3) : ℝ := -Real.log ‖x - wedgePole a L‖

/-- **Exact invariance of the KSU logarithmic weight** under `R₁` and `R₂`. -/
theorem ksuWedgeLogWeight_reflNeg {j : Fin 3} (hj : j ≠ 0) (a L : ℝ) (x : R3) :
    ksuWedgeLogWeight a L (reflNeg j L x) = ksuWedgeLogWeight a L x := by
  unfold ksuWedgeLogWeight; rw [norm_reflNeg_sub_wedgePole hj]

/-- Invariance under the composite `R₁ R₂` (the whole `ℤ/2 × ℤ/2` group). -/
theorem ksuWedgeLogWeight_reflNeg_both (a L : ℝ) (x : R3) :
    ksuWedgeLogWeight a L (reflNeg 1 L (reflNeg 2 L x)) = ksuWedgeLogWeight a L x := by
  rw [ksuWedgeLogWeight_reflNeg (by decide), ksuWedgeLogWeight_reflNeg (by decide)]

/-- Shift `(0, L/2, L/2)` taking `x_* = (a, -L/2, -L/2)` to `AH70`'s pole `(a, 0, 0)`. -/
def wedgeShift (L : ℝ) : R3 := mk3 0 (L / 2) (L / 2)

theorem wedgePole_add_wedgeShift (a L : ℝ) : wedgePole a L + wedgeShift L = mk3 a 0 0 := by
  ext k
  rw [PiLp.add_apply]
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl <;>
    simp [wedgePole, wedgeShift] <;> ring

/-- **`AH70`'s smoothed squared distance, shifted to the pole `x_*`, is wedge-invariant.** -/
theorem ksuRSq_reflNeg_add_wedgeShift {a m : ℝ} (hm : 0 < m) (hma : m < a) {j : Fin 3}
    (hj : j ≠ 0) (L : ℝ) (x : R3) :
    ksuRSq hm hma (reflNeg j L x + wedgeShift L) = ksuRSq hm hma (x + wedgeShift L) := by
  unfold ksuRSq ksuNegY0
  simp only [PiLp.add_apply]
  rw [reflNeg_apply_ne (show (0 : Fin 3) ≠ j from fun h => hj h.symm)]
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · rw [reflNeg_apply_self, reflNeg_apply_ne (by decide)]
    simp [wedgeShift]; ring
  · rw [reflNeg_apply_self, reflNeg_apply_ne (by decide)]
    simp [wedgeShift]; ring

/-- **`AH70`'s smoothed KSU weight `φ_σ`, shifted to the pole `x_*`, is wedge-invariant.** -/
theorem ksuPhi_reflNeg_add_wedgeShift {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α : ℝ)
    {j : Fin 3} (hj : j ≠ 0) (L : ℝ) (x : R3) :
    ksuPhi hm hma σ α (reflNeg j L x + wedgeShift L) = ksuPhi hm hma σ α (x + wedgeShift L) := by
  unfold ksuPhi ksuLogR; rw [ksuRSq_reflNeg_add_wedgeShift hm hma hj]

/-- **The pole is outside the closed cube:** `|x - x_*| ≥ a - L/2 > 0` on `Q_L` when `a > L/2`. -/
theorem wedgePole_dist_ge {a L : ℝ} {x : R3} (hx : ∀ j : Fin 3, |x j| ≤ L / 2) :
    a - L / 2 ≤ ‖x - wedgePole a L‖ := by
  have h := PiLp.norm_apply_le (x - wedgePole a L) 0
  rw [PiLp.sub_apply, show wedgePole a L 0 = a from rfl, Real.norm_eq_abs] at h
  have h0 := (abs_le.mp (hx 0)).2
  calc a - L / 2 ≤ |x 0 - a| := by rw [abs_sub_comm]; exact (le_abs_self _).trans' (by linarith)
    _ ≤ _ := h

/-- **KSU face geometry for the wedge pole:** `{x 0 = L/2}` is the only front face
(`(x - x_*) · ν < 0`); `{x 0 = -L/2}`, `{x 1 = L/2}`, `{x 2 = L/2}` are back faces
(`(x - x_*) · ν > 0`); the reflection faces `{x 1 = -L/2}`, `{x 2 = -L/2}` are tangent
(`(x - x_*) · ν = 0`), which is exactly why they can be reflected away. -/
theorem wedgePole_face_signs {a L : ℝ} (hL : 0 < L) (ha : L / 2 < a) (x : R3) :
    (x 0 = L / 2 → (x - wedgePole a L) 0 < 0) ∧
    (x 0 = -L / 2 → 0 < -(x - wedgePole a L) 0) ∧
    (x 1 = L / 2 → 0 < (x - wedgePole a L) 1) ∧
    (x 2 = L / 2 → 0 < (x - wedgePole a L) 2) ∧
    (x 1 = -L / 2 → (x - wedgePole a L) 1 = 0) ∧
    (x 2 = -L / 2 → (x - wedgePole a L) 2 = 0) := by
  simp only [PiLp.sub_apply, show wedgePole a L 0 = a from rfl, wedgePole_apply_1,
    wedgePole_apply_2]
  refine ⟨fun h => by rw [h]; linarith, fun h => by rw [h]; linarith, fun h => by rw [h]; linarith,
    fun h => by rw [h]; linarith, fun h => by rw [h]; ring, fun h => by rw [h]; ring⟩

/-- **Doubled-box conductivity lift (`AH75b`, conductivity level):** with `∂₁ γ = 0` on
`{x 1 = -L/2}`, `∂₂ γ = 0` on `{x 2 = -L/2}` (zero collar there) and the wedge collar on the
other four faces, `wedgeReflect L γ` is `C²`, equals `γ` on `Q_L`, is invariant under `R₁` and
`R₂`, keeps the bounds, and `wedgeReflect L γ - 1` is supported strictly inside the doubled box
`[-L/2, L/2] × [-3L/2, L/2]²`. -/
theorem wedge_doubled_box_lift {L δ c_min C_max : ℝ} {γ : R3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hnd₁ : ∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0)
    (hnd₂ : ∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0)
    (hcol : HasWedgeCollar L δ γ) :
    ContDiff ℝ 2 (wedgeReflect L γ) ∧
    (∀ x : R3, -L / 2 ≤ x 1 → -L / 2 ≤ x 2 → wedgeReflect L γ x = γ x) ∧
    (∀ x : R3, wedgeReflect L γ (reflNeg 1 L x) = wedgeReflect L γ x) ∧
    (∀ x : R3, wedgeReflect L γ (reflNeg 2 L x) = wedgeReflect L γ x) ∧
    (∀ x, c_min ≤ wedgeReflect L γ x ∧ wedgeReflect L γ x ≤ C_max) ∧
    tsupport (fun x => wedgeReflect L γ x - 1) ⊆ wedgeSubBox L (L / 2 - δ) (L - δ) :=
  ⟨contDiff_wedgeReflect hγ hnd₁ hnd₂, fun _ h1 h2 => wedgeReflect_of_mem h1 h2,
    wedgeReflect_reflNeg (by decide) L γ, wedgeReflect_reflNeg (by decide) L γ,
    wedgeReflect_bounds hbnd, tsupport_wedgeReflect_sub_one_subset hcol⟩

end KSUPoleSymmetry

/-! ## Section 7: Weak `H¹` Single-Face DtN Lift to the Doubled Box -/

section DoubledBoxLift

open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D

/-- Diagonal linear map `y ↦ (a y 0, b y 1, c y 2)`. -/
def diagLM (a b c : ℝ) : R3 →ₗ[ℝ] R3 where
  toFun y := mk3 (a * y 0) (b * y 1) (c * y 2)
  map_add' y z := by ext k; fin_cases k <;> simp [mk3] <;> ring
  map_smul' r y := by ext k; fin_cases k <;> simp [mk3] <;> ring

def diagCLM (a b c : ℝ) : R3 →L[ℝ] R3 := LinearMap.toContinuousLinearMap (diagLM a b c)

lemma diagCLM_apply (a b c : ℝ) (y : R3) : diagCLM a b c y = mk3 (a * y 0) (b * y 1) (c * y 2) :=
  rfl

/-- Linear part of the reference-cube chart: `y ↦ (y 0 / 2, y 1, y 2)`. -/
abbrev dblLin : R3 →L[ℝ] R3 := diagCLM (1 / 2) 1 1

lemma dblLin_apply (y : R3) : dblLin y = mk3 (1 / 2 * y 0) (1 * y 1) (1 * y 2) := rfl

/-- Chart from the side-`2L` reference cube `(-L, L]³` onto the doubled box
`(-L/2, L/2] × (-3L/2, L/2]²`. -/
def dblT (L : ℝ) (y : R3) : R3 := mk3 (y 0 / 2) (y 1 - L / 2) (y 2 - L / 2)

def dblTinv (L : ℝ) (x : R3) : R3 := mk3 (2 * x 0) (x 1 + L / 2) (x 2 + L / 2)

@[simp] lemma dblT_0 (L : ℝ) (y : R3) : dblT L y 0 = y 0 / 2 := rfl
@[simp] lemma dblT_1 (L : ℝ) (y : R3) : dblT L y 1 = y 1 - L / 2 := rfl
@[simp] lemma dblT_2 (L : ℝ) (y : R3) : dblT L y 2 = y 2 - L / 2 := rfl
@[simp] lemma dblTinv_0 (L : ℝ) (x : R3) : dblTinv L x 0 = 2 * x 0 := rfl
@[simp] lemma dblTinv_1 (L : ℝ) (x : R3) : dblTinv L x 1 = x 1 + L / 2 := rfl
@[simp] lemma dblTinv_2 (L : ℝ) (x : R3) : dblTinv L x 2 = x 2 + L / 2 := rfl

lemma dblT_eq (L : ℝ) (y : R3) : dblT L y = dblLin y + mk3 0 (-L / 2) (-L / 2) := by
  ext k; fin_cases k <;> simp [dblLin_apply, dblT] <;> ring

lemma dblT_dblTinv (L : ℝ) (x : R3) : dblT L (dblTinv L x) = x := by
  ext k; fin_cases k <;> simp

lemma dblTinv_dblT (L : ℝ) (y : R3) : dblTinv L (dblT L y) = y := by
  ext k; fin_cases k <;> simp; ring

lemma hasFDerivAt_dblT (L : ℝ) (y : R3) : HasFDerivAt (dblT L) dblLin y := by
  rw [show dblT L = fun y => dblLin y + mk3 0 (-L / 2) (-L / 2) from funext (dblT_eq L)]
  exact dblLin.hasFDerivAt.add_const _

lemma contDiff_dblT (L : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (dblT L) := by
  rw [show dblT L = fun y => dblLin y + mk3 0 (-L / 2) (-L / 2) from funext (dblT_eq L)]
  exact dblLin.contDiff.add contDiff_const

lemma contDiff_dblTinv (L : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (dblTinv L) := by
  have h : dblTinv L = fun x => diagCLM 2 1 1 x + mk3 0 (L / 2) (L / 2) := by
    funext x; ext k; fin_cases k <;> simp [diagCLM_apply, dblTinv, mk3]
  rw [h]
  exact (diagCLM 2 1 1).contDiff.add contDiff_const

lemma det_diagCLM (a b c : ℝ) : (diagCLM a b c).det = a * b * c := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  rw [Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, diagCLM, diagLM, mk3]


lemma diagCLM_single (a b c : ℝ) (i : Fin 3) :
    diagCLM a b c (EuclideanSpace.single i 1) = ![a, b, c] i • EuclideanSpace.single i 1 := by
  ext k; fin_cases i <;> fin_cases k <;> simp [diagCLM_apply, mk3]

/-- Chain rule through a diagonal affine map. -/
lemma gradVec_comp_diag {u : R3 → ℝ} {a b c : ℝ} (v y : R3)
    (hu : DifferentiableAt ℝ u (diagCLM a b c y + v)) :
    gradVec (fun z => u (diagCLM a b c z + v)) y =
      fun i => ![a, b, c] i * gradVec u (diagCLM a b c y + v) i := by
  have hT : HasFDerivAt (fun z => diagCLM a b c z + v) (diagCLM a b c) y :=
    (diagCLM a b c).hasFDerivAt.add_const v
  funext i
  unfold gradVec
  change fderiv ℝ (u ∘ fun z => diagCLM a b c z + v) y _ = _
  rw [(hu.hasFDerivAt.comp y hT).fderiv, ContinuousLinearMap.comp_apply, diagCLM_single,
    map_smul, smul_eq_mul]

lemma reflNeg_zero_eq_diag (j : Fin 3) (y : R3) :
    reflNeg j 0 y = diagCLM (if (0 : Fin 3) = j then -1 else 1) (if (1 : Fin 3) = j then -1 else 1)
      (if (2 : Fin 3) = j then -1 else 1) y + 0 := by
  rw [add_zero]
  ext k; fin_cases k <;> fin_cases j <;> simp [reflNeg_apply, diagCLM_apply, mk3]

lemma dblT_eq_diag (L : ℝ) (y : R3) :
    dblT L y = diagCLM (1 / 2) 1 1 y + mk3 0 (-L / 2) (-L / 2) := dblT_eq L y

lemma dblT_reflNeg {j : Fin 3} (hj : j ≠ 0) (L : ℝ) (y : R3) :
    dblT L (reflNeg j 0 y) = reflNeg j L (dblT L y) := by
  ext k; fin_cases j
  · exact absurd rfl hj
  all_goals (fin_cases k <;> simp [reflNeg_apply]; ring)

/-! ### Weighted diagonal energy densities -/

/-- Weighted diagonal Dirichlet density `ρ (a₀ (∂₀w)² + a₁ (∂₁w)² + a₂ (∂₂w)²)`. -/
def wDens (ρ : R3 → ℝ) (a₀ a₁ a₂ : ℝ) (w : R3 → ℝ) (y : R3) : ℝ :=
  ρ y * (a₀ * gradVec w y 0 ^ 2 + a₁ * gradVec w y 1 ^ 2 + a₂ * gradVec w y 2 ^ 2)

lemma dot_isoMat3 (γ u : R3 → ℝ) (x : R3) :
    dotProduct (gradVec u x) ((isoMat3 γ x).mulVec (gradVec u x)) = wDens γ 1 1 1 u x := by
  simp only [isoMat3, wDens, dotProduct, Matrix.smul_mulVec, Matrix.one_mulVec,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  ring

/-- Conductivity of the doubled box transported to the reference cube `(-L, L]³`. -/
def dblMat (L : ℝ) (γ : R3 → ℝ) : AnisoMatR 3 :=
  fun y => wedgeReflect L γ (dblT L y) • Matrix.diagonal ![2, 1 / 2, 1 / 2]

/-- Weight of the reference-cube density. -/
def dblRho (L : ℝ) (γ : R3 → ℝ) (y : R3) : ℝ := wedgeReflect L γ (dblT L y)

lemma dot_dblMat (L : ℝ) (γ u : R3 → ℝ) (y : R3) :
    dotProduct (gradVec u y) ((dblMat L γ y).mulVec (gradVec u y)) =
      wDens (dblRho L γ) 2 (1 / 2) (1 / 2) u y := by
  simp only [dblMat, dblRho, wDens, dotProduct, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  simp
  ring

lemma wDens_dbl_comp_dblT {L : ℝ} {γ u : R3 → ℝ} (hu : Differentiable ℝ u) (y : R3) :
    wDens (dblRho L γ) 2 (1 / 2) (1 / 2) (u ∘ dblT L) y =
      1 / 2 * wDens (wedgeReflect L γ) 1 1 1 u (dblT L y) := by
  have h : u ∘ dblT L = fun z => u (diagCLM (1 / 2) 1 1 z + mk3 0 (-L / 2) (-L / 2)) :=
    funext fun z => by simp only [Function.comp_apply, dblT_eq_diag]
  rw [h]
  unfold wDens
  rw [gradVec_comp_diag _ y (hu _), ← dblT_eq_diag]
  simp [dblRho]
  ring

lemma wDens_dbl_comp_reflNeg {L : ℝ} {γ u : R3 → ℝ} {j : Fin 3} (hj : j ≠ 0)
    (hu : Differentiable ℝ u) (y : R3) :
    wDens (dblRho L γ) 2 (1 / 2) (1 / 2) (u ∘ reflNeg j 0) y =
      wDens (dblRho L γ) 2 (1 / 2) (1 / 2) u (reflNeg j 0 y) := by
  have h : u ∘ reflNeg j 0 = fun z => u (diagCLM (if (0 : Fin 3) = j then -1 else 1)
      (if (1 : Fin 3) = j then -1 else 1) (if (2 : Fin 3) = j then -1 else 1) z + 0) :=
    funext fun z => by simp only [Function.comp_apply, reflNeg_zero_eq_diag]
  rw [h]
  unfold wDens
  rw [gradVec_comp_diag _ y (hu _), ← reflNeg_zero_eq_diag]
  have hρ : dblRho L γ (reflNeg j 0 y) = dblRho L γ y := by
    unfold dblRho; rw [dblT_reflNeg hj, wedgeReflect_reflNeg hj]
  rw [hρ]
  fin_cases j <;> simp


/-! ### Null coordinate planes, diagonal changes of variables and half-splits -/

lemma volume_coord_plane (k : Fin 3) (c : ℝ) : volume {y : R3 | y k = c} = 0 := by
  let p : Submodule ℝ R3 := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).toLinearMap
  have hp : p ≠ ⊤ := by
    intro h
    have hmem : (EuclideanSpace.single k (1 : ℝ) : R3) ∈ p := h ▸ Submodule.mem_top
    simp [p] at hmem
  have h0 : volume {y : R3 | y k = 0} = 0 := by
    have := Measure.addHaar_submodule (volume : Measure R3) p hp
    convert this using 2
    ext y; simp [p]
  have hset : {y : R3 | y k = c} =
      (fun y => y + (-c) • (EuclideanSpace.single k (1 : ℝ) : R3)) ⁻¹' {y | y k = 0} := by
    have hs : (EuclideanSpace.single k (1 : ℝ) : R3) k = 1 := by simp
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_preimage, PiLp.add_apply, PiLp.smul_apply, hs,
      smul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [hset, measure_preimage_add_right]; exact h0

/-- The finitely many coordinate planes `{y k ∈ {-L, 0, L}}` form a null set. -/
def gridPlanes (L : ℝ) : Set R3 := {y | ∃ k : Fin 3, y k = L ∨ y k = -L ∨ y k = 0}

lemma volume_gridPlanes (L : ℝ) : volume (gridPlanes L) = 0 := by
  have hsub : gridPlanes L ⊆ ⋃ k : Fin 3,
      ({y : R3 | y k = L} ∪ {y | y k = -L} ∪ {y | y k = 0}) := by
    rintro y ⟨k, hk⟩
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rcases hk with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
  exact measure_union_null (measure_union_null (volume_coord_plane k L)
    (volume_coord_plane k (-L))) (volume_coord_plane k 0)

lemma ae_eq_of_sdiff_gridPlanes {L : ℝ} {s t : Set R3} (h1 : s \ t ⊆ gridPlanes L)
    (h2 : t \ s ⊆ gridPlanes L) : s =ᵐ[volume] t :=
  ae_eq_set.mpr ⟨measure_mono_null h1 (volume_gridPlanes L),
    measure_mono_null h2 (volume_gridPlanes L)⟩

lemma injective_diagCLM {a b c : ℝ} (habc : a * b * c ≠ 0) :
    Function.Injective (diagCLM a b c) := by
  intro y z h
  have ha : a ≠ 0 := by intro h0; apply habc; simp [h0]
  have hb : b ≠ 0 := by intro h0; apply habc; simp [h0]
  have hc : c ≠ 0 := by intro h0; apply habc; simp [h0]
  have h0 := congrArg (fun w : R3 => w 0) h
  have h1 := congrArg (fun w : R3 => w 1) h
  have h2 := congrArg (fun w : R3 => w 2) h
  simp only [diagCLM_apply, mk3_0, mk3_1, mk3_2] at h0 h1 h2
  ext k; fin_cases k
  · exact mul_left_cancel₀ ha h0
  · exact mul_left_cancel₀ hb h1
  · exact mul_left_cancel₀ hc h2

/-- Change of variables through a diagonal affine map. -/
lemma setIntegral_image_diag {a b c : ℝ} (habc : a * b * c ≠ 0) (v : R3) {s : Set R3}
    (hs : MeasurableSet s) (F : R3 → ℝ) :
    ∫ x in (fun y => diagCLM a b c y + v) '' s, F x =
      |a * b * c| * ∫ y in s, F (diagCLM a b c y + v) := by
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (f' := fun _ => diagCLM a b c)
    (fun y _ => ((diagCLM a b c).hasFDerivAt.add_const v).hasFDerivWithinAt)
    (fun y _ z _ h => injective_diagCLM habc (add_right_cancel h)) F]
  simp only [det_diagCLM, smul_eq_mul]
  rw [integral_const_mul]

lemma reflSign_prod (j : Fin 3) :
    |(if (0 : Fin 3) = j then (-1 : ℝ) else 1) * (if (1 : Fin 3) = j then -1 else 1) *
      (if (2 : Fin 3) = j then -1 else 1)| = 1 := by
  fin_cases j <;> simp

lemma reflSign_prod_ne (j : Fin 3) :
    (if (0 : Fin 3) = j then (-1 : ℝ) else 1) * (if (1 : Fin 3) = j then -1 else 1) *
      (if (2 : Fin 3) = j then -1 else 1) ≠ 0 := by
  fin_cases j <;> simp

/-- Integrals are invariant under the coordinate reflection `y j ↦ -y j`. -/
lemma setIntegral_image_reflNeg (j : Fin 3) {s : Set R3} (hs : MeasurableSet s) (F : R3 → ℝ) :
    ∫ x in reflNeg j 0 '' s, F x = ∫ y in s, F (reflNeg j 0 y) := by
  have h := setIntegral_image_diag (reflSign_prod_ne j) 0 hs F
  rw [reflSign_prod, one_mul] at h
  have hf : reflNeg j 0 = fun y => diagCLM (if (0 : Fin 3) = j then (-1 : ℝ) else 1)
      (if (1 : Fin 3) = j then -1 else 1) (if (2 : Fin 3) = j then -1 else 1) y + 0 :=
    funext (reflNeg_zero_eq_diag j)
  rw [hf]; exact h

/-- **Half-split:** for a set and an integrand symmetric under `y j ↦ -y j`, the integral is twice
the integral over the half `{y j > 0}`. -/
lemma setIntegral_eq_two_mul_pos {j : Fin 3} {s : Set R3} (hs : MeasurableSet s)
    (hsym : ∀ y, reflNeg j 0 y ∈ s ↔ y ∈ s) {F : R3 → ℝ} (hF : IntegrableOn F s)
    (hFsym : ∀ y, F (reflNeg j 0 y) = F y) :
    ∫ y in s, F y = 2 * ∫ y in s ∩ {y | 0 < y j}, F y := by
  set P := s ∩ {y : R3 | 0 < y j}
  set N := s ∩ {y : R3 | y j < 0}
  have hmP : MeasurableSet P := hs.inter (measurableSet_lt measurable_const
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.measurable))
  have hmN : MeasurableSet N := hs.inter (measurableSet_lt
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.measurable) measurable_const)
  have hae : s =ᵐ[volume] P ∪ N := by
    refine ae_eq_set.mpr ⟨measure_mono_null ?_ (volume_coord_plane j 0), ?_⟩
    · rintro y ⟨hy, hn⟩
      simp only [P, N, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, not_or, not_and] at hn
      exact le_antisymm (not_lt.mp (hn.1 hy)) (not_lt.mp (hn.2 hy))
    · rw [Set.sdiff_eq_empty.mpr (Set.union_subset Set.inter_subset_left Set.inter_subset_left)]
      exact measure_empty
  have hdisj : Disjoint P N := Set.disjoint_left.mpr fun y hP hN =>
    lt_asymm (show 0 < y j from hP.2) (show y j < 0 from hN.2)
  have hNimg : N = reflNeg j 0 '' P := by
    ext y
    constructor
    · rintro ⟨hy, hyn⟩
      refine ⟨reflNeg j 0 y, ⟨(hsym y).mpr hy, ?_⟩, reflNeg_involutive j 0 y⟩
      simp only [Set.mem_ofPred_eq, reflNeg_apply_self]; linarith [show y j < 0 from hyn]
    · rintro ⟨z, ⟨hz, hzp⟩, rfl⟩
      refine ⟨(hsym z).mpr hz, ?_⟩
      simp only [Set.mem_ofPred_eq, reflNeg_apply_self]; linarith [show 0 < z j from hzp]
  rw [setIntegral_congr_set hae, setIntegral_union hdisj hmN (hF.mono_set Set.inter_subset_left)
    (hF.mono_set Set.inter_subset_left), hNimg, setIntegral_image_reflNeg j hmP]
  simp only [hFsym]
  ring


/-! ### Reference cube, its quadrant and the chart image -/

lemma inner_b3 (k : Fin 3) (x : R3) : ⟪b3 k, x⟫ = x k := by
  simp [b3, EuclideanSpace.inner_single_left]

lemma mem_boxSetND_b3 (L' : ℝ) (y : R3) :
    y ∈ boxSetND b3 L' ↔ ∀ k, -L' / 2 < y k ∧ y k ≤ L' / 2 := by
  simp only [boxSetND, Set.mem_ofPred_eq, inner_b3, Set.mem_Ioc]

lemma measurable_coord (k : Fin 3) : Measurable fun y : R3 => y k :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).continuous.measurable

lemma continuous_coord (k : Fin 3) : Continuous fun y : R3 => y k :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).continuous

/-- Open reference cube `(-L, L)³`. -/
def openRefCube (L : ℝ) : Set R3 := {y | ∀ k, -L < y k ∧ y k < L}

/-- Quadrant `(-L, L] × (0, L]²` of the reference cube: the chart preimage of `Q_L`. -/
def dblQuad (L : ℝ) : Set R3 :=
  {y | (-L < y 0 ∧ y 0 ≤ L) ∧ (0 < y 1 ∧ y 1 ≤ L) ∧ (0 < y 2 ∧ y 2 ≤ L)}

lemma measurableSet_openRefCube (L : ℝ) : MeasurableSet (openRefCube L) := by
  have h : openRefCube L = ⋂ k : Fin 3, ({y : R3 | -L < y k} ∩ {y | y k < L}) := by
    ext y; simp [openRefCube]
  rw [h]
  exact MeasurableSet.iInter fun k => (measurableSet_lt measurable_const (measurable_coord k)).inter
    (measurableSet_lt (measurable_coord k) measurable_const)

lemma measurableSet_dblQuad (L : ℝ) : MeasurableSet (dblQuad L) := by
  have hlt : ∀ (k : Fin 3) (a : ℝ), MeasurableSet {y : R3 | a < y k} := fun k a =>
    measurableSet_lt measurable_const (measurable_coord k)
  have hle : ∀ (k : Fin 3) (a : ℝ), MeasurableSet {y : R3 | y k ≤ a} := fun k a =>
    measurableSet_le (measurable_coord k) measurable_const
  have h : dblQuad L = ({y : R3 | -L < y 0} ∩ {y | y 0 ≤ L}) ∩
      (({y : R3 | 0 < y 1} ∩ {y | y 1 ≤ L}) ∩ ({y : R3 | 0 < y 2} ∩ {y | y 2 ≤ L})) := by
    ext y; simp [dblQuad]
  rw [h]
  exact ((hlt 0 _).inter (hle 0 _)).inter (((hlt 1 _).inter (hle 1 _)).inter
    ((hlt 2 _).inter (hle 2 _)))

lemma refCube_ae_eq_open (L : ℝ) : boxSetND b3 (2 * L) =ᵐ[volume] openRefCube L := by
  refine ae_eq_of_sdiff_gridPlanes (L := L) ?_ ?_
  · rintro y ⟨hy, hn⟩
    rw [mem_boxSetND_b3] at hy
    simp only [openRefCube, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hn
    obtain ⟨k, hk⟩ := hn
    refine ⟨k, Or.inl ?_⟩
    have := hy k
    rcases hk with h | h
    · exfalso; linarith [this.1]
    · linarith [this.2]
  · rintro y ⟨hy, hn⟩
    simp only [mem_boxSetND_b3, not_forall, not_and_or, not_lt, not_le] at hn
    obtain ⟨k, hk⟩ := hn
    have := hy k
    rcases hk with h | h
    · exact ⟨k, Or.inr (Or.inl (by linarith [this.1]))⟩
    · exfalso; linarith [this.2]

lemma openQuad_ae_eq_dblQuad (L : ℝ) :
    openRefCube L ∩ {y : R3 | 0 < y 1} ∩ {y | 0 < y 2} =ᵐ[volume] dblQuad L := by
  refine ae_eq_of_sdiff_gridPlanes (L := L) ?_ ?_
  · rintro y ⟨⟨⟨hy, h1⟩, h2⟩, hn⟩
    have h0 := hy 0; have h1' := hy 1; have h2' := hy 2
    exfalso; apply hn
    exact ⟨⟨h0.1, h0.2.le⟩, ⟨h1, h1'.2.le⟩, ⟨h2, h2'.2.le⟩⟩
  · rintro y ⟨⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, hn⟩
    by_contra hg
    simp only [gridPlanes, Set.mem_ofPred_eq, not_exists, not_or] at hg
    apply hn
    refine ⟨⟨fun k => ?_, h1a⟩, h2a⟩
    fin_cases k
    · exact ⟨h0a, lt_of_le_of_ne h0b (hg 0).1⟩
    · exact ⟨show -L < y 1 by linarith, lt_of_le_of_ne h1b (hg 1).1⟩
    · exact ⟨show -L < y 2 by linarith, lt_of_le_of_ne h2b (hg 2).1⟩

lemma dblT_image_dblQuad (L : ℝ) : dblT L '' dblQuad L = boxSetND b3 L := by
  ext x
  rw [mem_boxSetND_b3]
  constructor
  · rintro ⟨y, ⟨⟨h0a, h0b⟩, ⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩, rfl⟩ k
    fin_cases k <;> simp <;> constructor <;> linarith
  · intro hx
    refine ⟨dblTinv L x, ?_, dblT_dblTinv L x⟩
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    simp only [dblQuad, Set.mem_ofPred_eq, dblTinv_0, dblTinv_1, dblTinv_2]
    refine ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩,
      ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- **Energy transport through the chart:** the reference-quadrant energy of `u ∘ T` with the
transported conductivity equals the `Q_L` energy of `u` with `γ`. -/
theorem setIntegral_dblQuad_comp_dblT {L : ℝ} {γ u : R3 → ℝ} (hu : Differentiable ℝ u) :
    ∫ y in dblQuad L, wDens (dblRho L γ) 2 (1 / 2) (1 / 2) (u ∘ dblT L) y =
      ∫ x in boxSetND b3 L, wDens γ 1 1 1 u x := by
  have hT : dblT L = fun y => diagCLM (1 / 2) 1 1 y + mk3 0 (-L / 2) (-L / 2) :=
    funext (dblT_eq_diag L)
  have himg := setIntegral_image_diag (a := 1 / 2) (b := 1) (c := 1) (by norm_num)
    (mk3 0 (-L / 2) (-L / 2)) (measurableSet_dblQuad L) (wDens (wedgeReflect L γ) 1 1 1 u)
  rw [← hT, dblT_image_dblQuad] at himg
  simp only [wDens_dbl_comp_dblT hu]
  rw [integral_const_mul]
  simp only [← dblT_eq_diag] at himg
  rw [show ∫ y in dblQuad L, wDens (wedgeReflect L γ) 1 1 1 u (dblT L y) =
      2 * ∫ x in boxSetND b3 L, wDens (wedgeReflect L γ) 1 1 1 u x by
    rw [himg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 * 1 * 1)]; ring]
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
  rw [mem_boxSetND_b3] at hx
  unfold wDens
  rw [wedgeReflect_of_mem (hx 1).1.le (hx 2).1.le]

/-- Closed coordinate cube `[-r, r]³`. -/
def cbox (r : ℝ) : Set R3 := {y | ∀ k, -r ≤ y k ∧ y k ≤ r}

lemma isCompact_cbox (r : ℝ) : IsCompact (cbox r) := by
  have h : cbox r = WithLp.toLp 2 '' (Set.univ.pi fun _ : Fin 3 => Set.Icc (-r) r) := by
    ext y
    constructor
    · intro hy; exact ⟨WithLp.ofLp y, fun k _ => hy k, rfl⟩
    · rintro ⟨c, hc, rfl⟩ k; exact hc k (Set.mem_univ k)
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (PiLp.continuous_toLp 2 _)

lemma integrableOn_of_continuous_sub_cbox {F : R3 → ℝ} (hF : Continuous F) {s : Set R3} {r : ℝ}
    (hs : s ⊆ cbox r) : IntegrableOn F s :=
  (hF.continuousOn.integrableOn_compact (isCompact_cbox r)).mono_set hs

lemma boxSetND_two_sub_cbox (L : ℝ) : boxSetND b3 (2 * L) ⊆ cbox L := fun y hy k => by
  rw [mem_boxSetND_b3] at hy
  have := hy k; constructor <;> linarith [this.1, this.2]


/-! ### Reference-cube energy: continuity, reflection invariance, symmetrization, splitting -/

lemma continuous_wedgeFold (L : ℝ) : Continuous (wedgeFold L) := by
  unfold wedgeFold
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  by_cases hk : k = 0
  · simp only [hk, ite_true]; exact continuous_coord 0
  · simp only [hk, ite_false, negFold_eq_abs]
    exact (((continuous_coord k).add continuous_const).abs).sub continuous_const

lemma continuous_wedgeReflect {L : ℝ} {γ : R3 → ℝ} (hγ : Continuous γ) :
    Continuous (wedgeReflect L γ) := by
  rw [show wedgeReflect L γ = γ ∘ wedgeFold L from funext (wedgeReflect_eq_fold L γ)]
  exact hγ.comp (continuous_wedgeFold L)

lemma continuous_dblRho {L : ℝ} {γ : R3 → ℝ} (hγ : Continuous γ) : Continuous (dblRho L γ) :=
  (continuous_wedgeReflect hγ).comp (contDiff_dblT L (n := 0)).continuous

lemma continuous_wDens {ρ w : R3 → ℝ} (hρ : Continuous ρ) (hw : ContDiff ℝ 1 w) (a₀ a₁ a₂ : ℝ) :
    Continuous (wDens ρ a₀ a₁ a₂ w) := by
  unfold wDens
  have g := continuous_gradVec_coord_h1 hw
  exact hρ.mul (((continuous_const.mul ((g 0).pow 2)).add (continuous_const.mul ((g 1).pow 2))).add
    (continuous_const.mul ((g 2).pow 2)))

lemma wDens_nonneg {ρ w : R3 → ℝ} (hρ : ∀ y, 0 ≤ ρ y) {a₀ a₁ a₂ : ℝ} (h₀ : 0 ≤ a₀) (h₁ : 0 ≤ a₁)
    (h₂ : 0 ≤ a₂) (y : R3) : 0 ≤ wDens ρ a₀ a₁ a₂ w y := by
  unfold wDens
  exact mul_nonneg (hρ y) (add_nonneg (add_nonneg (mul_nonneg h₀ (sq_nonneg _))
    (mul_nonneg h₁ (sq_nonneg _))) (mul_nonneg h₂ (sq_nonneg _)))

lemma gradVec_neg' (w : R3 → ℝ) (y : R3) : gradVec (fun z => -w z) y = -gradVec w y := by
  funext i; unfold gradVec; change fderiv ℝ (-w) y _ = _; rw [fderiv_neg]; rfl

lemma wDens_neg (ρ w : R3 → ℝ) (a₀ a₁ a₂ : ℝ) (y : R3) :
    wDens ρ a₀ a₁ a₂ (fun z => -w z) y = wDens ρ a₀ a₁ a₂ w y := by
  unfold wDens; rw [gradVec_neg']; simp

/-- Energy on the reference cube `(-L, L]³` of the transported conductivity. -/
def refE (L : ℝ) (γ w : R3 → ℝ) : ℝ :=
  ∫ y in boxSetND b3 (2 * L), wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w y

/-- Isotropic energy on `Q_L`. -/
def qE (L : ℝ) (γ u : R3 → ℝ) : ℝ := ∫ x in boxSetND b3 L, wDens γ 1 1 1 u x

lemma anisoWeakBilin_dblMat (L : ℝ) (γ w : R3 → ℝ) :
    anisoWeakBilin (2 * L) (dblMat L γ) w w = refE L γ w := by
  unfold anisoWeakBilin anisoWeakEnergy refE
  simp only [dot_dblMat]

lemma anisoWeakBilin_isoMat3 (L : ℝ) (γ u : R3 → ℝ) :
    anisoWeakBilin L (isoMat3 γ) u u = qE L γ u := by
  unfold anisoWeakBilin anisoWeakEnergy qE
  simp only [dot_isoMat3]

lemma openRefCube_reflNeg_iff (j : Fin 3) (L : ℝ) (y : R3) :
    reflNeg j 0 y ∈ openRefCube L ↔ y ∈ openRefCube L := by
  simp only [openRefCube, Set.mem_ofPred_eq]
  refine forall_congr' fun k => ?_
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self]; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  · rw [reflNeg_apply_ne hk]

lemma reflNeg_image_openRefCube (j : Fin 3) (L : ℝ) :
    reflNeg j 0 '' openRefCube L = openRefCube L := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩; exact (openRefCube_reflNeg_iff j L z).mpr hz
  · intro hy
    exact ⟨reflNeg j 0 y, (openRefCube_reflNeg_iff j L y).mpr hy, reflNeg_involutive j 0 y⟩

/-- **Reflection invariance of the reference-cube energy** (`j = 1, 2`). -/
lemma refE_comp_reflNeg {L : ℝ} {γ w : R3 → ℝ} {j : Fin 3} (hj : j ≠ 0)
    (hw : Differentiable ℝ w) : refE L γ (w ∘ reflNeg j 0) = refE L γ w := by
  unfold refE
  rw [setIntegral_congr_set (refCube_ae_eq_open L), setIntegral_congr_set (refCube_ae_eq_open L)]
  simp only [wDens_dbl_comp_reflNeg hj hw]
  rw [← setIntegral_image_reflNeg j (measurableSet_openRefCube L), reflNeg_image_openRefCube]

lemma integrableOn_refCube {L : ℝ} {γ w : R3 → ℝ} (hγ : Continuous γ) (hw : ContDiff ℝ 1 w)
    {s : Set R3} (hs : s ⊆ cbox L) : IntegrableOn (wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w) s :=
  integrableOn_of_continuous_sub_cbox (continuous_wDens (continuous_dblRho hγ) hw _ _ _) hs

lemma gradVec_half_sub {u v : R3 → ℝ} (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (y : R3) : gradVec (fun z => 1 / 2 * (u z - v z)) y =
      fun i => 1 / 2 * (gradVec u y i - gradVec v y i) := by
  funext i
  unfold gradVec
  change fderiv ℝ (fun z => 1 / 2 * (u - v) z) y _ = _
  rw [(((hu y).hasFDerivAt.sub (hv y).hasFDerivAt).const_mul (1 / 2 : ℝ)).fderiv]
  simp

/-- **Symmetrization does not increase the energy** (`j = 1, 2`, `γ ≥ 0`). -/
lemma refE_half_sub_le {L : ℝ} {γ w : R3 → ℝ} {j : Fin 3} (hj : j ≠ 0) (hγ : Continuous γ)
    (hγ0 : ∀ x, 0 ≤ γ x) (hw : ContDiff ℝ 1 w) :
    refE L γ (fun y => 1 / 2 * (w y - w (reflNeg j 0 y))) ≤ refE L γ w := by
  have hd : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hwS : ContDiff ℝ 1 (w ∘ reflNeg j 0) := hw.comp (contDiff_reflNeg j 0)
  have hdS : Differentiable ℝ (w ∘ reflNeg j 0) := hwS.differentiable one_ne_zero
  have hsub := boxSetND_two_sub_cbox L
  have hpt : ∀ y,
      wDens (dblRho L γ) 2 (1 / 2) (1 / 2) (fun y => 1 / 2 * (w y - w (reflNeg j 0 y))) y ≤
        (wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w y +
        wDens (dblRho L γ) 2 (1 / 2) (1 / 2) (w ∘ reflNeg j 0) y) / 2 := fun y => by
    have hg := gradVec_half_sub hd hdS y
    simp only [Function.comp_apply] at hg
    unfold wDens
    rw [hg]
    have hρ : 0 ≤ dblRho L γ y := by rw [dblRho, wedgeReflect_eq_fold]; exact hγ0 _
    set a := gradVec w y; set b := gradVec (w ∘ reflNeg j 0) y
    have key : (2 * (1 / 2 * (a 0 - b 0)) ^ 2 + 1 / 2 * (1 / 2 * (a 1 - b 1)) ^ 2 +
        1 / 2 * (1 / 2 * (a 2 - b 2)) ^ 2) ≤
        ((2 * a 0 ^ 2 + 1 / 2 * a 1 ^ 2 + 1 / 2 * a 2 ^ 2) +
          (2 * b 0 ^ 2 + 1 / 2 * b 1 ^ 2 + 1 / 2 * b 2 ^ 2)) / 2 := by
      nlinarith [sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1), sq_nonneg (a 2 + b 2)]
    nlinarith [mul_le_mul_of_nonneg_left key hρ]
  have hsym : ContDiff ℝ 1 (fun y => 1 / 2 * (w y - w (reflNeg j 0 y))) :=
    contDiff_const.mul (hw.sub hwS)
  unfold refE
  calc ∫ y in boxSetND b3 (2 * L), wDens (dblRho L γ) 2 (1 / 2) (1 / 2)
          (fun y => 1 / 2 * (w y - w (reflNeg j 0 y))) y
      ≤ ∫ y in boxSetND b3 (2 * L), (wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w y +
          wDens (dblRho L γ) 2 (1 / 2) (1 / 2) (w ∘ reflNeg j 0) y) / 2 :=
        setIntegral_mono (integrableOn_refCube hγ hsym hsub)
          (((integrableOn_refCube hγ hw hsub).add (integrableOn_refCube hγ hwS hsub)).div_const 2)
          hpt
    _ = (refE L γ w + refE L γ (w ∘ reflNeg j 0)) / 2 := by
        rw [integral_div, integral_add (integrableOn_refCube hγ hw hsub)
          (integrableOn_refCube hγ hwS hsub)]; rfl
    _ = refE L γ w := by rw [refE_comp_reflNeg hj hd]; ring

/-- **Doubly-odd splitting:** for `w` odd in `y 1` and `y 2`, the reference-cube energy is four
times the quadrant energy. -/
lemma refE_eq_four_mul_quad {L : ℝ} {γ w : R3 → ℝ} (hγ : Continuous γ) (hw : ContDiff ℝ 1 w)
    (hodd₁ : ∀ y, w (reflNeg 1 0 y) = -w y) (hodd₂ : ∀ y, w (reflNeg 2 0 y) = -w y) :
    refE L γ w = 4 * ∫ y in dblQuad L, wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w y := by
  have hd : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hinv : ∀ {j : Fin 3}, j ≠ 0 → (∀ y, w (reflNeg j 0 y) = -w y) → ∀ y,
      wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w (reflNeg j 0 y) =
        wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w y := fun {j} hj hodd y => by
    rw [← wDens_dbl_comp_reflNeg hj hd]
    have : w ∘ reflNeg j 0 = fun z => -w z := funext fun z => hodd z
    rw [this, wDens_neg]
  have hO1 : MeasurableSet (openRefCube L ∩ {y : R3 | 0 < y 1}) :=
    (measurableSet_openRefCube L).inter (measurableSet_lt measurable_const (measurable_coord 1))
  have hsubO : openRefCube L ⊆ cbox L := fun y hy k => ⟨(hy k).1.le, (hy k).2.le⟩
  unfold refE
  rw [setIntegral_congr_set (refCube_ae_eq_open L),
    setIntegral_eq_two_mul_pos (j := 1) (measurableSet_openRefCube L) (openRefCube_reflNeg_iff 1 L)
      (integrableOn_refCube hγ hw hsubO) (hinv (by decide) hodd₁),
    setIntegral_eq_two_mul_pos (j := 2) hO1 (fun y => (openRefCube_reflNeg_iff 2 L y).and
        (by change 0 < reflNeg 2 0 y 1 ↔ 0 < y 1; rw [reflNeg_apply_ne (by decide)]))
      (integrableOn_refCube hγ hw (Set.inter_subset_left.trans hsubO)) (hinv (by decide) hodd₂),
    setIntegral_congr_set (openQuad_ae_eq_dblQuad L)]
  ring


/-! ### The transported conductivity is continuous and uniformly elliptic -/

lemma dblMat_apply (L : ℝ) (γ : R3 → ℝ) (y : R3) (i j : Fin 3) :
    dblMat L γ y i j = if i = j then dblRho L γ y * ![2, 1 / 2, 1 / 2] i else 0 := by
  by_cases hij : i = j
  · subst hij; simp [dblMat, dblRho]
  · simp [dblMat, hij]

lemma continuous_dblMat {L : ℝ} {γ : R3 → ℝ} (hγ : Continuous γ) (i j : Fin 3) :
    Continuous (fun y => dblMat L γ y i j) := by
  simp only [dblMat_apply]
  by_cases hij : i = j
  · simp only [hij, ite_true]; exact (continuous_dblRho hγ).mul continuous_const
  · simp only [hij, ite_false]; exact continuous_const

lemma dot_dblMat_vec (L : ℝ) (γ : R3 → ℝ) (y : R3) (v : Fin 3 → ℝ) :
    dotProduct v ((dblMat L γ y).mulVec v) =
      dblRho L γ y * (2 * v 0 ^ 2 + 1 / 2 * v 1 ^ 2 + 1 / 2 * v 2 ^ 2) := by
  simp only [dblMat, dblRho, dotProduct, Matrix.smul_mulVec, Matrix.mulVec_diagonal,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]
  simp
  ring

lemma isAnisoElliptic_dblMat {L c_min C_max : ℝ} {γ : R3 → ℝ} (hc : 0 < c_min)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) :
    IsAnisoElliptic (c_min / 2) (2 * C_max) (dblMat L γ) := fun y => by
  refine ⟨Matrix.IsSymm.ext fun i j => ?_, fun v => ?_⟩
  · simp only [dblMat_apply]; by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij]
  · rw [dot_dblMat_vec, Fin.sum_univ_three]
    have hρ := wedgeReflect_bounds hbnd (L := L) (dblT L y)
    change c_min ≤ dblRho L γ y ∧ dblRho L γ y ≤ C_max at hρ
    have h0 := sq_nonneg (v 0); have h1 := sq_nonneg (v 1); have h2 := sq_nonneg (v 2)
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr hρ.1) h0,
      mul_nonneg (sub_nonneg.mpr hρ.1) h1, mul_nonneg (sub_nonneg.mpr hρ.1) h2,
      mul_nonneg (sub_nonneg.mpr hρ.2) h0, mul_nonneg (sub_nonneg.mpr hρ.2) h1,
      mul_nonneg (sub_nonneg.mpr hρ.2) h2]

/-! ### Boundary vanishing on closed faces -/

lemma boxPoint_apply_succAbove' (j : Fin 3) (t : ℝ) (z : Fin 2 → ℝ) (i : Fin 2) :
    boxPoint b3 j t z (j.succAbove i) = z i := by
  rw [← inner_b3, boxPoint_inner_succAbove]

lemma boxPoint_removeNth (j : Fin 3) (y : R3) :
    boxPoint b3 j (y j) (fun i => y (j.succAbove i)) = y := by
  ext i
  refine Fin.succAboveCases j ?_ ?_ i
  · rw [boxPoint_apply_self]
  · intro i'; rw [boxPoint_apply_succAbove']

/-- A continuous function vanishing on the (half-open) faces of `∂Q_{L'}` vanishes on every point
of the closed cube with a coordinate `= ± L'/2`. -/
lemma eq_zero_of_vanishesBoxBdryR {L' : ℝ} (hL' : 0 < L') {f : R3 → ℝ} (hf : Continuous f)
    (hb : VanishesBoxBdryR L' f) {y : R3} (hy : y ∈ cbox (L' / 2))
    (hk : ∃ k, y k = L' / 2 ∨ y k = -L' / 2) : f y = 0 := by
  obtain ⟨k, hyk⟩ := hk
  set z : Fin 2 → ℝ := fun i => y (k.succAbove i)
  have hZ : IsClosed {z : Fin 2 → ℝ | f (boxPoint b3 k (y k) z) = 0} :=
    isClosed_eq (hf.comp (continuous_boxPoint b3 k (y k))) continuous_const
  have hsub : boxCube 2 L' ⊆ {z : Fin 2 → ℝ | f (boxPoint b3 k (y k) z) = 0} := fun z hz => by
    rcases hyk with h | h
    · rw [Set.mem_ofPred_eq, h]; exact (hb k z hz).1
    · rw [Set.mem_ofPred_eq, h]; exact (hb k z hz).2
  have hcl : closure (boxCube 2 L') = Set.univ.pi fun _ : Fin 2 => Set.Icc (-L' / 2) (L' / 2) := by
    unfold boxCube
    rw [closure_pi_set]
    congr 1; funext _
    exact closure_Ioc (by linarith)
  have hz : z ∈ closure (boxCube 2 L') := by
    rw [hcl]; intro i _
    have := hy (k.succAbove i); exact ⟨by linarith [this.1], this.2⟩
  have := closure_minimal hsub hZ hz
  rwa [Set.mem_ofPred_eq, boxPoint_removeNth] at this

/-- Conversely, vanishing on the closed faces gives `VanishesBoxBdryR`. -/
lemma vanishesBoxBdryR_of_closed {L' : ℝ} (hL' : 0 ≤ L') {f : R3 → ℝ}
    (h : ∀ y ∈ cbox (L' / 2), (∃ k, y k = L' / 2 ∨ y k = -L' / 2) → f y = 0) :
    VanishesBoxBdryR L' f := by
  intro j z hz
  have hmem : ∀ t : ℝ, -L' / 2 ≤ t → t ≤ L' / 2 → boxPoint b3 j t z ∈ cbox (L' / 2) :=
    fun t ht1 ht2 i => by
      refine Fin.succAboveCases j ?_ ?_ i
      · rw [boxPoint_apply_self]; exact ⟨by linarith, ht2⟩
      · intro i'
        rw [boxPoint_apply_succAbove']
        have := hz i' (Set.mem_univ _); exact ⟨by linarith [this.1], this.2⟩
  refine ⟨h _ (hmem _ (by linarith) le_rfl) ⟨j, Or.inl (boxPoint_apply_self j _ z)⟩,
    h _ (hmem _ le_rfl (by linarith)) ⟨j, Or.inr ?_⟩⟩
  rw [boxPoint_apply_self, neg_div]


/-! ### Lower bound: the doubled-box form dominates four times the `Q_L` form -/

/-- Any `C²` competitor bounds the weak DtN quadratic form from above. -/
lemma weakAnisoDtNQuad_le_energy {L c_min C_max : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) {g e : R3 → ℝ} (hg : ContDiff ℝ 2 g)
    (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) :
    weakAnisoDtNPairing hL hc hA hE (embH1 L hL g (hg.of_le (by norm_num)))
      (embH1 L hL g (hg.of_le (by norm_num))) ≤ anisoWeakBilin L A (g + e) (g + e) := by
  rw [weakAnisoDtNQuad_eq_sInf_smooth hL hc hA hE hg]
  refine csInf_le ⟨0, ?_⟩ ⟨e, he, hb, rfl⟩
  rintro _ ⟨e', -, -, rfl⟩
  unfold anisoWeakBilin anisoWeakEnergy
  refine setIntegral_nonneg (measurableSet_boxSetND b3 L) fun x _ => ?_
  have := ((hE x).2 (gradVec (g + e') x)).1
  exact le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun i _ => sq_nonneg _)) this

lemma reflNeg_mem_cbox {j : Fin 3} {r : ℝ} {y : R3} (hy : y ∈ cbox r) :
    reflNeg j 0 y ∈ cbox r := fun k => by
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self]; have := hy k; constructor <;> linarith [this.1, this.2]
  · rw [reflNeg_apply_ne hk]; exact hy k

lemma abs_reflNeg_apply (j k : Fin 3) (y : R3) : |reflNeg j 0 y k| = |y k| := by
  by_cases hk : k = j
  · subst hk; rw [reflNeg_apply_self, neg_zero, zero_sub, abs_neg]
  · rw [reflNeg_apply_ne hk]

lemma eq_zero_of_abs_eq {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : Continuous e)
    (hb : VanishesBoxBdryR (2 * L) e) {y : R3} (hy : y ∈ cbox L) (hk : ∃ k, |y k| = L) :
    e y = 0 := by
  have h2 : 2 * L / 2 = L := by ring
  refine eq_zero_of_vanishesBoxBdryR (by positivity) he hb (by rwa [h2]) ?_
  obtain ⟨k, hk⟩ := hk
  refine ⟨k, ?_⟩
  rw [h2]
  rcases (abs_eq hL.le).mp hk with h | h
  · exact Or.inl h
  · right; rw [h]; ring

/-- **Lower bound (symmetrization):** for `g` odd under both wedge reflections, the doubled-box
weak `H¹` DtN quadratic form is at least four times the `Q_L` one. -/
theorem four_mul_isoDtNQuad_le_dblDtNQuad {L c_min C_max : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {γ g : R3 → ℝ} (hγ : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hg : ContDiff ℝ 2 g) (hodd₁ : ∀ x, g (reflNeg 1 L x) = -g x)
    (hodd₂ : ∀ x, g (reflNeg 2 L x) = -g x) :
    4 * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) ≤
      weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc)
        (continuous_dblMat (L := L) hγ) (isAnisoElliptic_dblMat hc hbnd)
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num))) := by
  have hG : ContDiff ℝ 2 (g ∘ dblT L) := hg.comp (contDiff_dblT L)
  have hγ0 : ∀ x, 0 ≤ γ x := fun x => hc.le.trans (hbnd x).1
  have hGodd : ∀ {j : Fin 3}, j ≠ 0 → (∀ x, g (reflNeg j L x) = -g x) →
      ∀ y, (g ∘ dblT L) (reflNeg j 0 y) = -(g ∘ dblT L) y := fun hj hodd y => by
    simp only [Function.comp_apply, dblT_reflNeg hj, hodd]
  rw [weakAnisoDtNQuad_eq_sInf_smooth (by positivity) (half_pos hc) (continuous_dblMat hγ)
    (isAnisoElliptic_dblMat hc hbnd) hG]
  refine le_csInf ⟨_, 0, contDiff_const, fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩ ?_
  rintro _ ⟨e, he, hb, rfl⟩
  rw [anisoWeakBilin_dblMat]
  set w : R3 → ℝ := g ∘ dblT L + e with hw_def
  set w1 : R3 → ℝ := fun y => 1 / 2 * (w y - w (reflNeg 1 0 y)) with hw1_def
  set w2 : R3 → ℝ := fun y => 1 / 2 * (w1 y - w1 (reflNeg 2 0 y)) with hw2_def
  have hw : ContDiff ℝ 2 w := hG.add he
  have hw1 : ContDiff ℝ 2 w1 := contDiff_const.mul (hw.sub (hw.comp (contDiff_reflNeg 1 0)))
  have hw2 : ContDiff ℝ 2 w2 := contDiff_const.mul (hw1.sub (hw1.comp (contDiff_reflNeg 2 0)))
  have h12 : refE L γ w2 ≤ refE L γ w :=
    (refE_half_sub_le (by decide) hγ hγ0 (hw1.of_le (by norm_num))).trans
      (refE_half_sub_le (by decide) hγ hγ0 (hw.of_le (by norm_num)))
  have hodd1 : ∀ y, w2 (reflNeg 1 0 y) = -w2 y := fun y => by
    have c : reflNeg 2 0 (reflNeg 1 0 y) = reflNeg 1 0 (reflNeg 2 0 y) := reflNeg_comm 2 1 0 y
    simp only [w2, w1, c, reflNeg_involutive]; ring
  have hodd2 : ∀ y, w2 (reflNeg 2 0 y) = -w2 y := fun y => by
    simp only [w2, reflNeg_involutive]; ring
  have hsplit := refE_eq_four_mul_quad (L := L) hγ (hw2.of_le (by norm_num)) hodd1 hodd2
  set u : R3 → ℝ := w2 ∘ dblTinv L with hu_def
  have hu : ContDiff ℝ 2 u := hw2.comp (contDiff_dblTinv L)
  have hw2u : w2 = u ∘ dblT L := funext fun y => by simp only [u, Function.comp_apply,
    dblTinv_dblT]
  have hquad : ∫ y in dblQuad L, wDens (dblRho L γ) 2 (1 / 2) (1 / 2) w2 y = qE L γ u := by
    rw [hw2u]; exact setIntegral_dblQuad_comp_dblT (hu.differentiable (by norm_num))
  have hexp : ∀ y, w2 y = 1 / 4 * (w y - w (reflNeg 1 0 y) - w (reflNeg 2 0 y) +
      w (reflNeg 1 0 (reflNeg 2 0 y))) := fun y => by simp only [w2, w1]; ring
  have hbe2 : VanishesBoxBdryR L (fun x => u x - g x) := vanishesBoxBdryR_of_closed hL.le
    fun p hp hk => by
      set y := dblTinv L p
      have hy : y ∈ cbox L := by
        have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
        intro k
        fin_cases k <;> simp [y] <;> constructor <;>
          linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
      have hGy : (g ∘ dblT L) y = g p := by simp [y, dblT_dblTinv]
      have h1 := hGodd (by decide : (1 : Fin 3) ≠ 0) hodd₁
      have h2 := hGodd (by decide : (2 : Fin 3) ≠ 0) hodd₂
      have hval : u p - g p = 1 / 4 * (e y - e (reflNeg 1 0 y) - e (reflNeg 2 0 y) +
          e (reflNeg 1 0 (reflNeg 2 0 y))) := by
        change w2 y - g p = _
        rw [hexp]
        simp only [w, Pi.add_apply, h1, h2, ← hGy]
        ring
      rw [hval]
      have hcase : y 1 = 0 ∨ y 2 = 0 ∨ ∃ k, |y k| = L := by
        obtain ⟨k, hk⟩ := hk
        fin_cases k
        · right; right; refine ⟨0, ?_⟩
          simp only [y, dblTinv_0]
          rcases hk with h | h
          · rw [show p 0 = L / 2 from h]; ring_nf; exact abs_of_pos hL
          · rw [show p 0 = -L / 2 from h]; ring_nf; rw [abs_neg]; exact abs_of_pos hL
        · rcases hk with h | h
          · right; right; refine ⟨1, ?_⟩
            simp only [y, dblTinv_1]; rw [show p 1 = L / 2 from h]; ring_nf; exact abs_of_pos hL
          · left; simp only [y, dblTinv_1]; rw [show p 1 = -L / 2 from h]; ring
        · rcases hk with h | h
          · right; right; refine ⟨2, ?_⟩
            simp only [y, dblTinv_2]; rw [show p 2 = L / 2 from h]; ring_nf; exact abs_of_pos hL
          · right; left; simp only [y, dblTinv_2]; rw [show p 2 = -L / 2 from h]; ring
      rcases hcase with h | h | hk
      · have e1 : reflNeg 1 0 y = y := reflNeg_eq_self (by rw [h]; norm_num)
        have e12 : reflNeg 1 0 (reflNeg 2 0 y) = reflNeg 2 0 y :=
          reflNeg_eq_self (by rw [reflNeg_apply_ne (by decide), h]; norm_num)
        rw [e1, e12]; ring
      · have e2 : reflNeg 2 0 y = y := reflNeg_eq_self (by rw [h]; norm_num)
        rw [e2]; ring
      · have hz : ∀ z, z ∈ cbox L → (∃ k, |z k| = L) → e z = 0 :=
          fun z hz hzk => eq_zero_of_abs_eq hL he.continuous hb hz hzk
        obtain ⟨k, hk⟩ := hk
        rw [hz y hy ⟨k, hk⟩, hz _ (reflNeg_mem_cbox hy) ⟨k, by rw [abs_reflNeg_apply, hk]⟩,
          hz _ (reflNeg_mem_cbox hy) ⟨k, by rw [abs_reflNeg_apply, hk]⟩,
          hz _ (reflNeg_mem_cbox (reflNeg_mem_cbox hy))
            ⟨k, by rw [abs_reflNeg_apply, abs_reflNeg_apply, hk]⟩]
        ring
  have hle := weakAnisoDtNQuad_le_energy hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hbnd) hg (hu.sub hg) hbe2
  have hgu : g + (fun x => u x - g x) = u := funext fun x => by simp
  rw [hgu, anisoWeakBilin_isoMat3] at hle
  calc 4 * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num)))
      ≤ 4 * qE L γ u := by linarith
    _ = refE L γ w2 := by rw [hsplit, hquad]
    _ ≤ refE L γ w := h12


/-! ### Flattening near the reflection planes -/

/-- `ψ(s) = smoothTransition (2 s - 1)`: `0` for `s ≤ 1/2`, `1` for `s ≥ 1`. -/
def flatPsi (s : ℝ) : ℝ := Real.smoothTransition (2 * s - 1)

lemma flatPsi_of_le {s : ℝ} (h : s ≤ 1 / 2) : flatPsi s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma flatPsi_of_ge {s : ℝ} (h : 1 ≤ s) : flatPsi s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma flatPsi_nonneg (s : ℝ) : 0 ≤ flatPsi s := Real.smoothTransition.nonneg _

lemma flatPsi_le_one (s : ℝ) : flatPsi s ≤ 1 := Real.smoothTransition.le_one _

lemma contDiff_flatPsi {n : ℕ∞} : ContDiff ℝ n flatPsi :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

lemma deriv_flatPsi_eq_zero {s : ℝ} (h : s < 1 / 2 ∨ 1 < s) : deriv flatPsi s = 0 := by
  rcases h with h | h
  · have hev : flatPsi =ᶠ[𝓝 s] fun _ => 0 :=
      Filter.eventually_of_mem (Iio_mem_nhds h) fun t ht => flatPsi_of_le (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]
  · have hev : flatPsi =ᶠ[𝓝 s] fun _ => 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds h) fun t ht => flatPsi_of_ge (le_of_lt ht)
    rw [hev.deriv_eq, deriv_const]

/-- `h(s) = s ψ(s)`. -/
def flatH (s : ℝ) : ℝ := s * flatPsi s

lemma exists_lipschitz_flatH : ∃ K : NNReal, LipschitzWith K flatH := by
  have hcd : Continuous (deriv flatPsi) := (contDiff_flatPsi (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcd.continuousOn
  have hd : Differentiable ℝ flatH :=
    differentiable_id.mul ((contDiff_flatPsi (n := 1)).differentiable one_ne_zero)
  refine ⟨(1 + max C 0).toNNReal, lipschitzWith_of_nnNorm_deriv_le hd fun s => ?_⟩
  have hder : deriv flatH s = flatPsi s + s * deriv flatPsi s := by
    unfold flatH
    have h := ((hasDerivAt_id' s).fun_mul (((contDiff_flatPsi (n := 1)).differentiable
      one_ne_zero) s).hasDerivAt).deriv
    rw [h]; ring
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity), hder]
  have hψ := flatPsi_nonneg s; have hψ1 := flatPsi_le_one s
  by_cases hs : s ∈ Set.Icc (1 / 2 : ℝ) 1
  · have h1 := hC s hs
    rw [Real.norm_eq_abs] at h1 ⊢
    have hs0 : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
    calc |flatPsi s + s * deriv flatPsi s| ≤ |flatPsi s| + |s| * |deriv flatPsi s| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 + 1 * max C 0 := by
          rw [abs_of_nonneg hψ]
          gcongr
          exact h1.trans (le_max_left _ _)
      _ = 1 + max C 0 := by ring
  · have h0 : deriv flatPsi s = 0 := by
      apply deriv_flatPsi_eq_zero
      by_contra hc; push Not at hc; exact hs ⟨hc.1, hc.2⟩
    rw [h0, mul_zero, add_zero, Real.norm_eq_abs, abs_of_nonneg hψ]
    linarith [le_max_right C 0]

/-- Scaled flattening `φ_ε(t) = t ψ(t/ε)`: `0` for `t ≤ ε/2`, `t` for `t ≥ ε`. -/
def flatPhi (ε t : ℝ) : ℝ := t * flatPsi (t / ε)

lemma flatPhi_of_le {ε t : ℝ} (hε : 0 < ε) (h : t ≤ ε / 2) : flatPhi ε t = 0 := by
  unfold flatPhi; rw [flatPsi_of_le, mul_zero]
  rw [div_le_iff₀ hε]; linarith

lemma flatPhi_of_ge {ε t : ℝ} (hε : 0 < ε) (h : ε ≤ t) : flatPhi ε t = t := by
  unfold flatPhi; rw [flatPsi_of_ge, mul_one]
  rw [le_div_iff₀ hε]; linarith

lemma flatPhi_mem {ε t : ℝ} (ht : 0 ≤ t) : 0 ≤ flatPhi ε t ∧ flatPhi ε t ≤ t := by
  unfold flatPhi
  exact ⟨mul_nonneg ht (flatPsi_nonneg _), mul_le_of_le_one_right ht (flatPsi_le_one _)⟩

lemma flatPhi_eq {ε : ℝ} (hε : 0 < ε) (t : ℝ) : flatPhi ε t = ε * flatH (t / ε) := by
  unfold flatPhi flatH; field_simp

lemma contDiff_flatPhi (ε : ℝ) {n : ℕ∞} : ContDiff ℝ n (flatPhi ε) :=
  contDiff_id.mul (contDiff_flatPsi.comp (contDiff_id.div_const ε))

lemma lipschitz_flatPhi {ε : ℝ} (hε : 0 < ε) {K : NNReal} (hK : LipschitzWith K flatH) :
    LipschitzWith K (flatPhi ε) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  rw [flatPhi_eq hε, flatPhi_eq hε, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε]
  have := hK.dist_le_mul (a / ε) (b / ε)
  rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hε] at this
  calc ε * |flatH (a / ε) - flatH (b / ε)| ≤ ε * (K * (|a - b| / ε)) :=
        mul_le_mul_of_nonneg_left this hε.le
    _ = K * |a - b| := by field_simp


/-- Unit vector `e_k` of `ℝ³`. -/
def sv (k : Fin 3) : R3 := EuclideanSpace.single k 1

lemma sv_apply (k i : Fin 3) : sv k i = if i = k then 1 else 0 := by
  by_cases h : i = k
  · subst h; simp [sv]
  · simp [sv, h]

/-- Flattening map `y ↦ (y 0, φ_ε(y 1), φ_ε(y 2))`. -/
def flatMap (ε : ℝ) (y : R3) : R3 :=
  y + (flatPhi ε (y 1) - y 1) • sv 1 + (flatPhi ε (y 2) - y 2) • sv 2

@[simp] lemma flatMap_0 (ε : ℝ) (y : R3) : flatMap ε y 0 = y 0 := by simp [flatMap, sv_apply]
@[simp] lemma flatMap_1 (ε : ℝ) (y : R3) : flatMap ε y 1 = flatPhi ε (y 1) := by
  simp [flatMap, sv_apply]
@[simp] lemma flatMap_2 (ε : ℝ) (y : R3) : flatMap ε y 2 = flatPhi ε (y 2) := by
  simp [flatMap, sv_apply]

lemma contDiff_flatMap (ε : ℝ) {n : ℕ∞} : ContDiff ℝ n (flatMap ε) := by
  have h1 : ContDiff ℝ n fun y : R3 => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ n fun y : R3 => y 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  unfold flatMap
  exact (contDiff_id.add ((((contDiff_flatPhi ε).comp h1).sub h1).smul contDiff_const)).add
    ((((contDiff_flatPhi ε).comp h2).sub h2).smul contDiff_const)

lemma flatMap_eq_of_ge {ε : ℝ} (hε : 0 < ε) {y : R3} (h1 : ε ≤ y 1) (h2 : ε ≤ y 2) :
    flatMap ε y = y := by
  ext k; fin_cases k
  · simp
  · simp [flatPhi_of_ge hε h1]
  · simp [flatPhi_of_ge hε h2]

lemma lipschitz_flatMap {ε : ℝ} (hε : 0 < ε) {K : NNReal} (hK : LipschitzWith K flatH) :
    LipschitzWith (max 1 K) (flatMap ε) := by
  have hφ := lipschitz_flatPhi hε hK
  refine LipschitzWith.of_dist_le_mul fun y z => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [flatMap_0, flatMap_1, flatMap_2]
  set K' : ℝ := ((max 1 K : NNReal) : ℝ)
  have hK1 : (1 : ℝ) ≤ K' := by simp [K']
  have hKK : (K : ℝ) ≤ K' := by simp [K']
  have d1 := hφ.dist_le_mul (y 1) (z 1)
  have d2 := hφ.dist_le_mul (y 2) (z 2)
  have a0 := dist_nonneg (x := y 0) (y := z 0)
  have a1 := dist_nonneg (x := y 1) (y := z 1)
  have a2 := dist_nonneg (x := y 2) (y := z 2)
  have b1 := dist_nonneg (x := flatPhi ε (y 1)) (y := flatPhi ε (z 1))
  have b2 := dist_nonneg (x := flatPhi ε (y 2)) (y := flatPhi ε (z 2))
  have e1 : dist (flatPhi ε (y 1)) (flatPhi ε (z 1)) ≤ K' * dist (y 1) (z 1) :=
    d1.trans (mul_le_mul_of_nonneg_right hKK a1)
  have e2 : dist (flatPhi ε (y 2)) (flatPhi ε (z 2)) ≤ K' * dist (y 2) (z 2) :=
    d2.trans (mul_le_mul_of_nonneg_right hKK a2)
  have hsq : dist (y 0) (z 0) ^ 2 + dist (flatPhi ε (y 1)) (flatPhi ε (z 1)) ^ 2 +
      dist (flatPhi ε (y 2)) (flatPhi ε (z 2)) ^ 2 ≤
      K' ^ 2 * (dist (y 0) (z 0) ^ 2 + dist (y 1) (z 1) ^ 2 + dist (y 2) (z 2) ^ 2) := by
    have hK2 : 1 ≤ K' ^ 2 := by nlinarith
    have f0 : dist (y 0) (z 0) ^ 2 ≤ K' ^ 2 * dist (y 0) (z 0) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_right hK2 (sq_nonneg (dist (y 0) (z 0)))]
    have f1 := pow_le_pow_left₀ b1 e1 2
    have f2 := pow_le_pow_left₀ b2 e2 2
    rw [mul_pow] at f1 f2
    nlinarith
  calc Real.sqrt (dist (y 0) (z 0) ^ 2 + dist (flatPhi ε (y 1)) (flatPhi ε (z 1)) ^ 2 +
        dist (flatPhi ε (y 2)) (flatPhi ε (z 2)) ^ 2)
      ≤ Real.sqrt (K' ^ 2 * (dist (y 0) (z 0) ^ 2 + dist (y 1) (z 1) ^ 2 +
          dist (y 2) (z 2) ^ 2)) := Real.sqrt_le_sqrt hsq
    _ = K' * Real.sqrt (dist (y 0) (z 0) ^ 2 + dist (y 1) (z 1) ^ 2 + dist (y 2) (z 2) ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]

/-- Projection onto the plane `{y k = 0}`. -/
def projZ (k : Fin 3) (y : R3) : R3 := y - y k • sv k

lemma projZ_apply (k i : Fin 3) (y : R3) : projZ k y i = if i = k then 0 else y i := by
  by_cases h : i = k
  · subst h; simp [projZ, sv_apply]
  · simp [projZ, sv_apply, h]

lemma contDiff_projZ (k : Fin 3) {n : ℕ∞} : ContDiff ℝ n (projZ k) := by
  unfold projZ
  exact contDiff_id.sub (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff).smul contDiff_const)

lemma projZ_eq_self {k : Fin 3} {y : R3} (h : y k = 0) : projZ k y = y := by
  ext i; rw [projZ_apply]; split_ifs with hi
  · subst hi; exact h.symm
  · rfl

/-- Odd sign cutoff: `1` for `t ≥ ε/2`, `-1` for `t ≤ -ε/2`. -/
def sgnCut (ε t : ℝ) : ℝ := Real.smoothTransition (2 * t / ε) - Real.smoothTransition (-(2 * t / ε))

lemma sgnCut_neg (ε t : ℝ) : sgnCut ε (-t) = -sgnCut ε t := by
  unfold sgnCut; rw [show 2 * -t / ε = -(2 * t / ε) by ring, neg_neg]; ring

lemma sgnCut_of_ge {ε t : ℝ} (hε : 0 < ε) (h : ε / 2 ≤ t) : sgnCut ε t = 1 := by
  unfold sgnCut
  have h1 : 1 ≤ 2 * t / ε := by rw [le_div_iff₀ hε]; linarith
  rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

lemma contDiff_sgnCut (ε : ℝ) {n : ℕ∞} : ContDiff ℝ n (sgnCut ε) := by
  unfold sgnCut
  exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const ε)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).div_const ε).neg)

/-- **Odd extension** across both reflection planes of a function vanishing near them. -/
def oddExtW (ε : ℝ) (f : R3 → ℝ) (y : R3) : ℝ :=
  sgnCut ε (y 1) * sgnCut ε (y 2) * wedgeReflect 0 f y

lemma fderiv_eq_zero_of_vanish {f : R3 → ℝ} {x : R3} {U : Set R3} (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ z ∈ U, f z = 0) : fderiv ℝ f x = 0 := by
  have hev : f =ᶠ[𝓝 x] fun _ => 0 := Filter.eventually_of_mem (hU.mem_nhds hx) hf
  rw [hev.fderiv_eq, fderiv_const_apply]

lemma contDiff_oddExtW {ε : ℝ} (hε : 0 < ε) {f : R3 → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : ∀ y, y 1 ≤ ε / 2 ∨ y 2 ≤ ε / 2 → f y = 0) : ContDiff ℝ 2 (oddExtW ε f) := by
  have hW : ContDiff ℝ 2 (wedgeReflect 0 f) := by
    refine contDiff_wedgeReflect hf (fun x hx => ?_) (fun x hx => ?_)
    · rw [fderiv_eq_zero_of_vanish (U := {z : R3 | z 1 < ε / 2})
        (isOpen_lt (continuous_coord 1) continuous_const) (by simp [hx]; linarith)
        (fun z hz => h0 z (Or.inl (le_of_lt hz)))]; rfl
    · rw [fderiv_eq_zero_of_vanish (U := {z : R3 | z 2 < ε / 2})
        (isOpen_lt (continuous_coord 2) continuous_const) (by simp [hx]; linarith)
        (fun z hz => h0 z (Or.inr (le_of_lt hz)))]; rfl
  have h1 : ContDiff ℝ 2 fun y : R3 => y 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff
  have h2 : ContDiff ℝ 2 fun y : R3 => y 2 := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff
  exact (((contDiff_sgnCut ε).comp h1).mul ((contDiff_sgnCut ε).comp h2)).mul hW

lemma oddExtW_reflNeg_one (ε : ℝ) (f : R3 → ℝ) (y : R3) :
    oddExtW ε f (reflNeg 1 0 y) = -oddExtW ε f y := by
  unfold oddExtW
  rw [wedgeReflect_reflNeg (by decide), reflNeg_apply_self, reflNeg_apply_ne (by decide),
    neg_zero, zero_sub, sgnCut_neg]; ring

lemma oddExtW_reflNeg_two (ε : ℝ) (f : R3 → ℝ) (y : R3) :
    oddExtW ε f (reflNeg 2 0 y) = -oddExtW ε f y := by
  unfold oddExtW
  rw [wedgeReflect_reflNeg (by decide), reflNeg_apply_self, reflNeg_apply_ne (by decide),
    neg_zero, zero_sub, sgnCut_neg]; ring

lemma oddExtW_eq_of_nonneg {ε : ℝ} (hε : 0 < ε) {f : R3 → ℝ}
    (h0 : ∀ y, y 1 ≤ ε / 2 ∨ y 2 ≤ ε / 2 → f y = 0) {y : R3} (h1 : 0 ≤ y 1) (h2 : 0 ≤ y 2) :
    oddExtW ε f y = f y := by
  unfold oddExtW
  rw [wedgeReflect_of_mem (by rw [neg_zero, zero_div]; exact h1)
    (by rw [neg_zero, zero_div]; exact h2)]
  by_cases hy : ε / 2 ≤ y 1 ∧ ε / 2 ≤ y 2
  · rw [sgnCut_of_ge hε hy.1, sgnCut_of_ge hε hy.2]; ring
  · have : y 1 ≤ ε / 2 ∨ y 2 ≤ ε / 2 := by
      by_contra hc; push Not at hc; exact hy ⟨hc.1.le, hc.2.le⟩
    rw [h0 y this]; ring

lemma oddExtW_eq_fold (ε : ℝ) (f : R3 → ℝ) (y : R3) :
    oddExtW ε f y = sgnCut ε (y 1) * sgnCut ε (y 2) * f (wedgeFold 0 y) := by
  unfold oddExtW; rw [wedgeReflect_eq_fold]

lemma wedgeFold_zero_apply_one (y : R3) : wedgeFold 0 y 1 = |y 1| := by
  rw [wedgeFold_apply_ne (by decide), negFold_eq_abs]; simp

lemma wedgeFold_zero_apply_two (y : R3) : wedgeFold 0 y 2 = |y 2| := by
  rw [wedgeFold_apply_ne (by decide), negFold_eq_abs]; simp

/-! ### Upper bound: plane-killing, flattening, odd extension -/

lemma wDens_congr_nhds {ρ w₁ w₂ : R3 → ℝ} {y : R3} (h : w₁ =ᶠ[𝓝 y] w₂) (a₀ a₁ a₂ : ℝ) :
    wDens ρ a₀ a₁ a₂ w₁ y = wDens ρ a₀ a₁ a₂ w₂ y := by
  unfold wDens gradVec; rw [h.fderiv_eq]

lemma abs_gradVec_le (w : R3 → ℝ) (y : R3) (i : Fin 3) : |gradVec w y i| ≤ ‖fderiv ℝ w y‖ := by
  unfold gradVec
  have := (fderiv ℝ w y).le_opNorm (EuclideanSpace.single i 1)
  have hn : ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖ = 1 := by simp
  rw [hn, mul_one, Real.norm_eq_abs] at this
  exact this

lemma wDens_le_of_bound {ρ w : R3 → ℝ} {y : R3} {C M : ℝ} (hρ0 : 0 ≤ ρ y) (hρ : ρ y ≤ C)
    (hM : ‖fderiv ℝ w y‖ ≤ M) : wDens ρ 2 (1 / 2) (1 / 2) w y ≤ C * (3 * M ^ 2) := by
  have hb : ∀ i, gradVec w y i ^ 2 ≤ M ^ 2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_gradVec_le w y i).trans hM) 2
  unfold wDens
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
  have hs : 2 * gradVec w y 0 ^ 2 + 1 / 2 * gradVec w y 1 ^ 2 + 1 / 2 * gradVec w y 2 ^ 2
      ≤ 3 * M ^ 2 := by linarith
  have hs0 : 0 ≤ 2 * gradVec w y 0 ^ 2 + 1 / 2 * gradVec w y 1 ^ 2 +
      1 / 2 * gradVec w y 2 ^ 2 := by positivity
  calc _ ≤ ρ y * (3 * M ^ 2) := mul_le_mul_of_nonneg_left hs hρ0
    _ ≤ C * (3 * M ^ 2) := mul_le_mul_of_nonneg_right hρ (hs0.trans hs)

/-- Kill the traces of `h` on the planes `{y 1 = 0}` and `{y 2 = 0}`. -/
def killPlanes (h : R3 → ℝ) (y : R3) : ℝ :=
  h y - h (projZ 1 y) - h (projZ 2 y) + h (projZ 1 (projZ 2 y))

lemma contDiff_killPlanes {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) : ContDiff ℝ 2 (killPlanes h) := by
  unfold killPlanes
  exact ((hh.sub (hh.comp (contDiff_projZ 1))).sub (hh.comp (contDiff_projZ 2))).add
    (hh.comp ((contDiff_projZ 1).comp (contDiff_projZ 2)))

lemma killPlanes_eq_zero (h : R3 → ℝ) {y : R3} (hy : y 1 = 0 ∨ y 2 = 0) :
    killPlanes h y = 0 := by
  unfold killPlanes
  rcases hy with hy | hy
  · have h2 : (projZ 2 y) 1 = 0 := by rw [projZ_apply]; simp [hy]
    rw [projZ_eq_self hy, projZ_eq_self h2]; ring
  · rw [projZ_eq_self hy]; ring

/-- Closed quadrant `[-L, L] × [0, L]²`. -/
def quadC (L : ℝ) : Set R3 := {y | y ∈ cbox L ∧ 0 ≤ y 1 ∧ 0 ≤ y 2}

lemma projZ_mem_quadC {k : Fin 3} {L : ℝ} {y : R3} (hy : y ∈ quadC L) :
    projZ k y ∈ quadC L := by
  have hL : 0 ≤ L := by have := (hy.1 1); linarith [this.1, this.2]
  refine ⟨fun i => ?_, ?_, ?_⟩
  · rw [projZ_apply]; split_ifs
    · constructor <;> linarith
    · exact hy.1 i
  · rw [projZ_apply]; split_ifs
    · exact le_rfl
    · exact hy.2.1
  · rw [projZ_apply]; split_ifs
    · exact le_rfl
    · exact hy.2.2

/-- The pulled-back competitor vanishes on the faces of the closed quadrant. -/
lemma eq_zero_comp_dblT {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : Continuous e)
    (hb : VanishesBoxBdryR L e) {z : R3} (hz : z ∈ quadC L)
    (hk : z 1 = 0 ∨ z 2 = 0 ∨ ∃ k, |z k| = L) : e (dblT L z) = 0 := by
  have h0 := hz.1 0; have h1 := hz.1 1; have h2 := hz.1 2
  have hz1 := hz.2.1; have hz2 := hz.2.2
  refine eq_zero_of_vanishesBoxBdryR hL he hb ?_ ?_
  · intro k; fin_cases k <;> simp <;> constructor <;> linarith [h0.1, h0.2, h1.2, h2.2]
  · rcases hk with h | h | ⟨k, hk⟩
    · exact ⟨1, Or.inr (by simp [h]; ring)⟩
    · exact ⟨2, Or.inr (by simp [h]; ring)⟩
    · fin_cases k
      · rcases (abs_eq hL.le).mp hk with h | h
        · exact ⟨0, Or.inl (by simp [show z 0 = L from h])⟩
        · exact ⟨0, Or.inr (by simp [show z 0 = -L from h])⟩
      · have : z 1 = L := by change |z 1| = L at hk; rw [abs_of_nonneg hz1] at hk; exact hk
        exact ⟨1, Or.inl (by simp [this]; ring)⟩
      · have : z 2 = L := by change |z 2| = L at hk; rw [abs_of_nonneg hz2] at hk; exact hk
        exact ⟨2, Or.inl (by simp [this]; ring)⟩

lemma killPlanes_comp_dblT_eq {L : ℝ} (hL : 0 < L) {e : R3 → ℝ} (he : Continuous e)
    (hb : VanishesBoxBdryR L e) {z : R3} (hz : z ∈ quadC L) :
    killPlanes (e ∘ dblT L) z = e (dblT L z) := by
  unfold killPlanes
  simp only [Function.comp_apply]
  have p1 : e (dblT L (projZ 1 z)) = 0 :=
    eq_zero_comp_dblT hL he hb (projZ_mem_quadC hz) (Or.inl (by rw [projZ_apply]; simp))
  have p2 : e (dblT L (projZ 2 z)) = 0 :=
    eq_zero_comp_dblT hL he hb (projZ_mem_quadC hz) (Or.inr (Or.inl (by rw [projZ_apply]; simp)))
  have p12 : e (dblT L (projZ 1 (projZ 2 z))) = 0 :=
    eq_zero_comp_dblT hL he hb (projZ_mem_quadC (projZ_mem_quadC hz))
      (Or.inl (by rw [projZ_apply]; simp))
  rw [p1, p2, p12]; ring

lemma flatMap_mem_quadC {ε L : ℝ} {y : R3} (hy : y ∈ quadC L) :
    flatMap ε y ∈ quadC L := by
  have m1 := flatPhi_mem (ε := ε) hy.2.1; have m2 := flatPhi_mem (ε := ε) hy.2.2
  have h1 := hy.1 1; have h2 := hy.1 2
  refine ⟨fun k => ?_, by simpa using m1.1, by simpa using m2.1⟩
  fin_cases k
  · simpa using hy.1 0
  · simp; constructor <;> linarith [m1.1, m1.2, h1.1, h1.2]
  · simp; constructor <;> linarith [m2.1, m2.2, h2.1, h2.2]

lemma flatMap_abs_eq {ε L : ℝ} (hε : 0 < ε) (hεL : ε ≤ L) {y : R3} (hy : y ∈ quadC L) {k : Fin 3}
    (hk : |y k| = L) : |flatMap ε y k| = L := by
  fin_cases k
  · simpa using hk
  · have : y 1 = L := by change |y 1| = L at hk; rw [abs_of_nonneg hy.2.1] at hk; exact hk
    simp [this, flatPhi_of_ge hε hεL, abs_of_pos (hε.trans_le hεL)]
  · have : y 2 = L := by change |y 2| = L at hk; rw [abs_of_nonneg hy.2.2] at hk; exact hk
    simp [this, flatPhi_of_ge hε hεL, abs_of_pos (hε.trans_le hεL)]

lemma wedgeFold_mem_quadC {L : ℝ} {y : R3} (hy : y ∈ cbox L) : wedgeFold 0 y ∈ quadC L := by
  refine ⟨fun k => ?_, ?_, ?_⟩
  · fin_cases k
    · simpa [wedgeFold_apply_zero] using hy 0
    · have := hy 1
      simp only [Fin.mk_one, wedgeFold_zero_apply_one]
      constructor <;> cases abs_cases (y 1) <;> linarith [this.1, this.2]
    · have := hy 2
      simp only [Fin.reduceFinMk, wedgeFold_zero_apply_two]
      constructor <;> cases abs_cases (y 2) <;> linarith [this.1, this.2]
  · rw [wedgeFold_zero_apply_one]; exact abs_nonneg _
  · rw [wedgeFold_zero_apply_two]; exact abs_nonneg _

lemma abs_wedgeFold_apply (y : R3) (k : Fin 3) : |wedgeFold 0 y k| = |y k| := by
  fin_cases k
  · rfl
  · simp only [Fin.mk_one, wedgeFold_zero_apply_one, abs_abs]
  · simp only [Fin.reduceFinMk, wedgeFold_zero_apply_two, abs_abs]

lemma dblQuad_sub_quadC (L : ℝ) : dblQuad L ⊆ quadC L := fun y hy =>
  ⟨fun k => by
    have h0 := hy.1; have h1 := hy.2.1; have h2 := hy.2.2
    fin_cases k
    · exact ⟨h0.1.le, h0.2⟩
    · change -L ≤ y 1 ∧ y 1 ≤ L; exact ⟨by linarith [h1.1, h1.2], h1.2⟩
    · change -L ≤ y 2 ∧ y 2 ≤ L; exact ⟨by linarith [h2.1, h2.2], h2.2⟩, hy.2.1.1.le, hy.2.2.1.le⟩

/-- **One flattening step:** for each `ε ∈ (0, L]` the doubled-box form is bounded by four times
the quadrant energy of the flattened, plane-killed competitor. -/
lemma dblDtNQuad_le_flat {L c_min C_max ε : ℝ} (hL : 0 < L) (hc : 0 < c_min) {γ g e : R3 → ℝ}
    (hγ : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (hg : ContDiff ℝ 2 g)
    (hodd₁ : ∀ x, g (reflNeg 1 L x) = -g x) (hodd₂ : ∀ x, g (reflNeg 2 L x) = -g x)
    (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) (hε : 0 < ε) (hεL : ε ≤ L) :
    weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc)
        (continuous_dblMat (L := L) hγ) (isAnisoElliptic_dblMat hc hbnd)
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num))) ≤
      4 * ∫ y in dblQuad L, wDens (dblRho L γ) 2 (1 / 2) (1 / 2)
        (g ∘ dblT L + killPlanes (e ∘ dblT L) ∘ flatMap ε) y := by
  set G : R3 → ℝ := g ∘ dblT L with hG_def
  set f : R3 → ℝ := killPlanes (e ∘ dblT L) ∘ flatMap ε with hf_def
  have hG : ContDiff ℝ 2 G := hg.comp (contDiff_dblT L)
  have hf : ContDiff ℝ 2 f :=
    (contDiff_killPlanes (he.comp (contDiff_dblT L))).comp (contDiff_flatMap ε)
  have hf0 : ∀ y, y 1 ≤ ε / 2 ∨ y 2 ≤ ε / 2 → f y = 0 := fun y hy => by
    simp only [f, Function.comp_apply]
    refine killPlanes_eq_zero _ ?_
    rcases hy with h | h
    · left; rw [flatMap_1, flatPhi_of_le hε h]
    · right; rw [flatMap_2, flatPhi_of_le hε h]
  set W : R3 → ℝ := oddExtW ε f with hW_def
  have hW : ContDiff ℝ 2 W := contDiff_oddExtW hε hf hf0
  have hbW : VanishesBoxBdryR (2 * L) W :=
    vanishesBoxBdryR_of_closed (by positivity) fun y hy hk => by
      have h2 : 2 * L / 2 = L := by ring
      have h3 : -(2 * L) / 2 = -L := by ring
      simp only [h2, h3] at hy hk
      have hk' : ∃ k, |y k| = L := by
        obtain ⟨k, hk⟩ := hk; refine ⟨k, ?_⟩
        rcases hk with h | h
        · rw [h, abs_of_pos hL]
        · rw [h, abs_neg, abs_of_pos hL]
      obtain ⟨k, hk⟩ := hk'
      have hq := wedgeFold_mem_quadC hy
      have hq' := flatMap_mem_quadC (ε := ε) hq
      have hab : |flatMap ε (wedgeFold 0 y) k| = L :=
        flatMap_abs_eq hε hεL hq (by rw [abs_wedgeFold_apply, hk])
      simp only [W, oddExtW_eq_fold, f, Function.comp_apply]
      rw [killPlanes_comp_dblT_eq hL he.continuous hb hq',
        eq_zero_comp_dblT hL he.continuous hb hq' (Or.inr (Or.inr ⟨k, hab⟩)), mul_zero]
  have hle := weakAnisoDtNQuad_le_energy (by positivity : 0 < 2 * L) (half_pos hc)
    (continuous_dblMat (L := L) hγ) (isAnisoElliptic_dblMat hc hbnd) hG hW hbW
  rw [anisoWeakBilin_dblMat] at hle
  refine hle.trans (le_of_eq ?_)
  have hodd1 : ∀ y, (G + W) (reflNeg 1 0 y) = -(G + W) y := fun y => by
    simp only [Pi.add_apply, G, Function.comp_apply, dblT_reflNeg (by decide : (1 : Fin 3) ≠ 0),
      hodd₁, W, oddExtW_reflNeg_one]
    ring
  have hodd2 : ∀ y, (G + W) (reflNeg 2 0 y) = -(G + W) y := fun y => by
    simp only [Pi.add_apply, G, Function.comp_apply, dblT_reflNeg (by decide : (2 : Fin 3) ≠ 0),
      hodd₂, W, oddExtW_reflNeg_two]
    ring
  rw [refE_eq_four_mul_quad (w := G + W) hγ ((hG.add hW).of_le (by norm_num)) hodd1 hodd2]
  congr 1
  refine setIntegral_congr_fun (measurableSet_dblQuad L) fun y hy => wDens_congr_nhds ?_ _ _ _
  have hU : IsOpen ({z : R3 | 0 < z 1} ∩ {z | 0 < z 2}) :=
    (isOpen_lt continuous_const (continuous_coord 1)).inter
      (isOpen_lt continuous_const (continuous_coord 2))
  refine Filter.eventually_of_mem (hU.mem_nhds ⟨hy.2.1.1, hy.2.2.1⟩) fun z hz => ?_
  simp only [Pi.add_apply, W, oddExtW_eq_of_nonneg hε hf0 hz.1.le hz.2.le]
  rfl

lemma eventually_div_lt {L m : ℝ} (hm : 0 < m) :
    ∀ᶠ n : ℕ in Filter.atTop, L / ((n : ℝ) + 2) < m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (L / m)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_lt_iff₀ (by positivity)]
  have := (div_lt_iff₀ hm).mp hN
  nlinarith

/-- **Upper bound (flattening + dominated convergence):** for `g` odd under both wedge
reflections, the doubled-box weak `H¹` DtN quadratic form is at most four times the `Q_L` one. -/
theorem dblDtNQuad_le_four_mul_isoDtNQuad {L c_min C_max : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {γ g : R3 → ℝ} (hγ : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hg : ContDiff ℝ 2 g) (hodd₁ : ∀ x, g (reflNeg 1 L x) = -g x)
    (hodd₂ : ∀ x, g (reflNeg 2 L x) = -g x) :
    weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc)
        (continuous_dblMat (L := L) hγ) (isAnisoElliptic_dblMat hc hbnd)
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num))) ≤
      4 * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) := by
  set QD := weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc)
    (continuous_dblMat (L := L) hγ) (isAnisoElliptic_dblMat hc hbnd)
    (embH1 (2 * L) (by positivity) (g ∘ dblT L) ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
    (embH1 (2 * L) (by positivity) (g ∘ dblT L) ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
    with hQD
  suffices h : ∀ e, ContDiff ℝ 2 e → VanishesBoxBdryR L e → QD ≤ 4 * qE L γ (g + e) by
    rw [weakAnisoDtNQuad_eq_sInf_smooth hL hc (continuous_isoMat3 hγ)
      (isAnisoElliptic_isoMat3 hbnd) hg, ← div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
    refine le_csInf ⟨_, 0, contDiff_const, fun _ _ _ => ⟨rfl, rfl⟩, rfl⟩ ?_
    rintro _ ⟨e, he, hb, rfl⟩
    rw [anisoWeakBilin_isoMat3, div_le_iff₀' (by norm_num : (0 : ℝ) < 4)]
    exact h e he hb
  intro e he hb
  set G : R3 → ℝ := g ∘ dblT L with hG_def
  set et : R3 → ℝ := killPlanes (e ∘ dblT L) with het_def
  have hG : ContDiff ℝ 2 G := hg.comp (contDiff_dblT L)
  have het : ContDiff ℝ 2 et := contDiff_killPlanes (he.comp (contDiff_dblT L))
  set ε : ℕ → ℝ := fun n => L / ((n : ℝ) + 2) with hε_def
  have hεpos : ∀ n, 0 < ε n := fun n => by positivity
  have hεL : ∀ n, ε n ≤ L := fun n =>
    div_le_self hL.le (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])
  set F : ℕ → R3 → ℝ := fun n => wDens (dblRho L γ) 2 (1 / 2) (1 / 2) (G + et ∘ flatMap (ε n))
    with hF_def
  set Flim : R3 → ℝ := wDens (dblRho L γ) 2 (1 / 2) (1 / 2) ((g + e) ∘ dblT L) with hFlim_def
  have hstep : ∀ n, QD ≤ 4 * ∫ y in dblQuad L, F n y := fun n =>
    dblDtNQuad_le_flat hL hc hγ hbnd hg hodd₁ hodd₂ he hb (hεpos n) (hεL n)
  -- uniform bounds
  obtain ⟨MG, hMG⟩ := (isCompact_cbox L).exists_bound_of_continuousOn
    (hG.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨Me, hMe⟩ := (isCompact_cbox L).exists_bound_of_continuousOn
    (het.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨K, hK⟩ := exists_lipschitz_flatH
  set K' : ℝ := ((max 1 K : NNReal) : ℝ)
  have hMe0 : 0 ≤ Me := (norm_nonneg _).trans (hMe 0 (fun k => by simp [hL.le]))
  have hK'0 : 0 ≤ K' := NNReal.coe_nonneg _
  set B : ℝ := C_max * (3 * (MG + Me * K') ^ 2)
  have hsubQ := dblQuad_sub_quadC L
  have hlim : Filter.Tendsto (fun n => ∫ y in dblQuad L, F n y) Filter.atTop
      (𝓝 (∫ y in dblQuad L, Flim y)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B) (fun n => ?_)
      (integrableOn_of_continuous_sub_cbox continuous_const fun y hy => (hsubQ hy).1)
      (fun n => ?_) ?_
    · exact (continuous_wDens (continuous_dblRho hγ)
        ((hG.add (het.comp (contDiff_flatMap (ε n)))).of_le (by norm_num)) _ _ _)
        |>.aestronglyMeasurable
    · refine (ae_restrict_iff' (measurableSet_dblQuad L)).mpr (Filter.Eventually.of_forall
        fun y hy => ?_)
      have hq := hsubQ hy
      have hfq := flatMap_mem_quadC (ε := ε n) hq
      have hρ := wedgeReflect_bounds hbnd (L := L) (dblT L y)
      have hρ0 : 0 ≤ dblRho L γ y := hc.le.trans hρ.1
      have hρall : ∀ z, 0 ≤ dblRho L γ z := fun z =>
        hc.le.trans (wedgeReflect_bounds hbnd (L := L) (dblT L z)).1
      have hnn : 0 ≤ F n y := wDens_nonneg hρall (by norm_num) (by norm_num) (by norm_num) y
      rw [Real.norm_of_nonneg hnn]
      refine wDens_le_of_bound hρ0 hρ.2 ?_
      have hdG : DifferentiableAt ℝ G y := (hG.differentiable (by norm_num)) y
      have hdf : DifferentiableAt ℝ (et ∘ flatMap (ε n)) y :=
        ((het.comp (contDiff_flatMap (ε n))).differentiable (by norm_num)) y
      have hsum : fderiv ℝ (G + et ∘ flatMap (ε n)) y =
          fderiv ℝ G y + fderiv ℝ (et ∘ flatMap (ε n)) y :=
        (hdG.hasFDerivAt.add hdf.hasFDerivAt).fderiv
      have hcomp : fderiv ℝ (et ∘ flatMap (ε n)) y =
          (fderiv ℝ et (flatMap (ε n) y)).comp (fderiv ℝ (flatMap (ε n)) y) :=
        fderiv_comp y ((het.differentiable (by norm_num)) _)
          (((contDiff_flatMap (ε n) (n := 1)).differentiable (by norm_num)) y)
      have hfl : ‖fderiv ℝ (flatMap (ε n)) y‖ ≤ K' :=
        norm_fderiv_le_of_lipschitz ℝ (lipschitz_flatMap (hεpos n) hK)
      rw [hsum]
      refine (norm_add_le _ _).trans (add_le_add (hMG y hq.1) ?_)
      rw [hcomp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hMe _ hfq.1) hfl (norm_nonneg _) hMe0)
    · have hnull : ∀ᵐ y ∂volume, y ∉ gridPlanes L :=
        measure_eq_zero_iff_ae_notMem.mp (volume_gridPlanes L)
      filter_upwards [ae_restrict_mem (measurableSet_dblQuad L), ae_restrict_of_ae hnull]
        with y hy hyG
      have hy0 : y 0 < L := lt_of_le_of_ne hy.1.2 fun h => hyG ⟨0, Or.inl h⟩
      have hy1 : y 1 < L := lt_of_le_of_ne hy.2.1.2 fun h => hyG ⟨1, Or.inl h⟩
      have hy2 : y 2 < L := lt_of_le_of_ne hy.2.2.2 fun h => hyG ⟨2, Or.inl h⟩
      have hm : 0 < min (y 1) (y 2) := lt_min hy.2.1.1 hy.2.2.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_div_lt (L := L) hm] with n hn
      have hn1 : ε n < y 1 := hn.trans_le (min_le_left _ _)
      have hn2 : ε n < y 2 := hn.trans_le (min_le_right _ _)
      symm
      refine wDens_congr_nhds ?_ _ _ _
      have c0 := continuous_coord 0; have c1 := continuous_coord 1
      have c2 := continuous_coord 2
      filter_upwards [(c1.tendsto y).eventually (lt_mem_nhds hn1),
        (c2.tendsto y).eventually (lt_mem_nhds hn2),
        (c0.tendsto y).eventually (lt_mem_nhds hy.1.1),
        (c0.tendsto y).eventually (gt_mem_nhds hy0),
        (c1.tendsto y).eventually (gt_mem_nhds hy1),
        (c2.tendsto y).eventually (gt_mem_nhds hy2)] with z z1 z2 z0a z0b z1b z2b
      have hzq : z ∈ quadC L := ⟨fun k => by
        fin_cases k
        · exact ⟨z0a.le, z0b.le⟩
        · change -L ≤ z 1 ∧ z 1 ≤ L
          exact ⟨by linarith [hεpos n], z1b.le⟩
        · change -L ≤ z 2 ∧ z 2 ≤ L
          exact ⟨by linarith [hεpos n], z2b.le⟩, by linarith [hεpos n], by linarith [hεpos n]⟩
      simp only [Pi.add_apply, Function.comp_apply, G, et,
        flatMap_eq_of_ge (hεpos n) z1.le z2.le, killPlanes_comp_dblT_eq hL he.continuous hb hzq]
  have hval : ∫ y in dblQuad L, Flim y = qE L γ (g + e) :=
    setIntegral_dblQuad_comp_dblT ((hg.add he).differentiable (by norm_num))
  rw [← hval]
  exact ge_of_tendsto' (hlim.const_mul 4) hstep

/-! ### The lift: quadratic forms, pairings, and single-face equality -/

/-- **Quadratic-form lift:** for `g` odd under both wedge reflections, the doubled-box weak `H¹`
DtN quadratic form is exactly four times the `Q_L` one. -/
theorem dblDtNQuad_eq_four_mul_isoDtNQuad {L c_min C_max : ℝ} (hL : 0 < L) (hc : 0 < c_min)
    {γ g : R3 → ℝ} (hγ : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    (hg : ContDiff ℝ 2 g) (hodd₁ : ∀ x, g (reflNeg 1 L x) = -g x)
    (hodd₂ : ∀ x, g (reflNeg 2 L x) = -g x) :
    weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc)
        (continuous_dblMat (L := L) hγ) (isAnisoElliptic_dblMat hc hbnd)
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num))) =
      4 * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL g (hg.of_le (by norm_num))) :=
  le_antisymm (dblDtNQuad_le_four_mul_isoDtNQuad hL hc hγ hbnd hg hodd₁ hodd₂)
    (four_mul_isoDtNQuad_le_dblDtNQuad hL hc hγ hbnd hg hodd₁ hodd₂)

/-- **Pairing lift:** for `g, φ` odd under both wedge reflections, the doubled-box weak `H¹`
DtN pairing of `g ∘ T, φ ∘ T` is four times the `Q_L` pairing of `g, φ`. -/
theorem dblDtNPairing_eq_four_mul_isoDtNPairing {L c_min C_max : ℝ} (hL : 0 < L)
    (hc : 0 < c_min) {γ g φ : R3 → ℝ} (hγ : Continuous γ)
    (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ)
    (hg₁ : ∀ x, g (reflNeg 1 L x) = -g x) (hg₂ : ∀ x, g (reflNeg 2 L x) = -g x)
    (hφ₁ : ∀ x, φ (reflNeg 1 L x) = -φ x) (hφ₂ : ∀ x, φ (reflNeg 2 L x) = -φ x) :
    weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc)
        (continuous_dblMat (L := L) hγ) (isAnisoElliptic_dblMat hc hbnd)
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
        (embH1 (2 * L) (by positivity) (φ ∘ dblT L)
          ((hφ.comp (contDiff_dblT L)).of_le (by norm_num))) =
      4 * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
        (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL φ (hφ.of_le (by norm_num))) := by
  have h2L : 0 < 2 * L := by positivity
  have hG1 : ContDiff ℝ 1 (g ∘ dblT L) := (hg.comp (contDiff_dblT L)).of_le (by norm_num)
  have hΦ1 : ContDiff ℝ 1 (φ ∘ dblT L) := (hφ.comp (contDiff_dblT L)).of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hpD := weakAnisoDtNPairing_polarize h2L (half_pos hc) (continuous_dblMat (L := L) hγ)
    (isAnisoElliptic_dblMat hc hbnd) (embH1 (2 * L) h2L _ hG1) (embH1 (2 * L) h2L _ hΦ1)
  have hpQ := weakAnisoDtNPairing_polarize hL hc (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hbnd) (embH1 L hL _ hg1) (embH1 L hL _ hφ1)
  rw [← embH1_add h2L hG1 hΦ1, ← embH1_sub h2L hG1 hΦ1] at hpD
  rw [← embH1_add hL hg1 hφ1, ← embH1_sub hL hg1 hφ1] at hpQ
  have hs : weakAnisoDtNPairing h2L (half_pos hc) (continuous_dblMat (L := L) hγ)
      (isAnisoElliptic_dblMat hc hbnd)
      (embH1 (2 * L) h2L (g ∘ dblT L + φ ∘ dblT L) (hG1.add hΦ1))
      (embH1 (2 * L) h2L (g ∘ dblT L + φ ∘ dblT L) (hG1.add hΦ1)) =
    4 * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
      (embH1 L hL (g + φ) (hg1.add hφ1)) (embH1 L hL (g + φ) (hg1.add hφ1)) :=
    dblDtNQuad_eq_four_mul_isoDtNQuad hL hc hγ hbnd (hg.add hφ)
      (fun x => by simp only [hg₁, hφ₁]; ring)
      (fun x => by simp only [hg₂, hφ₂]; ring)
  have hd : weakAnisoDtNPairing h2L (half_pos hc) (continuous_dblMat (L := L) hγ)
      (isAnisoElliptic_dblMat hc hbnd)
      (embH1 (2 * L) h2L (g ∘ dblT L - φ ∘ dblT L) (hG1.sub hΦ1))
      (embH1 (2 * L) h2L (g ∘ dblT L - φ ∘ dblT L) (hG1.sub hΦ1)) =
    4 * weakAnisoDtNPairing hL hc (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
      (embH1 L hL (g - φ) (hg1.sub hφ1)) (embH1 L hL (g - φ) (hg1.sub hφ1)) :=
    dblDtNQuad_eq_four_mul_isoDtNQuad hL hc hγ hbnd (hg.sub hφ)
      (fun x => by simp only [hg₁, hφ₁]; ring)
      (fun x => by simp only [hg₂, hφ₂]; ring)
  linarith

/-- Vanishing on the five unmeasured faces, read off on closed faces. -/
lemma eq_zero_of_vanishesFive {L' : ℝ} {f : R3 → ℝ} (hf : VanishesFiveUnmeasuredFaces3D L' f)
    {p : R3} (hp : p ∈ cbox (L' / 2))
    (hk : p 0 = -L' / 2 ∨ p 1 = L' / 2 ∨ p 1 = -L' / 2 ∨ p 2 = L' / 2 ∨ p 2 = -L' / 2) :
    f p = 0 := by
  have hz : ∀ j : Fin 3, ∀ i : Fin 2, p (j.succAbove i) ∈ Set.Icc (-L' / 2) (L' / 2) :=
    fun j i => by have := hp (j.succAbove i); exact ⟨by linarith [this.1], this.2⟩
  obtain ⟨h0, h1, h2⟩ := hf
  have hrep : ∀ j : Fin 3, boxPoint b3 j (p j) (fun i => p (j.succAbove i)) = p :=
    fun j => boxPoint_removeNth j p
  rcases hk with h | h | h | h | h
  · have := h0 _ (hz 0); rw [← h] at this; rwa [hrep 0] at this
  · have := (h1 _ (hz 1)).1; rw [← h] at this; rwa [hrep 1] at this
  · have := (h1 _ (hz 1)).2; rw [← h] at this; rwa [hrep 1] at this
  · have := (h2 _ (hz 2)).1; rw [← h] at this; rwa [hrep 2] at this
  · have := (h2 _ (hz 2)).2; rw [← h] at this; rwa [hrep 2] at this

/-- Conversely, vanishing on the closed unmeasured faces gives `VanishesFiveUnmeasuredFaces3D`. -/
lemma vanishesFive_of_closed {L' : ℝ} (hL' : 0 ≤ L') {f : R3 → ℝ}
    (h : ∀ p ∈ cbox (L' / 2),
      (p 0 = -L' / 2 ∨ p 1 = L' / 2 ∨ p 1 = -L' / 2 ∨ p 2 = L' / 2 ∨ p 2 = -L' / 2) → f p = 0) :
    VanishesFiveUnmeasuredFaces3D L' f := by
  have hmem : ∀ (j : Fin 3) (t : ℝ) (z : Fin 2 → ℝ), (∀ i, z i ∈ Set.Icc (-L' / 2) (L' / 2)) →
      -L' / 2 ≤ t → t ≤ L' / 2 → boxPoint b3 j t z ∈ cbox (L' / 2) :=
    fun j t z hz ht1 ht2 i => by
      refine Fin.succAboveCases j ?_ ?_ i
      · rw [boxPoint_apply_self]; exact ⟨by linarith, ht2⟩
      · intro i'
        rw [boxPoint_apply_succAbove']
        have := hz i'; exact ⟨by linarith [this.1], this.2⟩
  have hn : -L' / 2 ≤ L' / 2 := by linarith
  refine ⟨fun z hz => h _ (hmem 0 _ z hz le_rfl hn) (Or.inl (boxPoint_apply_self 0 _ z)),
    fun z hz => ⟨h _ (hmem 1 _ z hz hn le_rfl) (Or.inr (Or.inl (boxPoint_apply_self 1 _ z))),
      h _ (hmem 1 _ z hz le_rfl hn) (Or.inr (Or.inr (Or.inl (boxPoint_apply_self 1 _ z))))⟩,
    fun z hz => ⟨h _ (hmem 2 _ z hz hn le_rfl)
      (Or.inr (Or.inr (Or.inr (Or.inl (boxPoint_apply_self 2 _ z))))),
      h _ (hmem 2 _ z hz le_rfl hn)
        (Or.inr (Or.inr (Or.inr (Or.inr (boxPoint_apply_self 2 _ z)))))⟩⟩

/-- **Weak `H¹` single-face DtN equality on the doubled box** `D = [-L/2, L/2] × [-3L/2, L/2]²`,
for Dirichlet data odd under both wedge reflections `x ↦ reflNeg j L x` (`j = 1, 2`), read through
the affine chart `T = dblT L` from the centred cube `(-L, L]³` (transported conductivity
`dblMat L γ = γ̃ ∘ T · diag(2, 1/2, 1/2)`, `γ̃` the wedge reflection of `γ`). The measured face
`{x 0 = L/2}` of `D` is the face `{y 0 = L}` of the chart cube; the test functions vanish on its
other five faces. -/
def HasEqualWeakH1DoubledBoxDtN {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max)
    (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max) : Prop :=
  ∀ (g φ : R3 → ℝ) (hg : ContDiff ℝ 2 g) (hφ : ContDiff ℝ 2 φ),
    (∀ x, g (reflNeg 1 L x) = -g x) → (∀ x, g (reflNeg 2 L x) = -g x) →
    (∀ x, φ (reflNeg 1 L x) = -φ x) → (∀ x, φ (reflNeg 2 L x) = -φ x) →
    VanishesFiveUnmeasuredFaces3D (2 * L) (φ ∘ dblT L) →
    weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc_min)
        (continuous_dblMat (L := L) hγ₁) (isAnisoElliptic_dblMat hc_min hbnd₁)
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
        (embH1 (2 * L) (by positivity) (φ ∘ dblT L)
          ((hφ.comp (contDiff_dblT L)).of_le (by norm_num))) =
      weakAnisoDtNPairing (by positivity : 0 < 2 * L) (half_pos hc_min)
        (continuous_dblMat (L := L) hγ₂) (isAnisoElliptic_dblMat hc_min hbnd₂)
        (embH1 (2 * L) (by positivity) (g ∘ dblT L)
          ((hg.comp (contDiff_dblT L)).of_le (by norm_num)))
        (embH1 (2 * L) (by positivity) (φ ∘ dblT L)
          ((hφ.comp (contDiff_dblT L)).of_le (by norm_num)))

/-- Doubly-odd test data vanishing on the five unmeasured faces of the doubled box vanish on the
five unmeasured faces of `Q_L`. -/
lemma vanishesFive_of_dbl {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ}
    (hφ₁ : ∀ x, φ (reflNeg 1 L x) = -φ x) (hφ₂ : ∀ x, φ (reflNeg 2 L x) = -φ x)
    (hφ5 : VanishesFiveUnmeasuredFaces3D (2 * L) (φ ∘ dblT L)) :
    VanishesFiveUnmeasuredFaces3D L φ := by
  refine vanishesFive_of_closed hL.le fun p hp hk => ?_
  have h0 := hp 0; have h1 := hp 1; have h2 := hp 2
  have hodd : ∀ {j : Fin 3}, (∀ x, φ (reflNeg j L x) = -φ x) → p j = -L / 2 → φ p = 0 :=
    fun {j} hj h => by have := hj p; rw [reflNeg_eq_self h] at this; linarith
  have hq : dblTinv L p ∈ cbox (2 * L / 2) := fun k => by
    rw [show 2 * L / 2 = L by ring]
    fin_cases k <;> simp <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
  have hT : φ p = (φ ∘ dblT L) (dblTinv L p) := by simp [dblT_dblTinv]
  rcases hk with h | h | h | h | h
  · rw [hT]; refine eq_zero_of_vanishesFive hφ5 hq (Or.inl ?_); simp [h]; ring
  · rw [hT]; refine eq_zero_of_vanishesFive hφ5 hq (Or.inr (Or.inl ?_)); simp [h]
  · exact hodd hφ₁ h
  · rw [hT]; refine eq_zero_of_vanishesFive hφ5 hq (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
    simp [h]
  · exact hodd hφ₂ h

/-- **Doubled-box lift (AH75 item 4).** Weak `H¹(Q_L)` single-face DtN equality, measured only on
`{x 0 = L/2}`, lifts to the symmetric (doubly-odd data) weak `H¹` single-face DtN equality on the
doubled box `[-L/2, L/2] × [-3L/2, L/2]²` with the wedge-reflected conductivities. In fact the
doubled-box pairing is exactly four times the `Q_L` pairing
(`dblDtNPairing_eq_four_mul_isoDtNPairing`). -/
theorem wedge_doubled_box_single_face_dtn_lift {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ} (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hbnd₁ : ∀ x, c_min ≤ γ₁ x ∧ γ₁ x ≤ C_max) (hbnd₂ : ∀ x, c_min ≤ γ₂ x ∧ γ₂ x ≤ C_max)
    (hEq : HasEqualWeakH1SingleFaceDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂) :
    HasEqualWeakH1DoubledBoxDtN hL hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ := by
  intro g φ hg hφ hg₁ hg₂ hφ₁ hφ₂ hφ5
  rw [dblDtNPairing_eq_four_mul_isoDtNPairing hL hc_min hγ₁ hbnd₁ hg hφ hg₁ hg₂ hφ₁ hφ₂,
    dblDtNPairing_eq_four_mul_isoDtNPairing hL hc_min hγ₂ hbnd₂ hg hφ hg₁ hg₂ hφ₁ hφ₂,
    hEq g φ hg hφ (vanishesFive_of_dbl hL hφ₁ hφ₂ hφ5)]

end DoubledBoxLift

/-! ## Capstone -/

/-- **AH75 capstone (reflection layer):** `C²` 2-face and 3-face even reflections with zero collar
on the reflected faces, compact reflected perturbation, corner-odd admissible data, the
corner-peaked witness, the linear-phase corner obstruction, and the exact `ℤ/2 × ℤ/2` invariance of
the shifted KSU pole, its logarithmic weight and `AH70`'s smoothed weight. -/
theorem multiface_corner_reflection_capstone :
    (∀ {L : ℝ} {γ : R3 → ℝ}, ContDiff ℝ 2 γ →
      (∀ (j : Fin 3) (x : R3), x j = -L / 2 → fderiv ℝ γ x (b3 j) = 0) →
      ContDiff ℝ 2 (cornerReflect L γ) ∧
      (∀ (j : Fin 3) (x : R3), cornerReflect L γ (reflNeg j L x) = cornerReflect L γ x) ∧
      (∀ x : R3, (∀ j, -L / 2 ≤ x j) → cornerReflect L γ x = γ x)) ∧
    (∀ {L δ : ℝ} {γ : R3 → ℝ}, HasMeasuredFacesCollar L δ γ →
      tsupport (fun x => cornerReflect L γ x - 1) ⊆ cornerSubCube L (L - δ)) ∧
    (∀ {L : ℝ} {γ : R3 → ℝ}, ContDiff ℝ 2 γ →
      (∀ x : R3, x 1 = -L / 2 → fderiv ℝ γ x (b3 1) = 0) →
      (∀ x : R3, x 2 = -L / 2 → fderiv ℝ γ x (b3 2) = 0) →
      ContDiff ℝ 2 (wedgeReflect L γ)) ∧
    (∀ (L : ℝ) (φ : R3 → ℝ), VanishesNegFaces3 L (cornerOdd L φ)) ∧
    (∀ {ω : R3}, (∀ (j : Fin 3) (L : ℝ) (x : R3), ⟪ω, x⟫ - ⟪ω, reflNeg j L x⟫ = 0) → ω = 0) ∧
    (∀ (a L : ℝ) (j : Fin 3), j ≠ 0 → ∀ x : R3,
      ksuWedgeLogWeight a L (reflNeg j L x) = ksuWedgeLogWeight a L x) ∧
    (∀ {a m : ℝ} (hm : 0 < m) (hma : m < a) (σ α L : ℝ) (j : Fin 3), j ≠ 0 → ∀ x : R3,
      ksuPhi hm hma σ α (reflNeg j L x + wedgeShift L) = ksuPhi hm hma σ α (x + wedgeShift L)) :=
  ⟨fun hγ hnd => ⟨contDiff_cornerReflect hγ hnd, fun j x => cornerReflect_reflNeg j _ _ x,
      fun _ hx => cornerReflect_of_mem hx⟩,
    fun hcol => tsupport_cornerReflect_sub_one_subset hcol,
    fun hγ h1 h2 => contDiff_wedgeReflect hγ h1 h2,
    vanishesNegFaces3_cornerOdd,
    fun h => corner_bounded_direction_eq_zero h,
    fun a L _ hj x => ksuWedgeLogWeight_reflNeg hj a L x,
    fun hm hma σ α L _ hj x => ksuPhi_reflNeg_add_wedgeShift hm hma σ α hj L x⟩

end MathlibExt.Analysis.Scattering.MultiFaceCornerReflectionCalderon3D
