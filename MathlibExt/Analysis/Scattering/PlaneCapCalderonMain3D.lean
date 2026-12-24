/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneCapCalderon3D

/-!
# Hidden plane + hidden spherical cap: 3D Calderón uniqueness (AH96, rung 3)

Frame. Fix `ρ > 0`, `r ≠ 0`, the pole `p = capPole ρ = (0, 0, ρ)` of the sphere `‖x‖ = ρ`, the
level `c = capPlaneLevel ρ r = ρ − r²/(2ρ)`, a side `L > 0`, and a shift `b₀` with `2L < |b₀|`.
Put `b = (b₀, L/2, c + L/2)` and `M z = planeCapMap p r b z = inversion p r (z + b)`. Then `M`
sends AH77's cube `Q_L = {|z_j| ≤ L/2}` onto the curvilinear box `Ω = M(Q_L)`, and

* the face `{z 1 = −L/2}` onto a piece of the plane `{x 1 = 0}`;
* the face `{z 2 = −L/2}` onto a cap of the sphere `{‖x‖ = ρ}`;
* the cube onto a region OUTSIDE the ball `‖x‖ < ρ` (the exterior case);
* the face `{z 0 = +L/2}` onto the measured surface `Σ = M({z 0 = L/2})`.

**Main theorem (`plane_cap_calderon_3D`).** Let `γ₁, γ₂ : ℝ³ → ℝ` be `C²` and positive, with on
the curved neighbourhood `N = M(ball 0 L)` of `Ω̄`:
* Neumann on the hidden plane: `∂₁ γ_j = 0` at points of `N` with `x 1 = 0`;
* **Robin on the hidden cap**: `∂_x γ_j (x) = −γ_j (x)` (i.e. `∂_r γ = −γ/ρ`) at points of `N`
  with `‖x‖ = ρ`;
* **background collar `γ_j(x) = r² / ‖x − p‖²`** (not `1`) on `M` of AH77's wedge collar
  (within `δ` of the four AH77 collar faces, on the side of the two hidden faces, inside `N`);
* equal variational (Dirichlet-principle) DtN pairings `capVarPair Ω (M ∂Q_L) γ_j g φ` for every
  `C²` datum `g` and every `C²` test `φ` vanishing on `M` of the five unmeasured cube faces.

Then `γ₁ = γ₂` on `M(Q_L)`, including on the hidden plane piece and the hidden cap.

The background `r²/‖x − p‖²` is what `γ = 1` becomes under the conductivity transport
`γ ↦ λ · γ ∘ K` (`λ = r²/‖· − p‖²`). A collar `γ = 1` instead would be vacuous: the collar reaches
the hidden cap along three edges, where `γ = 1` contradicts the Robin condition (see
`PlaneCapCalderonInterior3D`, which also gives the interior case).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D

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
open MathlibExt.Analysis.Scattering.KenigSaloHybridSingleFaceNoCollar3D
open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D
open MathlibExt.Analysis.Scattering.PlaneCapCalderon3D

/-! ## Section 1: coordinates, the shift and the cube -/

private lemma single_eq_b3 (j : Fin 3) : (EuclideanSpace.single j (1 : ℝ) : E3) = b3 j := by
  simp [b3, EuclideanSpace.basisFun_apply]

private lemma inner_b3_apply' (j : Fin 3) (x : E3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

theorem mem_closedBox3_iff' {L : ℝ} {x : E3} :
    x ∈ closedBox3 L ↔ ∀ j : Fin 3, -L / 2 ≤ x j ∧ x j ≤ L / 2 := by
  unfold closedBox3
  constructor
  · rintro ⟨c, hc, rfl⟩ j
    have h1 := hc j (Set.mem_univ j)
    have h2 : boxCoordEquiv b3 c j = c j := by
      have hi := boxCoordEquiv_inner b3 c j
      rwa [inner_b3_apply'] at hi
    rwa [h2]
  · intro hx
    refine ⟨fun j => x j, fun j _ => hx j, ?_⟩
    ext j
    have hi := boxCoordEquiv_inner b3 (fun i => x i) j
    rwa [inner_b3_apply'] at hi

theorem mem_boxSetND_iff' {L : ℝ} {x : E3} :
    x ∈ boxSetND b3 L ↔ ∀ j : Fin 3, -L / 2 < x j ∧ x j ≤ L / 2 := by
  constructor
  · intro hx j
    have hj := hx j
    rwa [inner_b3_apply'] at hj
  · intro hx j
    rw [inner_b3_apply']
    exact hx j

private lemma abs_apply_le_norm (x : E3) (j : Fin 3) : |x j| ≤ ‖x‖ := by
  have := PiLp.norm_apply_le x j
  simpa [Real.norm_eq_abs] using this

private lemma norm_lt_of_abs_lt {a : ℝ} {x : E3} (hx : ∀ j, |x j| < a) :
    ‖x‖ ^ 2 < 3 * a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have h : ∀ j, x j ^ 2 < a ^ 2 := fun j => by
    rw [← sq_abs]; exact pow_lt_pow_left₀ (hx j) (abs_nonneg _) (by norm_num)
  linarith [h 0, h 1, h 2]

/-- The shift `b = (b₀, L/2, c + L/2)`. -/
def capShift (ρ r L b₀ : ℝ) : E3 := mkR3 b₀ (L / 2) (capPlaneLevel ρ r + L / 2)

theorem norm_capPole_sub_capShift_gt {ρ r L b₀ : ℝ} (hb : 2 * L < |b₀|) :
    2 * L < ‖capPole ρ - capShift ρ r L b₀‖ := by
  have h := abs_apply_le_norm (capPole ρ - capShift ρ r L b₀) 0
  have h0 : (capPole ρ - capShift ρ r L b₀) 0 = -b₀ := by
    simp [capShift, capPole, mkR3_apply_0]
  rw [h0, abs_neg] at h
  linarith

/-! ## Section 2: the plateau cut-off `ψ` -/

/-- 1D plateau: `1` on `|t| ≤ L/2 + L/40`, `0` for `|t| ≥ L/2 + L/20`. -/
def plateau {L : ℝ} (hL : 0 < L) : ContDiffBump (0 : ℝ) :=
  ⟨L / 2 + L / 40, L / 2 + L / 20, by positivity, by linarith⟩

/-- Product cut-off `ψ z = a(z 0) a(z 1) a(z 2)`. -/
def capCutoff {L : ℝ} (hL : 0 < L) (z : E3) : ℝ :=
  plateau hL (z 0) * plateau hL (z 1) * plateau hL (z 2)

private lemma plateau_eq_one {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : |t| ≤ L / 2 + L / 40) :
    plateau hL t = 1 :=
  (plateau hL).one_of_mem_closedBall (by rw [mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

private lemma abs_lt_of_plateau_ne_zero {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : plateau hL t ≠ 0) :
    |t| < L / 2 + L / 20 := by
  have : t ∈ Function.support (plateau hL) := ht
  rw [(plateau hL).support_eq, mem_ball, Real.dist_eq, sub_zero] at this
  exact this

theorem contDiff_capCutoff {L : ℝ} (hL : 0 < L) : ContDiff ℝ 2 (capCutoff hL) := by
  have hc : ∀ j : Fin 3, ContDiff ℝ 2 (fun z : E3 => plateau hL (z j)) := fun j =>
    (plateau hL).contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact ((hc 0).mul (hc 1)).mul (hc 2)

theorem capCutoff_eq_one {L : ℝ} (hL : 0 < L) {z : E3} (hz : ∀ j, |z j| ≤ L / 2 + L / 40) :
    capCutoff hL z = 1 := by
  simp [capCutoff, plateau_eq_one hL (hz 0), plateau_eq_one hL (hz 1), plateau_eq_one hL (hz 2)]

theorem capCutoff_eq_one_of_mem_closedBox3 {L : ℝ} (hL : 0 < L) {z : E3}
    (hz : z ∈ closedBox3 L) : capCutoff hL z = 1 := by
  refine capCutoff_eq_one hL fun j => ?_
  have h := mem_closedBox3_iff'.mp hz j
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

theorem norm_lt_of_capCutoff_ne_zero {L : ℝ} (hL : 0 < L) {z : E3} (hz : capCutoff hL z ≠ 0) :
    ‖z‖ < L := by
  unfold capCutoff at hz
  have h0 : plateau hL (z 0) ≠ 0 := fun h => hz (by rw [h]; ring)
  have h1 : plateau hL (z 1) ≠ 0 := fun h => hz (by rw [h]; ring)
  have h2 : plateau hL (z 2) ≠ 0 := fun h => hz (by rw [h]; ring)
  have hall : ∀ j, |z j| < L / 2 + L / 20 := by
    intro j; fin_cases j
    · exact abs_lt_of_plateau_ne_zero hL h0
    · exact abs_lt_of_plateau_ne_zero hL h1
    · exact abs_lt_of_plateau_ne_zero hL h2
  have hsq := norm_lt_of_abs_lt hall
  have hsq' : ‖z‖ ^ 2 < L ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hL.le hsq'

theorem capCutoff_mem_Icc {L : ℝ} (hL : 0 < L) (z : E3) :
    0 ≤ capCutoff hL z ∧ capCutoff hL z ≤ 1 := by
  unfold capCutoff
  have a0 := (plateau hL).nonneg (x := z 0)
  have a1 := (plateau hL).nonneg (x := z 1)
  have a2 := (plateau hL).nonneg (x := z 2)
  have b0 := (plateau hL).le_one (x := z 0)
  have b1 := (plateau hL).le_one (x := z 1)
  have b2 := (plateau hL).le_one (x := z 2)
  refine ⟨by positivity, ?_⟩
  have := mul_le_mul (mul_le_mul b0 b1 a1 zero_le_one) b2 a2 (by norm_num)
  simpa using this

/-- A derivative vanishes in a direction along which the function is locally constant. -/
theorem fderiv_apply_eq_zero_of_line_const {f : E3 → ℝ} {z : E3}
    (hf : DifferentiableAt ℝ f z) (v : E3)
    (hc : ∀ᶠ t in 𝓝 (0 : ℝ), f (z + t • v) = f z) : fderiv ℝ f z v = 0 := by
  have hl : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have h1 : HasDerivAt (fun t : ℝ => f (z + t • v)) (fderiv ℝ f z v) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f z) (z + (0 : ℝ) • v) := by
      simpa using hf.hasFDerivAt
    exact hf'.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun t : ℝ => f (z + t • v)) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (f z)).congr_of_eventuallyEq hc
  exact h1.unique h2

/-- `ψ` is constant in the `z j` direction near a hidden face `{z j = −L/2}`. -/
theorem fderiv_capCutoff_face {L : ℝ} (hL : 0 < L) {z : E3} {j : Fin 3} (hj : j ≠ 0)
    (hz : z j = -L / 2) : fderiv ℝ (capCutoff hL) z (b3 j) = 0 := by
  refine fderiv_apply_eq_zero_of_line_const ((contDiff_capCutoff hL).differentiable
    (by norm_num) z) _ ?_
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < L / 40 := by
    have : Set.Ioo (-(L / 40)) (L / 40) ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by positivity)
    filter_upwards [this] with t ht
    exact abs_lt.mpr ht
  filter_upwards [hev] with t ht
  have hp : ∀ s : ℝ, |s| < L / 40 → plateau hL (-L / 2 + s) = 1 := fun s hs => by
    refine plateau_eq_one hL ?_
    rw [abs_le]; constructor <;> linarith [abs_lt.mp hs]
  have h0 : plateau hL (-L / 2) = 1 := by simpa using hp 0 (by rw [abs_zero]; positivity)
  unfold capCutoff
  fin_cases j
  · exact absurd rfl hj
  · have hz' : z 1 = -L / 2 := hz
    simp only [Fin.mk_one, Fin.isValue, EuclideanSpace.basisFun_apply, PiLp.add_apply,
      PiLp.smul_apply, ne_eq, zero_ne_one, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul,
      mul_zero, add_zero, PiLp.single_eq_same, mul_one, Fin.reduceEq, mul_eq_mul_right_iff,
      mul_eq_mul_left_iff]
    left; left; rw [hz', hp t ht, h0]
  · have hz' : z 2 = -L / 2 := hz
    simp only [Fin.reduceFinMk, EuclideanSpace.basisFun_apply, Fin.isValue, PiLp.add_apply,
      PiLp.smul_apply, ne_eq, Fin.reduceEq, not_false_eq_true, PiLp.single_eq_of_ne, smul_eq_mul,
      mul_zero, add_zero, PiLp.single_eq_same, mul_one, mul_eq_mul_left_iff, mul_eq_zero]
    left; rw [hz', hp t ht, h0]

/-! ## Section 3: the transformed conductivity and its cut-off version -/

theorem contDiffAt_planeCapCond {p : E3} {r : ℝ} {b z : E3} (hz : z ≠ p - b) {γ : E3 → ℝ}
    (hγ : ContDiff ℝ 2 γ) : ContDiffAt ℝ 2 (planeCapCond p r b γ) z := by
  have hne : z + b ≠ p := fun h => hz (by rw [← h]; abel)
  have hy : z + b - p ≠ 0 := sub_ne_zero.mpr hne
  have hfac : ContDiffAt ℝ 2 (fun w : E3 => invFactor p r (w + b)) z := by
    have he : (fun w : E3 => invFactor p r (w + b)) =
        fun w => r ^ 2 * (‖w + b - p‖ ^ 2)⁻¹ := by
      funext w; unfold invFactor; rw [dist_eq_norm, div_pow, div_eq_mul_inv]
    rw [he]
    refine contDiffAt_const.mul (ContDiffAt.inv ?_ (by positivity))
    exact (contDiff_norm_sq ℝ).contDiffAt.comp z
      ((contDiffAt_id.add contDiffAt_const).sub contDiffAt_const)
  have hK : ContDiffAt ℝ 2 (planeCapMap p r b) z := contDiffAt_planeCapMap hz
  exact hfac.mul (hγ.contDiffAt.comp z hK)

/-- The conductivity fed to AH77: `γ̂ = 1 + ψ (λ · γ ∘ M − 1)`. -/
def capHatCond {L : ℝ} (hL : 0 < L) (p : E3) (r : ℝ) (b : E3) (γ : E3 → ℝ) (z : E3) : ℝ :=
  1 + capCutoff hL z * (planeCapCond p r b γ z - 1)

theorem capHatCond_eq_of_mem_closedBox3 {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} {b : E3}
    {γ : E3 → ℝ} {z : E3} (hz : z ∈ closedBox3 L) :
    capHatCond hL p r b γ z = planeCapCond p r b γ z := by
  rw [capHatCond, capCutoff_eq_one_of_mem_closedBox3 hL hz]; ring

theorem capHatCond_eq_one_of_cutoff_zero {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} {b : E3}
    {γ : E3 → ℝ} {z : E3} (hz : capCutoff hL z = 0) : capHatCond hL p r b γ z = 1 := by
  rw [capHatCond, hz]; ring

private lemma capCutoff_zero_near_pole {L : ℝ} (hL : 0 < L) {a : E3} (ha : 2 * L < ‖a‖) :
    ∀ y ∈ ball a L, capCutoff hL y = 0 := by
  intro y hy
  by_contra h
  have h1 := norm_lt_of_capCutoff_ne_zero hL h
  have h2 : ‖y - a‖ < L := by rw [← dist_eq_norm]; exact hy
  have := norm_sub_norm_le a y
  rw [norm_sub_rev] at h2
  linarith

theorem contDiff_capHatCond {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} {b : E3}
    (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) :
    ContDiff ℝ 2 (capHatCond hL p r b γ) := by
  have hm := contDiff_mul_of_eq_zero_near (a := p - b) (ε := L) hL (contDiff_capCutoff hL)
    (capCutoff_zero_near_pole hL hpb)
    (h := fun z => planeCapCond p r b γ z - 1)
    (fun y hy => (contDiffAt_planeCapCond hy hγ).sub contDiffAt_const)
  exact contDiff_const.add hm

/-- On the closed ball the transformed conductivity is bounded between two positive numbers. -/
theorem exists_bounds_planeCapCond {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} (hr : r ≠ 0) {b : E3}
    (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) (hpos : ∀ x, 0 < γ x) :
    ∃ m M : ℝ, 0 < m ∧ ∀ z ∈ closedBall (0 : E3) L,
      m ≤ planeCapCond p r b γ z ∧ planeCapCond p r b γ z ≤ M := by
  have hne : ∀ z ∈ closedBall (0 : E3) L, z ≠ p - b := by
    intro z hz h
    rw [h, mem_closedBall_zero_iff] at hz; linarith
  have hcont : ContinuousOn (planeCapCond p r b γ) (closedBall (0 : E3) L) := fun z hz =>
    (contDiffAt_planeCapCond (hne z hz) hγ).continuousAt.continuousWithinAt
  have hK : IsCompact (closedBall (0 : E3) L) := isCompact_closedBall _ _
  have hnemp : (closedBall (0 : E3) L).Nonempty := ⟨0, mem_closedBall_self hL.le⟩
  obtain ⟨z₁, hz₁, hmin⟩ := hK.exists_isMinOn hnemp hcont
  obtain ⟨z₂, hz₂, hmax⟩ := hK.exists_isMaxOn hnemp hcont
  have hposz : 0 < planeCapCond p r b γ z₁ := by
    have hb : z₁ + b ≠ p := fun h => hne z₁ hz₁ (by rw [← h]; abel)
    exact mul_pos (invFactor_pos hr hb) (hpos _)
  exact ⟨_, _, hposz, fun z hz => ⟨hmin hz, hmax hz⟩⟩

theorem capHatCond_bounds {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} {b : E3} {γ : E3 → ℝ}
    {m M : ℝ} (hb : ∀ z ∈ closedBall (0 : E3) L,
      m ≤ planeCapCond p r b γ z ∧ planeCapCond p r b γ z ≤ M) (z : E3) :
    min 1 m ≤ capHatCond hL p r b γ z ∧ capHatCond hL p r b γ z ≤ max 1 M := by
  by_cases h0 : capCutoff hL z = 0
  · rw [capHatCond_eq_one_of_cutoff_zero hL h0]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  · have hz : z ∈ closedBall (0 : E3) L :=
      mem_closedBall_zero_iff.mpr (norm_lt_of_capCutoff_ne_zero hL h0).le
    obtain ⟨hm, hM⟩ := hb z hz
    obtain ⟨hψ0, hψ1⟩ := capCutoff_mem_Icc hL z
    set ψ := capCutoff hL z
    set G := planeCapCond p r b γ z
    have he : capHatCond hL p r b γ z = (1 - ψ) * 1 + ψ * G := by
      simp only [capHatCond, ψ, G]; ring
    rw [he]
    have hmin1 := min_le_left 1 m
    have hmin2 := min_le_right 1 m
    have hmax1 := le_max_left 1 M
    have hmax2 := le_max_right 1 M
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (show min 1 m ≤ G by linarith) hψ0,
      mul_le_mul_of_nonneg_left (show G ≤ max 1 M by linarith) hψ0]

/-! ## Section 4: the hidden-face conditions of `γ̂` -/

/-- `∂_{z j} γ̂ = 0` on the hidden face `{z j = −L/2}`, from `∂_{z j} (λ γ ∘ M) = 0` there on the
ball. -/
theorem fderiv_capHatCond_face {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} {b : E3}
    (hpb : 2 * L < ‖p - b‖) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ) {j : Fin 3} (hj : j ≠ 0)
    (hface : ∀ z ∈ ball (0 : E3) L, z j = -L / 2 →
      fderiv ℝ (planeCapCond p r b γ) z (b3 j) = 0)
    {z : E3} (hz : z j = -L / 2) : fderiv ℝ (capHatCond hL p r b γ) z (b3 j) = 0 := by
  by_cases hzp : z = p - b
  · -- γ̂ = 1 near the pole's preimage
    have hev : capHatCond hL p r b γ =ᶠ[𝓝 z] fun _ => (1 : ℝ) := by
      have hb := isOpen_ball.mem_nhds (mem_ball_self hL : z ∈ ball z L)
      filter_upwards [hb] with w hw
      rw [hzp] at hw
      exact capHatCond_eq_one_of_cutoff_zero hL (capCutoff_zero_near_pole hL hpb w hw)
    rw [hev.fderiv_eq]; simp
  · have hψ : HasFDerivAt (capCutoff hL) (fderiv ℝ (capCutoff hL) z) z :=
      ((contDiff_capCutoff hL).differentiable (by norm_num) z).hasFDerivAt
    have hΓ : HasFDerivAt (fun w => planeCapCond p r b γ w - 1)
        (fderiv ℝ (planeCapCond p r b γ) z) z :=
      (((contDiffAt_planeCapCond hzp hγ).differentiableAt (by norm_num)).hasFDerivAt).sub_const 1
    have hprod := (hψ.mul hΓ).const_add (1 : ℝ)
    have heq : capHatCond hL p r b γ =
        fun x => 1 + (capCutoff hL * fun w => planeCapCond p r b γ w - 1) x := rfl
    rw [heq, hprod.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    rw [fderiv_capCutoff_face hL hj hz, mul_zero, add_zero]
    by_cases h0 : capCutoff hL z = 0
    · rw [h0, zero_mul]
    · rw [hface z (mem_ball_zero_iff.mpr (norm_lt_of_capCutoff_ne_zero hL h0)) hz, mul_zero]

/-- The wedge collar of `γ̂`, from the collar of `λ · γ ∘ M` on the ball. -/
theorem hasWedgeCollar_capHatCond {L δ : ℝ} (hL : 0 < L) {p : E3} {r : ℝ} {b : E3}
    {γ : E3 → ℝ}
    (hcol : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) → planeCapCond p r b γ z = 1) :
    HasWedgeCollar L δ (capHatCond hL p r b γ) := by
  intro z h1 h2 hc
  by_cases h0 : capCutoff hL z = 0
  · exact capHatCond_eq_one_of_cutoff_zero hL h0
  · rw [capHatCond, hcol z (mem_ball_zero_iff.mpr (norm_lt_of_capCutoff_ne_zero hL h0)) h1 h2 hc]
    ring

/-! ## Section 5: pulling cube data back to the physical frame -/

/-- Cut-off radius around the pole: `M(ball 0 L)` stays this far from `p`. -/
def poleRadius (p : E3) (r L : ℝ) (b : E3) : ℝ := r ^ 2 / (2 * (L + ‖p - b‖))

theorem poleRadius_pos {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) (b : E3) :
    0 < poleRadius p r L b := by
  unfold poleRadius; have : 0 < r ^ 2 := by positivity
  positivity

theorem poleRadius_le_dist {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) {b : E3}
    (hpb : L < ‖p - b‖) {z : E3} (hz : z ∈ ball (0 : E3) L) :
    poleRadius p r L b ≤ dist (planeCapMap p r b z) p := by
  have hzb' : ‖z‖ < L := mem_ball_zero_iff.mp hz
  have hne : z + b ≠ p := by
    intro h
    have : z = p - b := by rw [← h]; abel
    rw [this] at hzb'; linarith
  have hd : 0 < dist (z + b) p := dist_pos.mpr hne
  have hdle : dist (z + b) p < L + ‖p - b‖ := by
    rw [dist_eq_norm]
    calc ‖z + b - p‖ = ‖z - (p - b)‖ := by congr 1; abel
      _ ≤ ‖z‖ + ‖p - b‖ := norm_sub_le _ _
      _ < L + ‖p - b‖ := by linarith
  rw [planeCapMap, dist_inversion_center, poleRadius]
  rw [div_le_div_iff₀ (by positivity) hd]
  have hr2 : 0 < r ^ 2 := by positivity
  nlinarith

/-- The pole bump: `1` near `p`, `0` at distance `≥ poleRadius`. -/
def poleBump (p : E3) {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) (b : E3) : ContDiffBump p :=
  ⟨poleRadius p r L b / 2, poleRadius p r L b, by
    have := poleRadius_pos (p := p) hr hL b; positivity, by
    have := poleRadius_pos (p := p) hr hL b; linarith⟩

/-- Physical datum from a cube datum: `pull H = (1 − bump) · H ∘ M⁻¹`. -/
def capPull (p : E3) {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) (b : E3) (H : E3 → ℝ) (x : E3) : ℝ :=
  (1 - poleBump p hr hL b x) * H (planeCapMapInv p r b x)

theorem contDiff_capPull {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) (b : E3) {H : E3 → ℝ}
    (hH : ContDiff ℝ 2 H) : ContDiff ℝ 2 (capPull p hr hL b H) := by
  have hpos := poleRadius_pos (p := p) hr hL b
  refine contDiff_mul_of_eq_zero_near (a := p) (ε := poleRadius p r L b / 2) (by positivity)
    (contDiff_const.sub (poleBump p hr hL b).contDiff) (fun y hy => ?_) (fun y hy => ?_)
  · rw [(poleBump p hr hL b).one_of_mem_closedBall (ball_subset_closedBall hy), sub_self]
  · exact hH.contDiffAt.comp y (contDiffAt_planeCapMapInv hy)

theorem capPull_planeCapMap {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) {b : E3}
    (hpb : L < ‖p - b‖) (H : E3 → ℝ) {z : E3} (hz : z ∈ ball (0 : E3) L) :
    capPull p hr hL b H (planeCapMap p r b z) = H z := by
  have hf0 : poleBump p hr hL b (planeCapMap p r b z) = 0 :=
    (poleBump p hr hL b).zero_of_le_dist (poleRadius_le_dist hr hL hpb hz)
  simp [capPull, hf0, planeCapMapInv_planeCapMap hr]

theorem capPull_add {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) (b : E3) (H K : E3 → ℝ) :
    capPull p hr hL b (H + K) = capPull p hr hL b H + capPull p hr hL b K := by
  funext x; simp only [capPull, Pi.add_apply]; ring

theorem capPull_sub {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) (b : E3) (H K : E3 → ℝ) :
    capPull p hr hL b (H - K) = capPull p hr hL b H - capPull p hr hL b K := by
  funext x; simp only [capPull, Pi.sub_apply]; ring

/-! ## Section 6: the five unmeasured faces and the data transport -/

/-- The five unmeasured faces of the cube (all but `{z 0 = +L/2}`), as a point set. -/
def fiveFaces (L : ℝ) : Set E3 :=
  {z | ∃ y : Fin 2 → ℝ, (∀ i : Fin 2, y i ∈ Set.Icc (-L / 2) (L / 2)) ∧
    (z = boxPoint e3 0 (-L / 2) y ∨ z = boxPoint e3 1 (L / 2) y ∨
      z = boxPoint e3 1 (-L / 2) y ∨ z = boxPoint e3 2 (L / 2) y ∨
      z = boxPoint e3 2 (-L / 2) y)}

theorem vanishesFive_of_forall {L : ℝ} {φ : E3 → ℝ} (h : ∀ z ∈ fiveFaces L, φ z = 0) :
    VanishesFiveUnmeasuredFaces3D L φ :=
  ⟨fun y hy => h _ ⟨y, hy, Or.inl rfl⟩,
    fun y hy => ⟨h _ ⟨y, hy, Or.inr (Or.inl rfl)⟩, h _ ⟨y, hy, Or.inr (Or.inr (Or.inl rfl))⟩⟩,
    fun y hy => ⟨h _ ⟨y, hy, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩,
      h _ ⟨y, hy, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩⟩⟩

theorem forall_of_vanishesFive {L : ℝ} {φ : E3 → ℝ} (h : VanishesFiveUnmeasuredFaces3D L φ) :
    ∀ z ∈ fiveFaces L, φ z = 0 := by
  rintro z ⟨y, hy, rfl | rfl | rfl | rfl | rfl⟩
  · exact h.1 y hy
  · exact (h.2.1 y hy).1
  · exact (h.2.1 y hy).2
  · exact (h.2.2 y hy).1
  · exact (h.2.2 y hy).2

/-- `cubeVarQuad` only sees the conductivity on the open cube. -/
theorem cubeVarQuad_congr {L : ℝ} {γ γ' : E3 → ℝ} (h : ∀ z ∈ boxSetND b3 L, γ z = γ' z)
    (H : E3 → ℝ) : cubeVarQuad L γ H = cubeVarQuad L γ' H := by
  unfold cubeVarQuad
  simp_rw [anisoWeakBilin_isoMat3_eq]
  congr 1
  ext E
  simp only [Set.mem_ofPred_eq]
  constructor <;> rintro ⟨e, he, hb, rfl⟩ <;> refine ⟨e, he, hb, ?_⟩ <;>
    refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun z hz => ?_ <;>
    simp only [h z hz]

/-- The curvilinear box, its boundary set and its measured surface. -/
def capDomain (p : E3) (r : ℝ) (b : E3) (L : ℝ) : Set E3 := planeCapMap p r b '' boxSetND b3 L
def capBoundary (p : E3) (r : ℝ) (b : E3) (L : ℝ) : Set E3 := planeCapMap p r b '' cubeFaces L
def capUnmeasured (p : E3) (r : ℝ) (b : E3) (L : ℝ) : Set E3 :=
  planeCapMap p r b '' fiveFaces L

private lemma abs_boxPoint_le {L s : ℝ} (hs : |s| ≤ L / 2) {y : Fin 2 → ℝ}
    (hy : ∀ i, |y i| ≤ L / 2) (j k : Fin 3) : |boxPoint e3 j s y k| ≤ L / 2 := by
  by_cases hk : k = j
  · subst hk
    rw [show boxPoint e3 k s y = boxPoint b3 k s y from rfl, boxPoint_apply_self]; exact hs
  · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
    rw [show boxPoint e3 j s y = boxPoint b3 j s y from rfl, boxPoint_apply_succAbove']
    exact hy i

private lemma norm_lt_of_abs_le' {L : ℝ} (hL : 0 < L) {x : E3} (hx : ∀ j, |x j| ≤ L / 2) :
    ‖x‖ < L := by
  have hsq : ‖x‖ ^ 2 < L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h : ∀ j, x j ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
    nlinarith [h 0, h 1, h 2]
  exact lt_of_pow_lt_pow_left₀ 2 hL.le hsq

private lemma fiveFaces_subset_ball {L : ℝ} (hL : 0 < L) : fiveFaces L ⊆ ball (0 : E3) L := by
  rintro z ⟨y, hy, hz⟩
  have hyabs : ∀ i, |y i| ≤ L / 2 := fun i => abs_le.mpr ⟨by linarith [(hy i).1], (hy i).2⟩
  have hpos : |L / 2| ≤ L / 2 := (abs_of_pos (half_pos hL)).le
  have hneg : |-L / 2| ≤ L / 2 := by rw [neg_div, abs_neg]; exact hpos
  refine mem_ball_zero_iff.mpr (norm_lt_of_abs_le' hL fun k => ?_)
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact abs_boxPoint_le hneg hyabs _ k
  · exact abs_boxPoint_le hpos hyabs _ k
  · exact abs_boxPoint_le hneg hyabs _ k
  · exact abs_boxPoint_le hpos hyabs _ k
  · exact abs_boxPoint_le hneg hyabs _ k

/-- Transport of AH77's single-face data hypothesis from the physical variational data. -/
theorem hasEqualWeakH1SingleFaceDtN_capHatCond {L : ℝ} (hL : 0 < L) {p : E3} {r : ℝ}
    (hr : r ≠ 0) {b : E3} (hpb : 2 * L < ‖p - b‖) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hbnd₁ : ∀ z, c_min ≤ capHatCond hL p r b γ₁ z ∧ capHatCond hL p r b γ₁ z ≤ C_max)
    (hbnd₂ : ∀ z, c_min ≤ capHatCond hL p r b γ₂ z ∧ capHatCond hL p r b γ₂ z ≤ C_max)
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capUnmeasured p r b L, φ x = 0) →
      capVarPair (capDomain p r b L) (capBoundary p r b L) γ₁ g φ =
        capVarPair (capDomain p r b L) (capBoundary p r b L) γ₂ g φ) :
    HasEqualWeakH1SingleFaceDtN hL hc_min (contDiff_capHatCond hL hpb hγ₁).continuous
      (contDiff_capHatCond hL hpb hγ₂).continuous hbnd₁ hbnd₂ := by
  have hpb1 : L < ‖p - b‖ := by linarith
  intro G Φ hG hΦ hvan
  rw [weakAnisoDtNPairing_eq_cubeVarPair hL hc_min (contDiff_capHatCond hL hpb hγ₁).continuous
      hbnd₁ hG hΦ,
    weakAnisoDtNPairing_eq_cubeVarPair hL hc_min (contDiff_capHatCond hL hpb hγ₂).continuous
      hbnd₂ hG hΦ]
  have hcube : ∀ (γ : E3 → ℝ), ContDiff ℝ 2 γ → ∀ H : E3 → ℝ, ContDiff ℝ 2 H →
      cubeVarQuad L (capHatCond hL p r b γ) H =
        capVarQuad (capDomain p r b L) (capBoundary p r b L) γ (capPull p hr hL b H) := by
    intro γ _ H hH
    rw [cubeVarQuad_congr (γ' := planeCapCond p r b γ) (fun z hz =>
      capHatCond_eq_of_mem_closedBox3 hL (boxSetND_subset_closedBox3 L hz)) H]
    exact cubeVarQuad_eq_capVarQuad hr hL hpb γ (contDiff_capPull hr hL b hH)
      (fun z hz => (capPull_planeCapMap hr hL hpb1 H hz).symm)
  have hφ0 : ∀ x ∈ capUnmeasured p r b L, capPull p hr hL b Φ x = 0 := by
    rintro x ⟨z, hz, rfl⟩
    rw [capPull_planeCapMap hr hL hpb1 Φ (fiveFaces_subset_ball hL hz)]
    exact forall_of_vanishesFive hvan z hz
  have hd := hdata (capPull p hr hL b G) (capPull p hr hL b Φ) (contDiff_capPull hr hL b hG)
    (contDiff_capPull hr hL b hΦ) hφ0
  unfold capVarPair at hd
  rw [hcube γ₁ hγ₁ (G + Φ) (hG.add hΦ), hcube γ₁ hγ₁ (G - Φ) (hG.sub hΦ),
    hcube γ₂ hγ₂ (G + Φ) (hG.add hΦ), hcube γ₂ hγ₂ (G - Φ) (hG.sub hΦ), capPull_add, capPull_sub]
  exact hd

/-! ## Section 7: the physical hypotheses in the cube frame -/

section Physical

variable {ρ r L b₀ : ℝ}

/-- Shorthand: the map, with the pole of the sphere and the shift fixed. -/
abbrev capMap (ρ r L b₀ : ℝ) : E3 → E3 := planeCapMap (capPole ρ) r (capShift ρ r L b₀)

/-- The curved neighbourhood `N = M(ball 0 L)` of `Ω̄` on which the hypotheses are made. -/
def capNbhd (ρ r L b₀ : ℝ) : Set E3 := capMap ρ r L b₀ '' ball (0 : E3) L

private lemma shift_ne_pole (hb : 2 * L < |b₀|) {z : E3} (hz : z ∈ ball (0 : E3) L) :
    z + capShift ρ r L b₀ ≠ capPole ρ := by
  intro h
  have hpb := norm_capPole_sub_capShift_gt (ρ := ρ) (r := r) hb
  have hz' : ‖z‖ < L := mem_ball_zero_iff.mp hz
  have : z = capPole ρ - capShift ρ r L b₀ := by rw [← h]; abel
  rw [this] at hz'
  have : 0 < L := by
    have := norm_nonneg (capPole ρ - capShift ρ r L b₀); linarith
  linarith

private lemma fderiv_planeCapCond_eq (p : E3) (r : ℝ) (b : E3) (γ : E3 → ℝ) (z v : E3) :
    fderiv ℝ (planeCapCond p r b γ) z v = fderiv ℝ (invCond p r γ) (z + b) v := by
  have : planeCapCond p r b γ = fun w => invCond p r γ (w + b) := rfl
  rw [this, fderiv_comp_add_right]

/-- Neumann on the hidden plane `⇒` `∂_{z 1} (λ γ ∘ M) = 0` on the face `{z 1 = −L/2}`. -/
theorem planeCapCond_face_one (hb : 2 * L < |b₀|) {γ : E3 → ℝ} (hγ : ContDiff ℝ 2 γ)
    (hplane : ∀ x ∈ capNbhd ρ r L b₀, x 1 = 0 → fderiv ℝ γ x (EuclideanSpace.single 1 1) = 0) :
    ∀ z ∈ ball (0 : E3) L, z 1 = -L / 2 →
      fderiv ℝ (planeCapCond (capPole ρ) r (capShift ρ r L b₀) γ) z (b3 1) = 0 := by
  intro z hz hz1
  rw [← single_eq_b3, fderiv_planeCapCond_eq]
  have hy1 : (z + capShift ρ r L b₀) 1 = 0 := by
    simp [capShift, mkR3_apply_1, hz1]; ring
  refine fderiv_invCond_plane hy1 (shift_ne_pole hb hz)
    (hγ.differentiable (by norm_num) _) (hplane _ ⟨z, hz, rfl⟩ ?_)
  exact inversion_capPole_coord_one_eq_zero hy1

/-- Robin on the hidden cap `⇒` `∂_{z 2} (λ γ ∘ M) = 0` on the face `{z 2 = −L/2}`. -/
theorem planeCapCond_face_two (hρ : 0 < ρ) (hr : r ≠ 0) (hb : 2 * L < |b₀|) {γ : E3 → ℝ}
    (hγ : ContDiff ℝ 2 γ)
    (hrobin : ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = ρ → fderiv ℝ γ x x = -γ x) :
    ∀ z ∈ ball (0 : E3) L, z 2 = -L / 2 →
      fderiv ℝ (planeCapCond (capPole ρ) r (capShift ρ r L b₀) γ) z (b3 2) = 0 := by
  intro z hz hz2
  rw [← single_eq_b3, fderiv_planeCapCond_eq]
  have hy2 : (z + capShift ρ r L b₀) 2 = capPlaneLevel ρ r := by
    simp [capShift, mkR3_apply_2, hz2]; ring
  have hne := shift_ne_pole (ρ := ρ) (r := r) hb hz
  refine fderiv_invCond_cap hρ hy2 hne (hγ.differentiable (by norm_num) _)
    (hrobin _ ⟨z, hz, rfl⟩ (norm_inversion_of_plane hρ hr hy2 hne))

/-- The background collar `γ = r²/‖x − p‖²` `⇒` `λ γ ∘ M = 1`. -/
theorem planeCapCond_eq_one (hr : r ≠ 0) (hb : 2 * L < |b₀|) {γ : E3 → ℝ} {z : E3}
    (hz : z ∈ ball (0 : E3) L)
    (hcol : γ (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z)) :
    planeCapCond (capPole ρ) r (capShift ρ r L b₀) γ z = 1 := by
  unfold planeCapCond invCond
  rw [show inversion (capPole ρ) r (z + capShift ρ r L b₀) = capMap ρ r L b₀ z from rfl, hcol]
  exact invFactor_mul_invFactor_inversion hr (shift_ne_pole hb hz)

end Physical

/-! ## Section 8: the main theorem -/

/-- **Hidden plane + hidden spherical cap 3D Calderón uniqueness (exterior case, background
collar).** Frame: `p = capPole ρ = (0,0,ρ)`, `M = capMap ρ r L b₀ = inversion p r (· + b)` with
`b = (b₀, L/2, ρ − r²/(2ρ) + L/2)` and `2L < |b₀|`; `Ω = M(Q_L)` is a curvilinear box OUTSIDE the
ball `‖x‖ < ρ` whose boundary contains the hidden plane piece `M({z 1 = −L/2}) ⊂ {x 1 = 0}` and the
hidden cap `M({z 2 = −L/2}) ⊂ {‖x‖ = ρ}`; the data are taken on `M({z 0 = L/2})` only.

Hypotheses on the two `C²`, positive conductivities `γ_j : ℝ³ → ℝ`, on `N = M(ball 0 L)`:
* `hplane`: `∂₁ γ_j = 0` on the hidden plane `{x 1 = 0}`;
* `hrobin`: the **Robin condition** `∂_x γ_j(x) = −γ_j(x)`, i.e. `∂_r γ_j = −γ_j/ρ`, on the
  hidden sphere `{‖x‖ = ρ}`;
* `hcol`: the **background collar `γ_j(x) = r²/‖x − p‖²`** (stated as `invFactor p r x`) on `M` of
  AH77's wedge collar `{z ∈ ball 0 L | z 1, z 2 ≥ −L/2, and |z 0| ≥ L/2 − δ or z 1 ≥ L/2 − δ or
  z 2 ≥ L/2 − δ}`;
* `hdata`: equal variational (Dirichlet-principle) DtN pairings on `Ω`, for every `C²` datum `g`
  and every `C²` test `φ` vanishing on `M` of the five unmeasured faces.

Conclusion: `γ₁ = γ₂` on `M(Q̄_L)`, hidden plane piece and hidden cap included. -/
theorem plane_cap_calderon_3D {ρ r L δ b₀ : ℝ} (hρ : 0 < ρ) (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
    {γ₁ γ₂ : E3 → ℝ} (hγ₁ : ContDiff ℝ 2 γ₁) (hγ₂ : ContDiff ℝ 2 γ₂)
    (hpos₁ : ∀ x, 0 < γ₁ x) (hpos₂ : ∀ x, 0 < γ₂ x)
    (hplane₁ : ∀ x ∈ capNbhd ρ r L b₀, x 1 = 0 →
      fderiv ℝ γ₁ x (EuclideanSpace.single 1 1) = 0)
    (hplane₂ : ∀ x ∈ capNbhd ρ r L b₀, x 1 = 0 →
      fderiv ℝ γ₂ x (EuclideanSpace.single 1 1) = 0)
    (hrobin₁ : ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = ρ → fderiv ℝ γ₁ x x = -γ₁ x)
    (hrobin₂ : ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = ρ → fderiv ℝ γ₂ x x = -γ₂ x)
    (hcol₁ : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₁ (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z))
    (hcol₂ : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ₂ (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z))
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capUnmeasured (capPole ρ) r (capShift ρ r L b₀) L, φ x = 0) →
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
      (∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = ρ → fderiv ℝ γ x x = -γ x) →
      ∀ z : E3, z 2 = -L / 2 → fderiv ℝ (capHatCond hL p r b γ) z (b3 2) = 0 :=
    fun hγ hro z hz => fderiv_capHatCond_face hL hpb hγ (by decide)
      (planeCapCond_face_two hρ hr hb hγ hro) hz
  have hwc : ∀ {γ : E3 → ℝ}, (∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      γ (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z)) →
      HasWedgeCollar L δ (capHatCond hL p r b γ) :=
    fun hc => hasWedgeCollar_capHatCond hL fun z hz h1 h2 h3 =>
      planeCapCond_eq_one hr hb hz (hc z hz h1 h2 h3)
  have hdtn := hasEqualWeakH1SingleFaceDtN_capHatCond hL hr hpb hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdata
  have hAH77 := kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1 hL hδ hδL hc_min hc_le
    (contDiff_capHatCond hL hpb hγ₁) (contDiff_capHatCond hL hpb hγ₂) hbnd₁ hbnd₂
    (hnd1 hγ₁ hplane₁) (hnd2 hγ₁ hrobin₁) (hwc hcol₁)
    (hnd1 hγ₂ hplane₂) (hnd2 hγ₂ hrobin₂) (hwc hcol₂) hdtn
  rintro x ⟨z, hz, rfl⟩
  have h := hAH77 z hz
  rw [capHatCond_eq_of_mem_closedBox3 hL hz, capHatCond_eq_of_mem_closedBox3 hL hz] at h
  unfold planeCapCond invCond at h
  have hzb : z ∈ ball (0 : E3) L := by
    refine mem_ball_zero_iff.mpr (norm_lt_of_abs_le' hL fun j => ?_)
    have := mem_closedBox3_iff'.mp hz j
    exact abs_le.mpr ⟨by linarith [this.1], this.2⟩
  have hpos := invFactor_pos hr (shift_ne_pole (ρ := ρ) (r := r) hb hzb)
  exact mul_left_cancel₀ hpos.ne' h

/-! ## Section 9: non-vacuity — lifting an AH77 conductivity to the physical frame -/

section Witness

variable {ρ r L b₀ : ℝ}

/-- Translated cube conductivity `W'(y) = W(y − b)`. -/
def shiftedCond (ρ r L b₀ : ℝ) (W : E3 → ℝ) (y : E3) : ℝ := W (y - capShift ρ r L b₀)

/-- Bump at the pole, supported in `ball p (ε/2)` with `ε = poleRadius`. -/
def liftBump (hr : r ≠ 0) (hL : 0 < L) (ρ b₀ : ℝ) : ContDiffBump (capPole ρ) :=
  ⟨poleRadius (capPole ρ) r L (capShift ρ r L b₀) / 4,
    poleRadius (capPole ρ) r L (capShift ρ r L b₀) / 2, by
    have := poleRadius_pos (p := capPole ρ) hr hL (capShift ρ r L b₀); positivity, by
    have := poleRadius_pos (p := capPole ρ) hr hL (capShift ρ r L b₀); linarith⟩

/-- Physical conductivity from a cube one: `(1 − bump) · λ · W' ∘ K + bump`. -/
def capLift (hr : r ≠ 0) (hL : 0 < L) (ρ b₀ : ℝ) (W : E3 → ℝ) (x : E3) : ℝ :=
  (1 - liftBump hr hL ρ b₀ x) * invCond (capPole ρ) r (shiftedCond ρ r L b₀ W) x +
    liftBump hr hL ρ b₀ x

private lemma capLift_eventuallyEq (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|)
    (W : E3 → ℝ) {x : E3} (hx : x ∈ capNbhd ρ r L b₀) :
    capLift hr hL ρ b₀ W =ᶠ[𝓝 x] invCond (capPole ρ) r (shiftedCond ρ r L b₀ W) := by
  obtain ⟨z, hz, rfl⟩ := hx
  have hpb := norm_capPole_sub_capShift_gt (ρ := ρ) (r := r) hb
  have hd := poleRadius_le_dist hr hL (by linarith) hz (p := capPole ρ) (b := capShift ρ r L b₀)
  set ε := poleRadius (capPole ρ) r L (capShift ρ r L b₀)
  have hε := poleRadius_pos (p := capPole ρ) hr hL (capShift ρ r L b₀)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (half_pos hε) :
    capMap ρ r L b₀ z ∈ ball (capMap ρ r L b₀ z) (ε / 2))] with w hw
  have hw' : ε / 2 ≤ dist w (capPole ρ) := by
    have := dist_triangle (capMap ρ r L b₀ z) w (capPole ρ)
    rw [mem_ball, dist_comm] at hw
    linarith
  have hf : liftBump hr hL ρ b₀ w = 0 := (liftBump hr hL ρ b₀).zero_of_le_dist hw'
  simp [capLift, hf]

private lemma invCond_eq_planeCapCond_zero (p : E3) (r : ℝ) (γ : E3 → ℝ) :
    invCond p r γ = planeCapCond p r 0 γ := by
  funext z; simp [planeCapCond]

theorem contDiff_capLift (hr : r ≠ 0) (hL : 0 < L) {W : E3 → ℝ} (hW : ContDiff ℝ 2 W) :
    ContDiff ℝ 2 (capLift hr hL ρ b₀ W) := by
  have hW' : ContDiff ℝ 2 (shiftedCond ρ r L b₀ W) := hW.comp (contDiff_id.sub contDiff_const)
  have hε := poleRadius_pos (p := capPole ρ) hr hL (capShift ρ r L b₀)
  have hm := contDiff_mul_of_eq_zero_near (a := capPole ρ)
    (ε := poleRadius (capPole ρ) r L (capShift ρ r L b₀) / 4) (by positivity)
    (contDiff_const.sub (liftBump hr hL ρ b₀).contDiff)
    (h := invCond (capPole ρ) r (shiftedCond ρ r L b₀ W))
    (fun y hy => by
      rw [(liftBump hr hL ρ b₀).one_of_mem_closedBall (ball_subset_closedBall hy), sub_self])
    (fun y hy => by
      rw [invCond_eq_planeCapCond_zero]
      exact contDiffAt_planeCapCond (by simpa using hy) hW')
  exact hm.add (liftBump hr hL ρ b₀).contDiff

theorem capLift_pos (hr : r ≠ 0) (hL : 0 < L) {W : E3 → ℝ} (hW : ∀ z, 0 < W z) (x : E3) :
    0 < capLift hr hL ρ b₀ W x := by
  unfold capLift
  have h0 := (liftBump hr hL ρ b₀).nonneg (x := x)
  have h1 := (liftBump hr hL ρ b₀).le_one (x := x)
  by_cases hx : x = capPole ρ
  · have hmem : x ∈ closedBall (capPole ρ) (liftBump hr hL ρ b₀).rIn := by
      rw [hx]; exact mem_closedBall_self (liftBump hr hL ρ b₀).rIn_pos.le
    have hf := (liftBump hr hL ρ b₀).one_of_mem_closedBall hmem
    rw [hf]; norm_num
  · have hΓ : 0 < invCond (capPole ρ) r (shiftedCond ρ r L b₀ W) x :=
      mul_pos (invFactor_pos hr hx) (hW _)
    by_cases hf : liftBump hr hL ρ b₀ x = 0
    · rw [hf]; simpa using hΓ
    · have : 0 < liftBump hr hL ρ b₀ x := lt_of_le_of_ne h0 (Ne.symm hf)
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hΓ.le]

private lemma fderiv_shiftedCond (W : E3 → ℝ) (z v : E3) :
    fderiv ℝ (shiftedCond ρ r L b₀ W) (z + capShift ρ r L b₀) v = fderiv ℝ W z v := by
  have : shiftedCond ρ r L b₀ W = fun y => W (y + -capShift ρ r L b₀) := by
    funext y; simp [shiftedCond, sub_eq_add_neg]
  rw [this, fderiv_comp_add_right]; simp

private lemma inversion_capMap (hr : r ≠ 0) (z : E3) :
    inversion (capPole ρ) r (capMap ρ r L b₀ z) = z + capShift ρ r L b₀ :=
  inversion_inversion _ hr _

theorem capLift_capMap (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|) (W : E3 → ℝ) {z : E3}
    (hz : z ∈ ball (0 : E3) L) :
    capLift hr hL ρ b₀ W (capMap ρ r L b₀ z) =
      invFactor (capPole ρ) r (capMap ρ r L b₀ z) * W z := by
  rw [(capLift_eventuallyEq hr hL hb W ⟨z, hz, rfl⟩).eq_of_nhds]
  simp [invCond, shiftedCond, inversion_capMap hr]

theorem capLift_plane (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|) {W : E3 → ℝ}
    (hW : ContDiff ℝ 2 W) (hnd : ∀ z : E3, z 1 = -L / 2 → fderiv ℝ W z (b3 1) = 0) :
    ∀ x ∈ capNbhd ρ r L b₀, x 1 = 0 →
      fderiv ℝ (capLift hr hL ρ b₀ W) x (EuclideanSpace.single 1 1) = 0 := by
  intro x hx hx1
  rw [(capLift_eventuallyEq hr hL hb W hx).fderiv_eq]
  obtain ⟨z, hz, rfl⟩ := hx
  have hne : capMap ρ r L b₀ z ≠ capPole ρ := fun h =>
    shift_ne_pole (ρ := ρ) (r := r) hb hz
      (by rw [(planeCapMap_eq_pole_iff hr _ z).mp h]; abel)
  refine fderiv_invCond_plane hx1 hne
    ((hW.comp (contDiff_id.sub contDiff_const)).differentiable (by norm_num) _) ?_
  rw [inversion_capMap hr]
  have hK1 := inversion_capPole_coord_one_eq_zero (ρ := ρ) (r := r) hx1
  rw [inversion_capMap hr] at hK1
  have hz1 : z 1 = -L / 2 := by
    simp [capShift, mkR3_apply_1] at hK1; linarith
  rw [fderiv_shiftedCond, single_eq_b3]
  exact hnd z hz1

theorem capLift_robin (hρ : 0 < ρ) (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|)
    {W : E3 → ℝ} (hW : ContDiff ℝ 2 W)
    (hnd : ∀ z : E3, z 2 = -L / 2 → fderiv ℝ W z (b3 2) = 0) :
    ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = ρ →
      fderiv ℝ (capLift hr hL ρ b₀ W) x x = -capLift hr hL ρ b₀ W x := by
  intro x hx hxρ
  obtain ⟨z, hz, rfl⟩ := hx
  set b := capShift ρ r L b₀
  set y := z + b
  have hy : y ≠ capPole ρ := shift_ne_pole (ρ := ρ) (r := r) hb hz
  have hxp : capMap ρ r L b₀ z ≠ capPole ρ := fun h =>
    hy (by simp only [y, b]; rw [(planeCapMap_eq_pole_iff hr _ z).mp h]; abel)
  have hy2 : y 2 = capPlaneLevel ρ r := by
    have := inversion_capPole_sphere (r := r) hρ hxρ hxp
    rwa [inversion_capMap hr] at this
  have hKy : inversion (capPole ρ) r y = capMap ρ r L b₀ z := rfl
  have hev : invCond (capPole ρ) r (capLift hr hL ρ b₀ W) =ᶠ[𝓝 y] shiftedCond ρ r L b₀ W := by
    have hcont : ContinuousAt (inversion (capPole ρ) r) y :=
      (ContDiffAt.inversion (n := 0) (c := fun _ => capPole ρ) (R := fun _ => r)
        (x := fun w => w) contDiffAt_const contDiffAt_const contDiffAt_id hy).continuousAt
    have hE := capLift_eventuallyEq (ρ := ρ) hr hL hb W ⟨z, hz, rfl⟩
    rw [← hKy] at hE
    have h1 := hcont.eventually
      (p := fun u => capLift hr hL ρ b₀ W u = invCond (capPole ρ) r (shiftedCond ρ r L b₀ W) u) hE
    have h2 : ∀ᶠ w in 𝓝 y, w ≠ capPole ρ := isOpen_ne.mem_nhds hy
    filter_upwards [h1, h2] with w hw hw'
    unfold invCond at hw ⊢
    rw [hw]
    exact invCond_invCond hr _ hw'
  have h0 : fderiv ℝ (invCond (capPole ρ) r (capLift hr hL ρ b₀ W)) y
      (EuclideanSpace.single 2 1) = 0 := by
    rw [hev.fderiv_eq]
    rw [fderiv_shiftedCond, single_eq_b3]
    refine hnd z ?_
    simp [y, b, capShift, mkR3_apply_2] at hy2; linarith
  have hd : DifferentiableAt ℝ (capLift hr hL ρ b₀ W) (inversion (capPole ρ) r y) :=
    (contDiff_capLift hr hL hW).differentiable (by norm_num) _
  have := robin_of_fderiv_invCond_cap hρ hr hy2 hy hd h0
  rwa [hKy] at this

theorem capLift_collar (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|) {W : E3 → ℝ} {δ : ℝ}
    (hcol : HasWedgeCollar L δ W) :
    ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 1 → -L / 2 ≤ z 2 →
      (L / 2 - δ ≤ |z 0| ∨ L / 2 - δ ≤ z 1 ∨ L / 2 - δ ≤ z 2) →
      capLift hr hL ρ b₀ W (capMap ρ r L b₀ z) = invFactor (capPole ρ) r (capMap ρ r L b₀ z) := by
  intro z hz h1 h2 h3
  rw [capLift_capMap hr hL hb W hz, hcol z h1 h2 h3, mul_one]

end Witness

/-- **Non-vacuity of `plane_cap_calderon_3D`.** With `ρ = r = L = 1`, `δ = 1/4`, `b₀ = 3`, the
lift `γ = capLift … (wedgePeakedCond 1 1)` of AH77's witness satisfies every hypothesis of the
main theorem (taking `γ₁ = γ₂ = γ`, so `hdata` holds by `rfl`), and at the point
`x⋆ = M(0, −1/2, −1/2) ∈ M(Q̄_1)`, which lies on BOTH the hidden plane `{x 1 = 0}` and the hidden
sphere `{‖x‖ = 1}`, `γ(x⋆) = 2 r²/‖x⋆ − p‖²` is twice the background — so the theorem determines
a conductivity that differs from the background on the hidden part of the boundary. -/
theorem plane_cap_calderon_3D_witness :
    let hr : (1 : ℝ) ≠ 0 := one_ne_zero
    let hL : (0 : ℝ) < 1 := one_pos
    let γ := capLift hr hL 1 3 (wedgePeakedCond 1 1)
    ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧
    (∀ x ∈ capNbhd 1 1 1 3, x 1 = 0 → fderiv ℝ γ x (EuclideanSpace.single 1 1) = 0) ∧
    (∀ x ∈ capNbhd 1 1 1 3, ‖x‖ = 1 → fderiv ℝ γ x x = -γ x) ∧
    (∀ z ∈ ball (0 : E3) 1, -1 / 2 ≤ z 1 → -1 / 2 ≤ z 2 →
      (1 / 2 - 1 / 4 ≤ |z 0| ∨ 1 / 2 - 1 / 4 ≤ z 1 ∨ 1 / 2 - 1 / 4 ≤ z 2) →
      γ (capMap 1 1 1 3 z) = invFactor (capPole 1) 1 (capMap 1 1 1 3 z)) ∧
    ∃ x ∈ capMap 1 1 1 3 '' closedBox3 1, x 1 = 0 ∧ ‖x‖ = 1 ∧
      γ x = 2 * invFactor (capPole 1) 1 x := by
  intro hr hL γ
  have hb : 2 * (1 : ℝ) < |(3 : ℝ)| := by norm_num
  have hW := contDiff_wedgePeakedCond (L := 1) (c := 1) one_pos
  refine ⟨contDiff_capLift hr hL hW,
    capLift_pos hr hL (fun z => lt_of_lt_of_le one_pos (wedgePeakedCond_bounds one_pos
      zero_le_one z).1),
    capLift_plane hr hL hb hW (fun z hz => wedgePeakedCond_normalDeriv1_zero one_pos hz),
    capLift_robin one_pos hr hL hb hW (fun z hz => wedgePeakedCond_normalDeriv2_zero one_pos hz),
    ?_, ?_⟩
  · have hc := wedgePeakedCond_hasWedgeCollar (L := 1) (c := 1) one_pos
    exact capLift_collar hr hL hb (δ := 1 / 4) (by simpa using hc)
  · set ze := wedgeEdgePoint 1
    have hzc : ze ∈ closedBox3 1 := wedgeEdgePoint_mem_closedBox3 one_pos
    have hzb : ze ∈ ball (0 : E3) 1 := by
      refine mem_ball_zero_iff.mpr (norm_lt_of_abs_le' one_pos fun j => ?_)
      have := mem_closedBox3_iff'.mp hzc j
      exact abs_le.mpr ⟨by linarith [this.1], this.2⟩
    have hy1 : (ze + capShift 1 1 1 3) 1 = 0 := by
      simp [ze, wedgeEdgePoint, capShift, mkR3_apply_1]; norm_num
    have hy2 : (ze + capShift 1 1 1 3) 2 = capPlaneLevel 1 1 := by
      simp [ze, wedgeEdgePoint, capShift, mkR3_apply_2]; ring
    have hne := shift_ne_pole (ρ := 1) (r := 1) hb hzb
    refine ⟨capMap 1 1 1 3 ze, ⟨ze, hzc, rfl⟩,
      inversion_capPole_coord_one_eq_zero hy1, norm_inversion_of_plane one_pos hr hy2 hne, ?_⟩
    change capLift hr hL 1 3 (wedgePeakedCond 1 1) (capMap 1 1 1 3 ze) = _
    rw [capLift_capMap hr hL hb _ hzb, wedgePeakedCond_edgePoint one_pos]
    ring

end MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D
