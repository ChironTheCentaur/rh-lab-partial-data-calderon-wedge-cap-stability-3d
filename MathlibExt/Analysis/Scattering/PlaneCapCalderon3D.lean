/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KenigSaloHybridSingleFaceNoCollar3D
public import MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D

/-!
# Hidden plane + hidden spherical cap 3D Calderón via inversion to AH77 (AH96, rungs 2–4)

The map `planeCapMap p r b z = inversion p r (z + b)` sends AH77's cube `Q_L` (frame `z`) onto a
curvilinear box `Ω = planeCapMap '' Q_L` in the physical frame `x`. With the pole `p = (0, 0, ρ)`
of the sphere `‖x‖ = ρ` and `b = (b₀, L/2, c + L/2)`, `c = ρ − r²/(2ρ)`, the two reflected AH77
faces `{z 1 = −L/2}` and `{z 2 = −L/2}` go to a piece of the plane `{x 1 = 0}` and a cap of the
sphere `‖x‖ = ρ`; the cube lies on the side `{y 2 > c}`, i.e. `Ω` lies OUTSIDE the ball.

## Rung 2 (this section): variational DtN data on `Ω` and its transport to the cube
* `capVarQuad S Bd γ g` — Dirichlet principle on a set `S` with boundary set `Bd`:
  `sInf { ∫_S γ ⟪∇(g+e), ∇(g+e)⟫ | e ∈ C², e = 0 on Bd }`; `capVarPair` is its polarisation.
  (There is no conductivity DtN map on curved domains in this library; this is the classical
  Dirichlet-principle definition, and on the cube it IS AH77's weak `H¹` pairing:
  `weakAnisoDtNPairing_eq_cubeVarQuad`.)
* `cubeVarQuad_eq_capVarQuad`: the variational quadratic form of `γ` on `Ω` equals that of the
  transformed conductivity `planeCapCond γ = λ · γ ∘ planeCapMap` on the cube, for data related by
  composition near the cube. Exact, from rung 1's energy invariance (no Kelvin weight in 3D).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapCalderon3D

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
open MathlibExt.Analysis.Scattering.KSUSingleFaceCalderon3D
open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D

/-! ## Section 1: AH77's energy in gradient form -/

private lemma gradient_apply_eq_fderiv (u : R3 → ℝ) (x : R3) (i : Fin 3) :
    gradient u x i = fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have h1 : ⟪gradient u x, EuclideanSpace.single i (1 : ℝ)⟫ = gradient u x i := by
    rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
  rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]

private lemma inner_eq_sum_three (a c : R3) : ⟪a, c⟫ = a 0 * c 0 + a 1 * c 1 + a 2 * c 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  ring

/-- AH77's isotropic energy is `∫_{Q_L} γ ⟪∇u, ∇v⟫` (no regularity needed). -/
theorem anisoWeakBilin_isoMat3_eq (L : ℝ) (γ u v : R3 → ℝ) :
    anisoWeakBilin L (isoMat3 γ) u v =
      ∫ x in boxSetND b3 L, γ x * ⟪gradient u x, gradient v x⟫ := by
  unfold anisoWeakBilin anisoWeakEnergy
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  rw [inner_eq_sum_three]
  simp only [gradVec, isoMat3, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct,
    Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, gradient_apply_eq_fderiv]
  ring

/-! ## Section 2: the map and the transformed conductivity -/

/-- `planeCapMap p r b z = inversion p r (z + b)`: cube frame `z` → physical frame `x`. -/
def planeCapMap (p : E3) (r : ℝ) (b : E3) (z : E3) : E3 := inversion p r (z + b)

/-- Inverse map `x ↦ inversion p r x − b`. -/
def planeCapMapInv (p : E3) (r : ℝ) (b : E3) (x : E3) : E3 := inversion p r x - b

/-- The transformed conductivity on the cube frame, `λ(z+b) · γ (planeCapMap z)`. -/
def planeCapCond (p : E3) (r : ℝ) (b : E3) (γ : E3 → ℝ) (z : E3) : ℝ :=
  invCond p r γ (z + b)

theorem planeCapMapInv_planeCapMap {p : E3} {r : ℝ} (hr : r ≠ 0) (b z : E3) :
    planeCapMapInv p r b (planeCapMap p r b z) = z := by
  simp [planeCapMapInv, planeCapMap, inversion_inversion p hr]

theorem planeCapMap_planeCapMapInv {p : E3} {r : ℝ} (hr : r ≠ 0) (b x : E3) :
    planeCapMap p r b (planeCapMapInv p r b x) = x := by
  simp [planeCapMapInv, planeCapMap, inversion_inversion p hr]

theorem planeCapMap_eq_pole_iff {p : E3} {r : ℝ} (hr : r ≠ 0) (b z : E3) :
    planeCapMap p r b z = p ↔ z = p - b := by
  rw [planeCapMap, inversion_eq_center hr]
  constructor <;> intro h
  · rw [← h]; abel
  · rw [h]; abel

theorem contDiffAt_planeCapMap {p : E3} {r : ℝ} {b z : E3} (hz : z ≠ p - b) {n : ℕ∞} :
    ContDiffAt ℝ n (planeCapMap p r b) z := by
  have hne : z + b ≠ p := fun h => hz (by rw [← h]; abel)
  exact ContDiffAt.inversion (c := fun _ => p) (R := fun _ => r) (x := fun w => w + b)
    contDiffAt_const contDiffAt_const (contDiffAt_id.add contDiffAt_const) hne

theorem contDiffAt_planeCapMapInv {p : E3} {r : ℝ} {b x : E3} (hx : x ≠ p) {n : ℕ∞} :
    ContDiffAt ℝ n (planeCapMapInv p r b) x :=
  (ContDiffAt.inversion (c := fun _ => p) (R := fun _ => r) (x := fun w => w) contDiffAt_const
    contDiffAt_const contDiffAt_id hx).sub contDiffAt_const

/-! ## Section 3: energy transport through `planeCapMap` -/

private lemma gradient_comp_add_right (f : E3 → ℝ) (b z : E3) :
    gradient (fun w => f (w + b)) z = gradient f (z + b) := by
  rw [gradient, fderiv_comp_add_right, gradient]

/-- Translation change of variables on a measurable set. -/
private lemma setIntegral_comp_add_right {S : Set E3} (hS : MeasurableSet S) (b : E3)
    (F : E3 → ℝ) : ∫ z in S, F (z + b) = ∫ y in (fun w => w + b) '' S, F y := by
  have hder : ∀ z ∈ S, HasFDerivWithinAt (fun w : E3 => w + b) (ContinuousLinearMap.id ℝ E3) S z :=
    fun z _ => ((hasFDerivAt_id z).add_const b).hasFDerivWithinAt
  have hinj : Set.InjOn (fun w : E3 => w + b) S := fun x _ y _ h => add_right_cancel h
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS hder hinj]
  simp [ContinuousLinearMap.det, ContinuousLinearMap.coe_id]

/-- **Energy transport through `planeCapMap`.** For measurable `S` (cube frame) avoiding the
pole preimage `p − b`, and `u, φ` differentiable on `planeCapMap '' S`,
`∫_S planeCapCond γ ⟪∇(u∘M), ∇(φ∘M)⟫ = ∫_{M '' S} γ ⟪∇u, ∇φ⟫`. -/
theorem setIntegral_planeCapCond_energy {p : E3} {r : ℝ} (hr : r ≠ 0) (b : E3) {S : Set E3}
    (hS : MeasurableSet S) (hpS : p - b ∉ S) (γ u φ : E3 → ℝ)
    (hu : ∀ x ∈ planeCapMap p r b '' S, DifferentiableAt ℝ u x)
    (hφ : ∀ x ∈ planeCapMap p r b '' S, DifferentiableAt ℝ φ x) :
    ∫ z in S, planeCapCond p r b γ z *
        ⟪gradient (u ∘ planeCapMap p r b) z, gradient (φ ∘ planeCapMap p r b) z⟫ =
      ∫ x in planeCapMap p r b '' S, γ x * ⟪gradient u x, gradient φ x⟫ := by
  set T : Set E3 := (fun w => w + b) '' S
  have hT : MeasurableSet T := by
    have : T = (fun w => w + -b) ⁻¹' S := by
      ext y; simp only [T, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨z, hz, rfl⟩; simpa using hz
      · intro hy; exact ⟨y + -b, hy, by abel⟩
    rw [this]; exact measurable_add_const (-b) hS
  set Ω : Set E3 := inversion p r '' T
  have hKΩ : inversion p r '' Ω = T := by
    simp only [Ω, Set.image_image, inversion_inversion p hr, Set.image_id']
  have hΩ : MeasurableSet Ω := by
    have : Ω = inversion p r ⁻¹' T := by
      ext x; simp only [Ω, Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; rwa [inversion_inversion p hr]
      · intro hx; exact ⟨inversion p r x, hx, inversion_inversion p hr x⟩
    rw [this]
    -- inversion is measurable (continuous off the centre; measurable everywhere)
    have hm : Measurable (inversion p r) := by
      unfold inversion
      fun_prop
    exact hm hT
  have hpΩ : p ∉ Ω := by
    rintro ⟨y, ⟨z, hz, rfl⟩, hy⟩
    rw [inversion_eq_center hr] at hy
    simp only at hy
    exact hpS (by rw [← hy, add_sub_cancel_right]; exact hz)
  have hMS : planeCapMap p r b '' S = Ω := by
    simp only [Ω, T, Set.image_image]; rfl
  rw [hMS] at hu hφ ⊢
  have hR1 := setIntegral_invCond_energy hr hΩ hpΩ γ u φ hu hφ
  rw [hKΩ] at hR1
  rw [← hR1]
  have := setIntegral_comp_add_right hS b
    (fun y => invCond p r γ y * ⟪gradient (u ∘ inversion p r) y, gradient (φ ∘ inversion p r) y⟫)
  rw [← this]
  refine setIntegral_congr_fun hS fun z _ => ?_
  simp only [planeCapCond]
  congr 2
  · exact gradient_comp_add_right (u ∘ inversion p r) b z
  · exact gradient_comp_add_right (φ ∘ inversion p r) b z

/-! ## Section 4: variational quadratic forms -/

/-- The boundary point set of the cube: all six closed faces, as `VanishesBoxBdryR` reads them. -/
def cubeFaces (L : ℝ) : Set E3 :=
  {x | ∃ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L ∧
    (x = boxPoint b3 j (L / 2) y ∨ x = boxPoint b3 j (-L / 2) y)}

theorem vanishesBoxBdryR_iff (L : ℝ) (e : E3 → ℝ) :
    VanishesBoxBdryR L e ↔ ∀ x ∈ cubeFaces L, e x = 0 := by
  constructor
  · rintro h x ⟨j, y, hy, rfl | rfl⟩
    · exact (h j y hy).1
    · exact (h j y hy).2
  · intro h j y hy
    exact ⟨h _ ⟨j, y, hy, Or.inl rfl⟩, h _ ⟨j, y, hy, Or.inr rfl⟩⟩

/-- Dirichlet principle on a set `S` with boundary set `Bd`:
`sInf { ∫_S γ ⟪∇(g+e), ∇(g+e)⟫ | e ∈ C²(ℝ³), e = 0 on Bd }`. -/
def capVarQuad (S Bd : Set E3) (γ g : E3 → ℝ) : ℝ :=
  sInf {E : ℝ | ∃ e : E3 → ℝ, ContDiff ℝ 2 e ∧ (∀ x ∈ Bd, e x = 0) ∧
    E = ∫ x in S, γ x * ⟪gradient (g + e) x, gradient (g + e) x⟫}

/-- Polarised variational DtN pairing `⟨Λ_γ g, φ⟩ := (Q(g+φ) − Q(g−φ)) / 4`. -/
def capVarPair (S Bd : Set E3) (γ g φ : E3 → ℝ) : ℝ :=
  (capVarQuad S Bd γ (g + φ) - capVarQuad S Bd γ (g - φ)) / 4

/-- The cube's variational quadratic form, in AH77's own energy. -/
def cubeVarQuad (L : ℝ) (γ G : E3 → ℝ) : ℝ :=
  sInf {E : ℝ | ∃ e : E3 → ℝ, ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧
    E = anisoWeakBilin L (isoMat3 γ) (G + e) (G + e)}

/-- On the cube the variational form IS AH77's weak `H¹` DtN quadratic form. -/
theorem weakAnisoDtNPairing_eq_cubeVarQuad {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : E3 → ℝ} (hγ : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    {G : E3 → ℝ} (hG : ContDiff ℝ 2 G) :
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
        (embH1 L hL G (hG.of_le (by norm_num))) (embH1 L hL G (hG.of_le (by norm_num))) =
      cubeVarQuad L γ G := by
  rw [← weakAnisoDtNPairingMeas_eq_continuous,
    weakAnisoDtNQuadMeas_eq_sInf_smooth hL hc_min _ hG]
  rfl

/-- Polarisation on the cube: AH77's pairing is the polarised `cubeVarQuad`. -/
theorem weakAnisoDtNPairing_eq_cubeVarPair {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : E3 → ℝ} (hγ : Continuous γ) (hbnd : ∀ x, c_min ≤ γ x ∧ γ x ≤ C_max)
    {G Φ : E3 → ℝ} (hG : ContDiff ℝ 2 G) (hΦ : ContDiff ℝ 2 Φ) :
    weakAnisoDtNPairing hL hc_min (continuous_isoMat3 hγ) (isAnisoElliptic_isoMat3 hbnd)
        (embH1 L hL G (hG.of_le (by norm_num))) (embH1 L hL Φ (hΦ.of_le (by norm_num))) =
      (cubeVarQuad L γ (G + Φ) - cubeVarQuad L γ (G - Φ)) / 4 := by
  have hpol := weakAnisoDtNPairing_polarize hL hc_min (continuous_isoMat3 hγ)
    (isAnisoElliptic_isoMat3 hbnd) (embH1 L hL G (hG.of_le (by norm_num)))
    (embH1 L hL Φ (hΦ.of_le (by norm_num)))
  rw [← embH1_add hL, ← embH1_sub hL] at hpol
  have h1 := weakAnisoDtNPairing_eq_cubeVarQuad hL hc_min hγ hbnd (G := G + Φ) (hG.add hΦ)
  have h2 := weakAnisoDtNPairing_eq_cubeVarQuad hL hc_min hγ hbnd (G := G - Φ) (hG.sub hΦ)
  rw [h1, h2] at hpol
  linarith

/-! ## Section 5: cut-offs and smoothness off one point -/

/-- `χ · h` is `C²` when `χ` is `C²` and vanishes on a ball around the only bad point of `h`. -/
theorem contDiff_mul_of_eq_zero_near {a : E3} {ε : ℝ} (hε : 0 < ε) {χ h : E3 → ℝ}
    (hχ : ContDiff ℝ 2 χ)
    (hzero : ∀ y ∈ ball a ε, χ y = 0) (hh : ∀ y, y ≠ a → ContDiffAt ℝ 2 h y) :
    ContDiff ℝ 2 (fun y => χ y * h y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball a ε
  · have hev : (fun y => χ y * h y) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      rw [hzero w hw, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hya : y ≠ a := fun h => hy (h ▸ mem_ball_self (by
      by_contra hε; push Not at hε
      exact hy (by rw [h]; exact absurd hε (by simp_all))))
    exact hχ.contDiffAt.mul (hh y hya)

/-! ## Section 6: transport of the variational form -/

private lemma inner_b3_apply (j : Fin 3) (x : E3) : ⟪b3 j, x⟫ = x j := by
  simp [b3, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

private lemma abs_le_of_mem_boxSetND {L : ℝ} {x : E3} (hx : x ∈ boxSetND b3 L) (j : Fin 3) :
    |x j| ≤ L / 2 := by
  have h := hx j
  rw [inner_b3_apply] at h
  exact abs_le.mpr ⟨by linarith [h.1], h.2⟩

private lemma norm_lt_of_abs_le {L : ℝ} (hL : 0 < L) {x : E3} (hx : ∀ j, |x j| ≤ L / 2) :
    ‖x‖ < L := by
  have hsq : ‖x‖ ^ 2 < L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : x 0 ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs]; nlinarith [hx 0, abs_nonneg (x 0)]
    have h1 : x 1 ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs]; nlinarith [hx 1, abs_nonneg (x 1)]
    have h2 : x 2 ^ 2 ≤ (L / 2) ^ 2 := by rw [← sq_abs]; nlinarith [hx 2, abs_nonneg (x 2)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hL.le hsq

theorem boxSetND_subset_ball {L : ℝ} (hL : 0 < L) : boxSetND b3 L ⊆ ball (0 : E3) L :=
  fun _ hx => mem_ball_zero_iff.mpr (norm_lt_of_abs_le hL (abs_le_of_mem_boxSetND hx))

/-- Energy of a cube datum that agrees near the cube with `h ∘ planeCapMap`. -/
theorem anisoWeakBilin_planeCapCond_eq {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) {b : E3}
    (hz : L < ‖p - b‖) (γ : E3 → ℝ) {h H : E3 → ℝ} (hh : Differentiable ℝ h)
    (hHh : ∀ z ∈ ball (0 : E3) L, H z = h (planeCapMap p r b z)) :
    anisoWeakBilin L (isoMat3 (planeCapCond p r b γ)) H H =
      ∫ x in planeCapMap p r b '' boxSetND b3 L, γ x * ⟪gradient h x, gradient h x⟫ := by
  rw [anisoWeakBilin_isoMat3_eq]
  have hpS : p - b ∉ boxSetND b3 L := fun hm => by
    have := mem_ball_zero_iff.mp (boxSetND_subset_ball hL hm); linarith
  rw [← setIntegral_planeCapCond_energy hr b (measurableSet_boxSetND b3 L) hpS γ h h
    (fun x _ => hh x) (fun x _ => hh x)]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun z hz' => ?_
  have hev : H =ᶠ[𝓝 z] h ∘ planeCapMap p r b := by
    filter_upwards [isOpen_ball.mem_nhds (boxSetND_subset_ball hL hz')] with w hw
    exact hHh w hw
  rw [hev.gradient_eq]

/-- **Transport of the variational Dirichlet form.** If `G = g ∘ planeCapMap` on a ball around
the cube, then the cube form of the transformed conductivity at `G` equals the form of `γ` on the
curvilinear box `planeCapMap '' Q_L` (boundary set `planeCapMap '' ∂Q_L`) at `g`. -/
theorem cubeVarQuad_eq_capVarQuad {p : E3} {r L : ℝ} (hr : r ≠ 0) (hL : 0 < L) {b : E3}
    (hz : 2 * L < ‖p - b‖) (γ : E3 → ℝ) {g G : E3 → ℝ} (hg : ContDiff ℝ 2 g)
    (hGg : ∀ z ∈ ball (0 : E3) L, G z = g (planeCapMap p r b z)) :
    cubeVarQuad L (planeCapCond p r b γ) G =
      capVarQuad (planeCapMap p r b '' boxSetND b3 L) (planeCapMap p r b '' cubeFaces L) γ g := by
  have hz1 : L < ‖p - b‖ := by linarith
  unfold cubeVarQuad capVarQuad
  congr 1
  ext E
  simp only [Set.mem_ofPred_eq]
  constructor
  · -- cube element ↦ cap element
    rintro ⟨e, he, hbd, rfl⟩
    set D : ℝ := L + ‖p - b‖
    have hD : 0 < D := by positivity
    set ε : ℝ := r ^ 2 / (2 * D)
    have hε : 0 < ε := by positivity
    let f : ContDiffBump p := ⟨ε / 2, ε, by positivity, by linarith⟩
    set e' : E3 → ℝ := fun x => (1 - f x) * e (planeCapMapInv p r b x)
    have hfar : ∀ z ∈ ball (0 : E3) L, ε ≤ dist (planeCapMap p r b z) p := by
      intro z hzb
      have hzb' : ‖z‖ < L := mem_ball_zero_iff.mp hzb
      have hne : z + b ≠ p := by
        intro h
        have : z = p - b := by rw [← h]; abel
        rw [this] at hzb'; linarith
      have hd : 0 < dist (z + b) p := dist_pos.mpr hne
      have hdle : dist (z + b) p < D := by
        rw [dist_eq_norm]
        calc ‖z + b - p‖ = ‖z - (p - b)‖ := by congr 1; abel
          _ ≤ ‖z‖ + ‖p - b‖ := norm_sub_le _ _
          _ < D := by simp only [D]; linarith
      rw [planeCapMap, dist_inversion_center]
      rw [div_le_div_iff₀ (by positivity) hd]
      have hr2 : 0 < r ^ 2 := by positivity
      nlinarith
    have he' : ContDiff ℝ 2 e' := by
      refine contDiff_mul_of_eq_zero_near (a := p) (ε := ε / 2) (by positivity)
        (contDiff_const.sub f.contDiff) (fun y hy => ?_) (fun y hy => ?_)
      · rw [f.one_of_mem_closedBall (ball_subset_closedBall hy), sub_self]
      · exact he.contDiffAt.comp y (contDiffAt_planeCapMapInv (n := 2) hy)
    refine ⟨e', he', ?_, ?_⟩
    · rintro x ⟨z, hz', rfl⟩
      simp only [e', planeCapMapInv_planeCapMap hr]
      rw [(vanishesBoxBdryR_iff L e).mp hbd z hz', mul_zero]
    · refine anisoWeakBilin_planeCapCond_eq hr hL hz1 γ ((hg.add he').differentiable
        (by norm_num)) fun z hzb => ?_
      have hf0 : f (planeCapMap p r b z) = 0 := f.zero_of_le_dist (hfar z hzb)
      simp only [Pi.add_apply, e', hf0, sub_zero, one_mul, planeCapMapInv_planeCapMap hr,
        hGg z hzb]
  · -- cap element ↦ cube element
    rintro ⟨e, he, hbd, rfl⟩
    let f : ContDiffBump (p - b) := ⟨L / 4, L / 2, by positivity, by linarith⟩
    set et : E3 → ℝ := fun z => (1 - f z) * e (planeCapMap p r b z)
    have het : ContDiff ℝ 2 et := by
      refine contDiff_mul_of_eq_zero_near (a := p - b) (ε := L / 4) (by positivity)
        (contDiff_const.sub f.contDiff) (fun y hy => ?_) (fun y hy => ?_)
      · rw [f.one_of_mem_closedBall (ball_subset_closedBall hy), sub_self]
      · exact he.contDiffAt.comp y (contDiffAt_planeCapMap (n := 2) hy)
    refine ⟨et, het, (vanishesBoxBdryR_iff L et).mpr fun z hz' => ?_, ?_⟩
    · simp only [et]
      rw [hbd _ ⟨z, hz', rfl⟩, mul_zero]
    · symm
      refine anisoWeakBilin_planeCapCond_eq hr hL hz1 γ ((hg.add he).differentiable
        (by norm_num)) fun z hzb => ?_
      have hzb' : ‖z‖ < L := mem_ball_zero_iff.mp hzb
      have hdist : L / 2 ≤ dist z (p - b) := by
        rw [dist_eq_norm, norm_sub_rev]
        have := norm_sub_norm_le (p - b) z
        linarith
      have hf0 : f z = 0 := f.zero_of_le_dist hdist
      simp only [Pi.add_apply, et, hf0, sub_zero, one_mul, hGg z hzb]

end MathlibExt.Analysis.Scattering.PlaneCapCalderon3D
