/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D

/-!
# Hidden plane + hidden spherical cap: the interior case (AH96, rung 5b)

`PlaneCapCalderonMain3D` proves `plane_cap_calderon_3D` for the pole `p = (0, 0, ρ)` with
`ρ > 0`; there the curvilinear box `Ω = M(Q_L)` lies OUTSIDE the ball `‖x‖ < ρ`.

Here the sign of `ρ` is freed. Every geometric lemma of the cap face only needs `ρ ≠ 0`, with the
sphere written `‖x‖ = |ρ|`. For `ρ = −s < 0` the pole is the SOUTH pole `(0, 0, −s)` of the
sphere `‖x‖ = s`, the inversion sends the open ball `‖x‖ < s` onto the half-space
`{y 2 > c}` (`c = capPlaneLevel (−s) r = −s + r²/(2s)`), and the same shifted cube
`z + b`, `b = (b₀, L/2, c + L/2)`, now lies in that half-space. So the SAME proof covers the
interior case: `Ω = M(Q_L)` is inside the ball (`capMap_boxSetND_subset_ball`), its boundary
contains a piece of the hidden plane `{x 1 = 0}` and a hidden cap of `{‖x‖ = s}`, and the
data are measured on one patch `M({z 0 = L/2})`.

As in the exterior case, Dirichlet data are taken on every face (all of `∂Ω`, hidden faces
included); only the Neumann output is restricted to the one measured patch.

* `plane_cap_calderon_3D_signed`: the main theorem for every `ρ ≠ 0`.
* `plane_cap_calderon_3D_interior`: the case `ρ = −s`, `s > 0`, with `Ω ⊂ ball 0 s`.
* `plane_cap_calderon_3D_interior_witness`: non-vacuity (a conductivity satisfying every
  hypothesis, equal to twice the background on the hidden edge).

## Why there is no `γ = 1` collar rung

The background collar `γ = r²/‖x − p‖²` cannot be replaced by `γ = 1`. AH77's wedge collar
contains a one-sided neighbourhood (inside the cube) of the edges where the measured face
`{z 0 = L/2}` and the side faces `{z 0 = −L/2}`, `{z 1 = L/2}` meet the hidden face
`{z 2 = −L/2}`. In the physical frame those edges lie on the hidden cap, so `γ = 1` there forces
`∂_x γ (x) = 0` at cap points, while the Robin condition (which is exactly what makes the even
reflection of the transformed conductivity `C¹`) demands `∂_x γ (x) = −γ (x) = −1`. No
conductivity satisfies both, so such a statement would be vacuous: this is
`plane_cap_unit_collar_vacuous`, proved already for `γ = 1` next to the measured face alone.
The background `r²/‖x − p‖²` does satisfy the Robin condition (see the witnesses).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D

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
open MathlibExt.Analysis.Scattering.PlaneCapCalderonMain3D

/-! ## Section 1: the cap geometry for `ρ ≠ 0` -/

section Geometry

variable {ρ r : ℝ}

private lemma capPole_apply' (ρ : ℝ) (i : Fin 3) : capPole ρ i = if i = 2 then ρ else 0 := by
  fin_cases i <;> simp [capPole]

private lemma norm_sq_eq_coords' (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

private lemma dist_capPole_sq' (ρ : ℝ) (x : E3) :
    dist x (capPole ρ) ^ 2 = ‖x‖ ^ 2 - 2 * ρ * x 2 + ρ ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, norm_sq_eq_coords']
  simp only [PiLp.sub_apply, capPole_apply', Real.norm_eq_abs, sq_abs]
  simp
  ring

/-- `(K x) 2 − c = r² (‖x‖² − ρ²) / (2ρ d²)`, for either sign of `ρ`. -/
theorem inversion_capPole_coord_two_sub_level_ne (hρ : ρ ≠ 0) {x : E3}
    (hx : x ≠ capPole ρ) :
    inversion (capPole ρ) r x 2 - capPlaneLevel ρ r =
      r ^ 2 * (‖x‖ ^ 2 - ρ ^ 2) / (2 * ρ * dist x (capPole ρ) ^ 2) := by
  have hd : dist x (capPole ρ) ≠ 0 := dist_ne_zero.mpr hx
  have h0 : capPole ρ 2 = ρ := by simp [capPole]
  rw [inversion_apply_coord, h0, capPlaneLevel]
  have hsq := dist_capPole_sq' ρ x
  field_simp
  rw [hsq]
  ring

theorem norm_capPole (ρ : ℝ) : ‖capPole ρ‖ = |ρ| := by
  simp [capPole]

/-- `K` maps the sphere `‖x‖ = |ρ|` (minus the pole) into the plane `{y 2 = c}`. -/
theorem inversion_capPole_sphere_ne (hρ : ρ ≠ 0) {x : E3} (hx : ‖x‖ = |ρ|)
    (hxp : x ≠ capPole ρ) : inversion (capPole ρ) r x 2 = capPlaneLevel ρ r := by
  have h := inversion_capPole_coord_two_sub_level_ne (r := r) hρ hxp
  rw [hx, sq_abs, sub_self, mul_zero, zero_div] at h
  linarith

/-- A point of the image plane `{y 2 = c}` (not the pole) maps back onto `‖x‖ = |ρ|`. -/
theorem norm_inversion_of_plane_ne (hρ : ρ ≠ 0) (hr : r ≠ 0) {y : E3}
    (hy2 : y 2 = capPlaneLevel ρ r) (hy : y ≠ capPole ρ) :
    ‖inversion (capPole ρ) r y‖ = |ρ| := by
  set x := inversion (capPole ρ) r y
  have hxp : x ≠ capPole ρ := fun h => hy ((inversion_eq_center hr).mp h)
  have hKx : inversion (capPole ρ) r x = y := inversion_inversion _ hr y
  have h := inversion_capPole_coord_two_sub_level_ne (r := r) hρ hxp
  rw [hKx, hy2, sub_self] at h
  have hd : 0 < dist x (capPole ρ) := dist_pos.mpr hxp
  have hr2 : 0 < r ^ 2 := by positivity
  have hden : 2 * ρ * dist x (capPole ρ) ^ 2 ≠ 0 := by
    have : 0 < dist x (capPole ρ) ^ 2 := by positivity
    exact mul_ne_zero (mul_ne_zero two_ne_zero hρ) this.ne'
  have hnum : r ^ 2 * (‖x‖ ^ 2 - ρ ^ 2) = 0 := by
    rcases (div_eq_zero_iff.mp h.symm) with h' | h'
    · exact h'
    · exact absurd h' hden
  have hsq : ‖x‖ ^ 2 = |ρ| ^ 2 := by
    rw [sq_abs]
    rcases mul_eq_zero.mp hnum with h' | h'
    · exact absurd h' hr2.ne'
    · linarith
  have := norm_nonneg x
  have := abs_nonneg ρ
  nlinarith [sq_nonneg (‖x‖ - |ρ|), sq_nonneg (‖x‖ + |ρ|)]

/-- For the south pole (`ρ = −s`, `s > 0`) the inversion maps `{y 2 > c}` into the open ball
`‖x‖ < s`. -/
theorem norm_inversion_lt_of_level_lt {s : ℝ} (hs : 0 < s) (hr : r ≠ 0) {y : E3}
    (hy2 : capPlaneLevel (-s) r < y 2) (hy : y ≠ capPole (-s)) :
    ‖inversion (capPole (-s)) r y‖ < s := by
  set x := inversion (capPole (-s)) r y
  have hxp : x ≠ capPole (-s) := fun h => hy ((inversion_eq_center hr).mp h)
  have hKx : inversion (capPole (-s)) r x = y := inversion_inversion _ hr y
  have h := inversion_capPole_coord_two_sub_level_ne (r := r) (neg_ne_zero.mpr hs.ne') hxp
  rw [hKx] at h
  have hd : 0 < dist x (capPole (-s)) := dist_pos.mpr hxp
  have hd2 : 0 < dist x (capPole (-s)) ^ 2 := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hpos : 0 < r ^ 2 * (‖x‖ ^ 2 - (-s) ^ 2) / (2 * (-s) * dist x (capPole (-s)) ^ 2) := by
    linarith
  have hden : 2 * (-s) * dist x (capPole (-s)) ^ 2 < 0 := by nlinarith
  have hnum : r ^ 2 * (‖x‖ ^ 2 - (-s) ^ 2) < 0 := by
    by_contra hc
    push Not at hc
    have := div_nonpos_of_nonneg_of_nonpos hc hden.le
    linarith
  have hsq : ‖x‖ ^ 2 < s ^ 2 := by
    have : ‖x‖ ^ 2 - (-s) ^ 2 < 0 := by
      by_contra hc; push Not at hc; nlinarith
    nlinarith
  have := norm_nonneg x
  nlinarith

/-- For the south pole the inversion maps `{y 2 ≥ c}` into the closed ball `‖x‖ ≤ s`. -/
theorem norm_inversion_le_of_level_le {s : ℝ} (hs : 0 < s) (hr : r ≠ 0) {y : E3}
    (hy2 : capPlaneLevel (-s) r ≤ y 2) (hy : y ≠ capPole (-s)) :
    ‖inversion (capPole (-s)) r y‖ ≤ s := by
  rcases hy2.lt_or_eq with h | h
  · exact (norm_inversion_lt_of_level_lt hs hr h hy).le
  · have := norm_inversion_of_plane_ne (neg_ne_zero.mpr hs.ne') hr h.symm hy
    rw [this, abs_neg, abs_of_pos hs]

end Geometry

/-! ## Section 2: the Robin condition on the cap for `ρ ≠ 0` -/

section Derivatives

variable {ρ r : ℝ} {y : E3}

private lemma invFactor_eq' (p : E3) (r : ℝ) (y : E3) :
    invFactor p r y = r ^ 2 / ‖y - p‖ ^ 2 := by
  rw [invFactor, dist_eq_norm, div_pow]

private lemma inversion_eq_smul' (p : E3) (r : ℝ) (y : E3) :
    inversion p r y = invFactor p r y • (y - p) + p := by
  simp [inversion, invFactor, dist_eq_norm]

private lemma inner_single_eq' (w : E3) (i : Fin 3) :
    ⟪w, EuclideanSpace.single i (1 : ℝ)⟫ = w i := by
  simp [EuclideanSpace.inner_single_right]

/-- On the image plane, `∂_{e₂} K (y) = (λ(y)/ρ) · K y`: the inversion moves points of the plane
radially, which is why `γ = 1` on one side of the cap is incompatible with the Robin condition. -/
theorem fderiv_inversion_capPole_e2 (hρ : ρ ≠ 0) (hy2 : y 2 = capPlaneLevel ρ r)
    (hy : y ≠ capPole ρ) :
    fderiv ℝ (inversion (capPole ρ) r) y (EuclideanSpace.single 2 1) =
      (invFactor (capPole ρ) r y / ρ) • inversion (capPole ρ) r y := by
  set p := capPole ρ
  have hD : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hDsq : (0 : ℝ) < ‖y - p‖ ^ 2 := by positivity
  have hp2 : p 2 = ρ := by simp [p, capPole]
  have hinner : ⟪y - p, EuclideanSpace.single 2 (1 : ℝ)⟫ = -(r ^ 2 / (2 * ρ)) := by
    rw [inner_single_eq', PiLp.sub_apply, hy2, hp2, capPlaneLevel]; ring
  have hlam : invFactor p r y = r ^ 2 / ‖y - p‖ ^ 2 := invFactor_eq' p r y
  have hdlam : fderiv ℝ (invFactor p r) y (EuclideanSpace.single 2 1) =
      invFactor p r y ^ 2 / ρ := by
    rw [fderiv_invFactor_apply hy, hinner, hlam]
    field_simp
  have hKy : inversion p r y = invFactor p r y • (y - p) + p := inversion_eq_smul' p r y
  have hp : p = ρ • EuclideanSpace.single 2 (1 : ℝ) := by
    simp only [p, capPole]; ext i; fin_cases i <;> simp
  rw [fderiv_inversion_apply' hy, hdlam, hKy, smul_add, smul_smul, hp, smul_smul]
  rw [div_mul_cancel₀ _ hρ]
  rw [← hp]
  have : invFactor p r y ^ 2 / ρ = invFactor p r y / ρ * invFactor p r y := by ring
  rw [this]
  abel_nf

/-- `∂_{e₂} (λ γ ∘ K)(y) = (λ(y)²/ρ) (γ(x) + Dγ(x) x)` at `x = K y`, on the image plane. -/
theorem fderiv_invCond_cap_eq_ne (hρ : ρ ≠ 0) (hy2 : y 2 = capPlaneLevel ρ r)
    (hy : y ≠ capPole ρ) {γ : E3 → ℝ} (hγ : DifferentiableAt ℝ γ (inversion (capPole ρ) r y)) :
    fderiv ℝ (invCond (capPole ρ) r γ) y (EuclideanSpace.single 2 1) =
      invFactor (capPole ρ) r y ^ 2 / ρ *
        (γ (inversion (capPole ρ) r y) +
          fderiv ℝ γ (inversion (capPole ρ) r y) (inversion (capPole ρ) r y)) := by
  set p := capPole ρ
  have hD : 0 < ‖y - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hDsq : (0 : ℝ) < ‖y - p‖ ^ 2 := by positivity
  have hp2 : p 2 = ρ := by simp [p, capPole]
  have hinner : ⟪y - p, EuclideanSpace.single 2 (1 : ℝ)⟫ = -(r ^ 2 / (2 * ρ)) := by
    rw [inner_single_eq', PiLp.sub_apply, hy2, hp2, capPlaneLevel]; ring
  have hlam : invFactor p r y = r ^ 2 / ‖y - p‖ ^ 2 := invFactor_eq' p r y
  have hdlam : fderiv ℝ (invFactor p r) y (EuclideanSpace.single 2 1) =
      invFactor p r y ^ 2 / ρ := by
    rw [fderiv_invFactor_apply hy, hinner, hlam]
    field_simp
  have hKy : inversion p r y = invFactor p r y • (y - p) + p := inversion_eq_smul' p r y
  have hp : p = ρ • EuclideanSpace.single 2 (1 : ℝ) := by
    simp only [p, capPole]; ext i; fin_cases i <;> simp
  have hdK : fderiv ℝ (inversion p r) y (EuclideanSpace.single 2 1) =
      (invFactor p r y / ρ) • inversion p r y := by
    rw [fderiv_inversion_apply' hy, hdlam, hKy, smul_add, smul_smul, hp, smul_smul]
    rw [div_mul_cancel₀ _ hρ]
    rw [← hp]
    have : invFactor p r y ^ 2 / ρ = invFactor p r y / ρ * invFactor p r y := by ring
    rw [this]
    abel_nf
  rw [fderiv_invCond_apply hy hγ, hdlam, hdK, map_smul, smul_eq_mul]
  ring

theorem fderiv_invCond_cap_ne (hρ : ρ ≠ 0) (hy2 : y 2 = capPlaneLevel ρ r)
    (hy : y ≠ capPole ρ) {γ : E3 → ℝ} (hγ : DifferentiableAt ℝ γ (inversion (capPole ρ) r y))
    (hrob : fderiv ℝ γ (inversion (capPole ρ) r y) (inversion (capPole ρ) r y) =
      -γ (inversion (capPole ρ) r y)) :
    fderiv ℝ (invCond (capPole ρ) r γ) y (EuclideanSpace.single 2 1) = 0 := by
  rw [fderiv_invCond_cap_eq_ne hρ hy2 hy hγ, hrob]; ring

theorem robin_of_fderiv_invCond_cap_ne (hρ : ρ ≠ 0) (hr : r ≠ 0)
    (hy2 : y 2 = capPlaneLevel ρ r) (hy : y ≠ capPole ρ) {γ : E3 → ℝ}
    (hγ : DifferentiableAt ℝ γ (inversion (capPole ρ) r y))
    (h0 : fderiv ℝ (invCond (capPole ρ) r γ) y (EuclideanSpace.single 2 1) = 0) :
    fderiv ℝ γ (inversion (capPole ρ) r y) (inversion (capPole ρ) r y) =
      -γ (inversion (capPole ρ) r y) := by
  rw [fderiv_invCond_cap_eq_ne hρ hy2 hy hγ] at h0
  have hne : invFactor (capPole ρ) r y ^ 2 / ρ ≠ 0 := by
    have := invFactor_pos (p := capPole ρ) hr hy
    exact div_ne_zero (pow_ne_zero 2 this.ne') hρ
  have := (mul_eq_zero.mp h0).resolve_left hne
  linarith

end Derivatives

/-! ## Section 3: the cube-frame hypotheses for `ρ ≠ 0` -/

section Physical

variable {ρ r L b₀ : ℝ}

private lemma single_eq_b3' (j : Fin 3) : (EuclideanSpace.single j (1 : ℝ) : E3) = b3 j := by
  simp [b3, EuclideanSpace.basisFun_apply]

private lemma norm_lt_of_abs_le'' {L : ℝ} (hL : 0 < L) {x : E3} (hx : ∀ j, |x j| ≤ L / 2) :
    ‖x‖ < L := by
  have hsq : ‖x‖ ^ 2 < L ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    have h : ∀ j, x j ^ 2 ≤ (L / 2) ^ 2 := fun j => by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hx j) 2
    nlinarith [h 0, h 1, h 2]
  exact lt_of_pow_lt_pow_left₀ 2 hL.le hsq

theorem mem_ball_of_mem_closedBox3 {L : ℝ} (hL : 0 < L) {z : E3} (hz : z ∈ closedBox3 L) :
    z ∈ ball (0 : E3) L := by
  refine mem_ball_zero_iff.mpr (norm_lt_of_abs_le'' hL fun j => ?_)
  have := mem_closedBox3_iff'.mp hz j
  exact abs_le.mpr ⟨by linarith [this.1], this.2⟩

theorem shift_ne_pole' (hb : 2 * L < |b₀|) {z : E3} (hz : z ∈ ball (0 : E3) L) :
    z + capShift ρ r L b₀ ≠ capPole ρ := by
  intro h
  have hpb := norm_capPole_sub_capShift_gt (ρ := ρ) (r := r) hb
  have hz' : ‖z‖ < L := mem_ball_zero_iff.mp hz
  have : z = capPole ρ - capShift ρ r L b₀ := by rw [← h]; abel
  rw [this] at hz'
  have : 0 < L := by
    have := norm_nonneg (capPole ρ - capShift ρ r L b₀); linarith
  linarith

private lemma fderiv_planeCapCond_eq' (p : E3) (r : ℝ) (b : E3) (γ : E3 → ℝ) (z v : E3) :
    fderiv ℝ (planeCapCond p r b γ) z v = fderiv ℝ (invCond p r γ) (z + b) v := by
  have : planeCapCond p r b γ = fun w => invCond p r γ (w + b) := rfl
  rw [this, fderiv_comp_add_right]

/-- Robin on the hidden cap `‖x‖ = |ρ|` `⇒` `∂_{z 2} (λ γ ∘ M) = 0` on `{z 2 = −L/2}`. -/
theorem planeCapCond_face_two_ne (hρ : ρ ≠ 0) (hr : r ≠ 0) (hb : 2 * L < |b₀|) {γ : E3 → ℝ}
    (hγ : ContDiff ℝ 2 γ)
    (hrobin : ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| → fderiv ℝ γ x x = -γ x) :
    ∀ z ∈ ball (0 : E3) L, z 2 = -L / 2 →
      fderiv ℝ (planeCapCond (capPole ρ) r (capShift ρ r L b₀) γ) z (b3 2) = 0 := by
  intro z hz hz2
  rw [← single_eq_b3', fderiv_planeCapCond_eq']
  have hy2 : (z + capShift ρ r L b₀) 2 = capPlaneLevel ρ r := by
    simp [capShift, mkR3_apply_2, hz2]; ring
  have hne := shift_ne_pole' (ρ := ρ) (r := r) hb hz
  refine fderiv_invCond_cap_ne hρ hy2 hne (hγ.differentiable (by norm_num) _)
    (hrobin _ ⟨z, hz, rfl⟩ (norm_inversion_of_plane_ne hρ hr hy2 hne))

end Physical

/-! ## Section 4: the main theorem for either sign of `ρ` -/

/-- **Hidden plane + hidden spherical cap 3D Calderón uniqueness, `ρ ≠ 0`.** As
`plane_cap_calderon_3D`, with the pole `p = (0, 0, ρ)` of the sphere `‖x‖ = |ρ|` for either sign
of `ρ`. For `ρ > 0` this is the exterior case; for `ρ < 0` it is the interior case
(`plane_cap_calderon_3D_interior`). -/
theorem plane_cap_calderon_3D_signed {ρ r L δ b₀ : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) (hL : 0 < L)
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
  have hdtn := hasEqualWeakH1SingleFaceDtN_capHatCond hL hr hpb hc_min hγ₁ hγ₂ hbnd₁ hbnd₂ hdata
  have hAH77 := kenig_salo_hybrid_single_face_no_collar_calderon_3D_H1 hL hδ hδL hc_min hc_le
    (contDiff_capHatCond hL hpb hγ₁) (contDiff_capHatCond hL hpb hγ₂) hbnd₁ hbnd₂
    (hnd1 hγ₁ hplane₁) (hnd2 hγ₁ hrobin₁) (hwc hcol₁)
    (hnd1 hγ₂ hplane₂) (hnd2 hγ₂ hrobin₂) (hwc hcol₂) hdtn
  rintro x ⟨z, hz, rfl⟩
  have h := hAH77 z hz
  rw [capHatCond_eq_of_mem_closedBox3 hL hz, capHatCond_eq_of_mem_closedBox3 hL hz] at h
  unfold planeCapCond invCond at h
  have hzb := mem_ball_of_mem_closedBox3 hL hz
  have hpos := invFactor_pos hr (shift_ne_pole' (ρ := ρ) (r := r) hb hzb)
  exact mul_left_cancel₀ hpos.ne' h

/-! ## Section 5: the interior case -/

section Interior

variable {s r L b₀ : ℝ}

/-- For the south pole `(0, 0, −s)`, the shifted cube lies in `{y 2 ≥ c}`. -/
private lemma level_le_of_mem_closedBox3 {z : E3} (hz : z ∈ closedBox3 L) :
    capPlaneLevel (-s) r ≤ (z + capShift (-s) r L b₀) 2 := by
  have h := (mem_closedBox3_iff'.mp hz 2).1
  simp [capShift, mkR3_apply_2]; linarith

private lemma level_lt_of_mem_boxSetND {z : E3} (hz : z ∈ boxSetND b3 L) :
    capPlaneLevel (-s) r < (z + capShift (-s) r L b₀) 2 := by
  have h := (mem_boxSetND_iff'.mp hz 2).1
  simp [capShift, mkR3_apply_2]; linarith

/-- **Interior geometry.** For the south pole the curvilinear box `Ω = M(Q_L)` lies inside the open
ball `‖x‖ < s`. -/
theorem capMap_boxSetND_subset_ball (hs : 0 < s) (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|) :
    capMap (-s) r L b₀ '' boxSetND b3 L ⊆ ball (0 : E3) s := by
  rintro x ⟨z, hz, rfl⟩
  have hzb := mem_ball_of_mem_closedBox3 hL (boxSetND_subset_closedBox3 L hz)
  exact mem_ball_zero_iff.mpr (norm_inversion_lt_of_level_lt hs hr
    (level_lt_of_mem_boxSetND hz) (shift_ne_pole' hb hzb))

/-- The closure `M(Q̄_L)` lies in the closed ball `‖x‖ ≤ s`. -/
theorem capMap_closedBox3_subset_closedBall (hs : 0 < s) (hr : r ≠ 0) (hL : 0 < L)
    (hb : 2 * L < |b₀|) :
    capMap (-s) r L b₀ '' closedBox3 L ⊆ closedBall (0 : E3) s := by
  rintro x ⟨z, hz, rfl⟩
  have hzb := mem_ball_of_mem_closedBox3 hL hz
  exact mem_closedBall_zero_iff.mpr (norm_inversion_le_of_level_le hs hr
    (level_le_of_mem_closedBox3 hz) (shift_ne_pole' hb hzb))

/-- The hidden face `{z 2 = −L/2}` goes onto the sphere `‖x‖ = s`, and `{z 1 = −L/2}` onto the plane
`{x 1 = 0}`. -/
theorem capMap_hidden_faces (hs : 0 < s) (hr : r ≠ 0) (hb : 2 * L < |b₀|)
    {z : E3} (hz : z ∈ ball (0 : E3) L) :
    (z 2 = -L / 2 → ‖capMap (-s) r L b₀ z‖ = s) ∧
      (z 1 = -L / 2 → capMap (-s) r L b₀ z 1 = 0) := by
  have hne := shift_ne_pole' (ρ := -s) (r := r) hb hz
  refine ⟨fun hz2 => ?_, fun hz1 => ?_⟩
  · have hy2 : (z + capShift (-s) r L b₀) 2 = capPlaneLevel (-s) r := by
      simp [capShift, mkR3_apply_2, hz2]; ring
    have := norm_inversion_of_plane_ne (neg_ne_zero.mpr hs.ne') hr hy2 hne
    rwa [abs_neg, abs_of_pos hs] at this
  · have hy1 : (z + capShift (-s) r L b₀) 1 = 0 := by
      simp [capShift, mkR3_apply_1, hz1]; ring
    exact inversion_capPole_coord_one_eq_zero hy1

/-- **Hidden plane + hidden spherical cap 3D Calderón uniqueness, interior case.** Fix `s > 0`,
`r ≠ 0`, `L > 0`, `2L < |b₀|`, the south pole `p = (0, 0, −s)` of the sphere `‖x‖ = s`, and
`M = capMap (−s) r L b₀`. Then `Ω = M(Q_L)` lies INSIDE the ball `‖x‖ < s`
(`capMap_boxSetND_subset_ball`); its boundary contains the hidden plane piece
`M({z 1 = −L/2}) ⊂ {x 1 = 0}` and the hidden cap `M({z 2 = −L/2}) ⊂ {‖x‖ = s}`
(`capMap_hidden_faces`). Dirichlet data are taken on all of `∂Ω`; the Neumann output is measured
only on the patch `M({z 0 = L/2})`.

Hypotheses on `γ₁, γ₂` (`C²`, positive), on `N = M(ball 0 L)`: Neumann `∂₁ γ_j = 0` on the
hidden plane; Robin `∂_x γ_j (x) = −γ_j (x)` (`∂_r γ = −γ/s`) on the hidden sphere; background
collar `γ_j = r²/‖x − p‖²` on `M` of AH77's wedge collar; equal variational DtN pairings.
Conclusion: `γ₁ = γ₂` on `M(Q̄_L)`. -/
theorem plane_cap_calderon_3D_interior {s r L δ b₀ : ℝ} (hs : 0 < s) (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ < L / 2) (hb : 2 * L < |b₀|)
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
    (hdata : ∀ g φ : E3 → ℝ, ContDiff ℝ 2 g → ContDiff ℝ 2 φ →
      (∀ x ∈ capUnmeasured (capPole (-s)) r (capShift (-s) r L b₀) L, φ x = 0) →
      capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₁ g φ =
        capVarPair (capDomain (capPole (-s)) r (capShift (-s) r L b₀) L)
          (capBoundary (capPole (-s)) r (capShift (-s) r L b₀) L) γ₂ g φ) :
    ∀ x ∈ capMap (-s) r L b₀ '' closedBox3 L, γ₁ x = γ₂ x := by
  have habs : |(-s)| = s := by rw [abs_neg, abs_of_pos hs]
  exact plane_cap_calderon_3D_signed (neg_ne_zero.mpr hs.ne') hr hL hδ hδL hb hγ₁ hγ₂ hpos₁
    hpos₂ hplane₁ hplane₂ (fun x hx hn => hrobin₁ x hx (by rw [hn, habs]))
    (fun x hx hn => hrobin₂ x hx (by rw [hn, habs])) hcol₁ hcol₂ hdata

end Interior

/-! ## Section 6: non-vacuity of the interior case -/

section Witness

variable {ρ r L b₀ : ℝ}

private lemma capLift_eventuallyEq' (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|)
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

private lemma fderiv_shiftedCond' (W : E3 → ℝ) (z v : E3) :
    fderiv ℝ (shiftedCond ρ r L b₀ W) (z + capShift ρ r L b₀) v = fderiv ℝ W z v := by
  have : shiftedCond ρ r L b₀ W = fun y => W (y + -capShift ρ r L b₀) := by
    funext y; simp [shiftedCond, sub_eq_add_neg]
  rw [this, fderiv_comp_add_right]; simp

private lemma inversion_capMap' (hr : r ≠ 0) (z : E3) :
    inversion (capPole ρ) r (capMap ρ r L b₀ z) = z + capShift ρ r L b₀ :=
  inversion_inversion _ hr _

/-- The lift satisfies the Robin condition on `‖x‖ = |ρ|`, for either sign of `ρ`. -/
theorem capLift_robin_ne (hρ : ρ ≠ 0) (hr : r ≠ 0) (hL : 0 < L) (hb : 2 * L < |b₀|)
    {W : E3 → ℝ} (hW : ContDiff ℝ 2 W)
    (hnd : ∀ z : E3, z 2 = -L / 2 → fderiv ℝ W z (b3 2) = 0) :
    ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| →
      fderiv ℝ (capLift hr hL ρ b₀ W) x x = -capLift hr hL ρ b₀ W x := by
  intro x hx hxρ
  obtain ⟨z, hz, rfl⟩ := hx
  set b := capShift ρ r L b₀
  set y := z + b
  have hy : y ≠ capPole ρ := shift_ne_pole' (ρ := ρ) (r := r) hb hz
  have hxp : capMap ρ r L b₀ z ≠ capPole ρ := fun h =>
    hy (by simp only [y, b]; rw [(planeCapMap_eq_pole_iff hr _ z).mp h]; abel)
  have hy2 : y 2 = capPlaneLevel ρ r := by
    have := inversion_capPole_sphere_ne (r := r) hρ hxρ hxp
    rwa [inversion_capMap' hr] at this
  have hKy : inversion (capPole ρ) r y = capMap ρ r L b₀ z := rfl
  have hev : invCond (capPole ρ) r (capLift hr hL ρ b₀ W) =ᶠ[𝓝 y] shiftedCond ρ r L b₀ W := by
    have hcont : ContinuousAt (inversion (capPole ρ) r) y :=
      (ContDiffAt.inversion (n := 0) (c := fun _ => capPole ρ) (R := fun _ => r)
        (x := fun w => w) contDiffAt_const contDiffAt_const contDiffAt_id hy).continuousAt
    have hE := capLift_eventuallyEq' (ρ := ρ) hr hL hb W ⟨z, hz, rfl⟩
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
    rw [fderiv_shiftedCond', single_eq_b3']
    refine hnd z ?_
    simp [y, b, capShift, mkR3_apply_2] at hy2; linarith
  have hd : DifferentiableAt ℝ (capLift hr hL ρ b₀ W) (inversion (capPole ρ) r y) :=
    (contDiff_capLift hr hL hW).differentiable (by norm_num) _
  have := robin_of_fderiv_invCond_cap_ne hρ hr hy2 hy hd h0
  rwa [hKy] at this

end Witness

/-- **Non-vacuity of `plane_cap_calderon_3D_interior`.** With `s = r = L = 1`, `δ = 1/4`, `b₀ = 3`
and the south pole `(0, 0, −1)`, the lift `γ = capLift … (wedgePeakedCond 1 1)` of AH77's witness
satisfies every hypothesis of the interior theorem (with `γ₁ = γ₂ = γ`, so `hdata` holds by
`rfl`); the domain `Ω = M(Q_1)` lies inside the unit ball; and at the point
`x⋆ = M(0, −1/2, −1/2) ∈ M(Q̄_1)`, on BOTH the hidden plane `{x 1 = 0}` and the hidden sphere
`{‖x‖ = 1}`, `γ(x⋆) = 2 r²/‖x⋆ − p‖²` is twice the background. -/
theorem plane_cap_calderon_3D_interior_witness :
    let hr : (1 : ℝ) ≠ 0 := one_ne_zero
    let hL : (0 : ℝ) < 1 := one_pos
    let γ := capLift hr hL (-1) 3 (wedgePeakedCond 1 1)
    ContDiff ℝ 2 γ ∧ (∀ x, 0 < γ x) ∧
    (∀ x ∈ capNbhd (-1) 1 1 3, x 1 = 0 → fderiv ℝ γ x (EuclideanSpace.single 1 1) = 0) ∧
    (∀ x ∈ capNbhd (-1) 1 1 3, ‖x‖ = 1 → fderiv ℝ γ x x = -γ x) ∧
    (∀ z ∈ ball (0 : E3) 1, -1 / 2 ≤ z 1 → -1 / 2 ≤ z 2 →
      (1 / 2 - 1 / 4 ≤ |z 0| ∨ 1 / 2 - 1 / 4 ≤ z 1 ∨ 1 / 2 - 1 / 4 ≤ z 2) →
      γ (capMap (-1) 1 1 3 z) = invFactor (capPole (-1)) 1 (capMap (-1) 1 1 3 z)) ∧
    capMap (-1) 1 1 3 '' boxSetND b3 1 ⊆ ball (0 : E3) 1 ∧
    ∃ x ∈ capMap (-1) 1 1 3 '' closedBox3 1, x 1 = 0 ∧ ‖x‖ = 1 ∧
      γ x = 2 * invFactor (capPole (-1)) 1 x := by
  intro hr hL γ
  have hb : 2 * (1 : ℝ) < |(3 : ℝ)| := by norm_num
  have hW := contDiff_wedgePeakedCond (L := 1) (c := 1) one_pos
  have hρ : (-1 : ℝ) ≠ 0 := by norm_num
  have habs : |(-1 : ℝ)| = 1 := by norm_num
  refine ⟨contDiff_capLift hr hL hW,
    capLift_pos hr hL (fun z => lt_of_lt_of_le one_pos (wedgePeakedCond_bounds one_pos
      zero_le_one z).1),
    capLift_plane hr hL hb hW (fun z hz => wedgePeakedCond_normalDeriv1_zero one_pos hz),
    fun x hx hn => capLift_robin_ne hρ hr hL hb hW
      (fun z hz => wedgePeakedCond_normalDeriv2_zero one_pos hz) x hx (by rw [hn, habs]),
    ?_, capMap_boxSetND_subset_ball one_pos hr hL hb, ?_⟩
  · have hc := wedgePeakedCond_hasWedgeCollar (L := 1) (c := 1) one_pos
    exact capLift_collar hr hL hb (δ := 1 / 4) (by simpa using hc)
  · set ze := wedgeEdgePoint 1
    have hzc : ze ∈ closedBox3 1 := wedgeEdgePoint_mem_closedBox3 one_pos
    have hzb := mem_ball_of_mem_closedBox3 one_pos hzc
    have hfaces := capMap_hidden_faces (s := 1) (r := 1) (b₀ := 3) one_pos hr hb hzb
    have hz1 : ze 1 = -1 / 2 := by simp [ze, wedgeEdgePoint, mkR3_apply_1]
    have hz2 : ze 2 = -1 / 2 := by simp [ze, wedgeEdgePoint, mkR3_apply_2]
    refine ⟨capMap (-1) 1 1 3 ze, ⟨ze, hzc, rfl⟩, hfaces.2 hz1, hfaces.1 hz2, ?_⟩
    change capLift hr hL (-1) 3 (wedgePeakedCond 1 1) (capMap (-1) 1 1 3 ze) = _
    rw [capLift_capMap hr hL hb _ hzb, wedgePeakedCond_edgePoint one_pos]
    ring

/-! ## Section 7: a `γ = 1` collar is vacuous

The certificate behind "there is no `γ = 1` rung": no conductivity that is differentiable on
`N = M(ball 0 L)` and satisfies the Robin condition on the hidden sphere can equal `1` on `M` of
the part of AH77's collar next to the MEASURED face (`z 0 ≥ L/2 − δ`, `z 2 ≥ −L/2`). The point
`x₀ = M(L/2, 0, −L/2)` lies on the hidden cap; along `t ↦ M(x₀' + t e₂)`, `t ≥ 0`, the conductivity
is constantly `1`, so `Dγ(x₀)(DM e₂) = 0`; but `DM e₂ = (λ/ρ) x₀` and Robin gives
`Dγ(x₀) x₀ = −γ(x₀) = −1`. Holds for either sign of `ρ` (exterior and interior). -/
theorem plane_cap_unit_collar_vacuous {ρ r L δ b₀ : ℝ} (hρ : ρ ≠ 0) (hr : r ≠ 0) (hL : 0 < L)
    (hδ : 0 < δ) (hb : 2 * L < |b₀|) {γ : E3 → ℝ}
    (hγ : ∀ x ∈ capNbhd ρ r L b₀, DifferentiableAt ℝ γ x)
    (hrobin : ∀ x ∈ capNbhd ρ r L b₀, ‖x‖ = |ρ| → fderiv ℝ γ x x = -γ x)
    (hone : ∀ z ∈ ball (0 : E3) L, -L / 2 ≤ z 2 → L / 2 - δ ≤ z 0 →
      γ (capMap ρ r L b₀ z) = 1) : False := by
  set z₀ : E3 := mkR3 (L / 2) 0 (-L / 2)
  have hz₀ : z₀ ∈ ball (0 : E3) L := by
    refine mem_ball_of_mem_closedBox3 hL (mem_closedBox3_iff'.mpr fun j => ?_)
    fin_cases j
    · simp only [Fin.zero_eta, z₀, mkR3_apply_0]; constructor <;> linarith
    · simp only [Fin.mk_one, z₀, mkR3_apply_1]; constructor <;> linarith
    · simp only [Fin.reduceFinMk, z₀, mkR3_apply_2]; constructor <;> linarith
  set b := capShift ρ r L b₀
  set y := z₀ + b
  have hy : y ≠ capPole ρ := shift_ne_pole' hb hz₀
  have hy2 : y 2 = capPlaneLevel ρ r := by simp [y, b, z₀, capShift]; ring
  set x₀ := capMap ρ r L b₀ z₀
  have hx₀ : x₀ ∈ capNbhd ρ r L b₀ := ⟨z₀, hz₀, rfl⟩
  have hnorm : ‖x₀‖ = |ρ| := norm_inversion_of_plane_ne hρ hr hy2 hy
  have hγ1 : γ x₀ = 1 := hone z₀ hz₀ (by simp [z₀]) (by simp [z₀]; linarith)
  set e : E3 := EuclideanSpace.single 2 1
  set f : ℝ → ℝ := fun t => γ (capMap ρ r L b₀ (z₀ + t • e))
  have hne : z₀ ≠ capPole ρ - b := fun h => hy (by simp only [y]; rw [h]; abel)
  have hM : DifferentiableAt ℝ (capMap ρ r L b₀) z₀ :=
    (contDiffAt_planeCapMap (n := 1) hne).differentiableAt (by norm_num)
  have hMe : fderiv ℝ (capMap ρ r L b₀) z₀ e = (invFactor (capPole ρ) r y / ρ) • x₀ := by
    have : capMap ρ r L b₀ = fun w => inversion (capPole ρ) r (w + b) := rfl
    rw [this, fderiv_comp_add_right]
    exact fderiv_inversion_capPole_e2 hρ hy2 hy
  have hline : HasDerivAt (fun t : ℝ => z₀ + t • e) e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z₀
    simpa using this
  have hf : HasDerivAt f (fderiv ℝ γ x₀ (fderiv ℝ (capMap ρ r L b₀) z₀ e)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => capMap ρ r L b₀ (z₀ + t • e))
        (fderiv ℝ (capMap ρ r L b₀) z₀ e) 0 :=
      hM.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
    exact (hγ x₀ hx₀).hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp [x₀])
  have hf1 : f =ᶠ[𝓝[Set.Ici 0] 0] fun _ => (1 : ℝ) := by
    have hc : Continuous fun t : ℝ => z₀ + t • e := continuous_const.add
      (continuous_id.smul continuous_const)
    have hball : ∀ᶠ t in 𝓝 (0 : ℝ), z₀ + t • e ∈ ball (0 : E3) L :=
      hc.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (by simpa using hz₀))
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with t ht ht0
    refine hone _ ht ?_ ?_
    · have : (z₀ + t • e) 2 = -L / 2 + t := by simp [z₀, e]
      rw [this]; linarith [Set.mem_Ici.mp ht0]
    · have : (z₀ + t • e) 0 = L / 2 := by simp [z₀, e]
      rw [this]; linarith
  have hd0 : HasDerivWithinAt f 0 (Set.Ici 0) 0 :=
    (hasDerivWithinAt_const (0 : ℝ) (Set.Ici 0) (1 : ℝ)).congr_of_eventuallyEq hf1
      (by simp only [f, zero_smul, add_zero]; exact hγ1)
  have huniq := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hf.hasDerivWithinAt hd0
  rw [hMe, map_smul, hrobin x₀ hx₀ hnorm, hγ1, smul_eq_mul] at huniq
  have hlam := invFactor_pos (p := capPole ρ) hr hy
  have : invFactor (capPole ρ) r y / ρ ≠ 0 := div_ne_zero hlam.ne' hρ
  exact this (by linarith)

end MathlibExt.Analysis.Scattering.PlaneCapCalderonInterior3D
