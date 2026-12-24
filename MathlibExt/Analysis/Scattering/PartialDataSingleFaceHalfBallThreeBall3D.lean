/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Half-ball three-ball inequality with a Cauchy-data error (AH89, rung 2, piece a2)

Boundary quantitative unique continuation from a flat face, the second piece of the log-log
stability route for single-face partial-data Calderón. Setting: `H = {x_last > 0}` in
`ℝᴺ = EuclideanSpace ℝ (Fin (n + 1))`, a centre `P` (below the face in the application),
`u` smooth with `Δ u = 0` on `H ∩ B(P, R)`, the Euler operator `Z_P f x = f' x (x - P)` and the
weight `w_s (y) = (s² - |y|²)₊ / 2`.

`halfBall_three_ball`: for `0 < r₁ < r₂ < r₃ < R` and every `δ > 0`,
`log (m r₂ + δ) ≤ θ log (m r₁ + δ) + (1 - θ) log (m r₃ + δ) + E`,
`m r = r^{-(N+2)} ∫_H w_r (x - P) u²`, `θ = log (r₃/r₂) / log (r₃/r₁)`, with an explicit `E`
that is linear in the face-data size `η` (for fixed `δ`) and depends on the a priori bound `M`
for `∫ u²` and `∫ (Z_P u)²` on `H ∩ B̄_{r₃}`. The face data enter only through three face
integrals of the Cauchy data (`u`, `∂ₙ u`, and `Z_P u`, `∂ₙ Z_P u`, which on the face are
tangential derivatives of the Cauchy data: `Z_P u = x'·∇'u + d ∂ₙu`,
`∂ₙ Z_P u = ∂ₙu + x'·∇'∂ₙu - d Δ'u`).

## Route

The domain `H` is fixed and the weight carries the radius, so there are no moving-domain flux
terms and no sphere integrals.

* `hasDerivAt_wInt`: `d/ds ∫_H w_s F = s ∫_{H ∩ B̄_s} F` (dominated differentiation; the sphere
  is null).
* `wInt_ibp`: `s² ∫_{H ∩ B̄_s} F = (N + 2) ∫_H w_s F + ∫_H w_s Z_P F - P_last ∫_{face} w_s F`
  (the slice identity `integral_upperHalf_slice` of piece a1 with `q = (x - P)_j F`).
* Hence in `t = log s`, `ã_F = s^{-(N+2)} ∫_H w_s F` has `ã_F' = ã_{Z F} + face term`
  (`hasDerivAt_wTilde`). With `a = ã_{u²}`, `b = ã_{u Z u}`, `c = ã_{(Z u)²}`:
  `a' = 2 b + α`, `b' = 2 c + β`, `α, β` face terms, using
  `abs_wInt_greenDefect_le`: `|∫_H w_s (u Z² u - (Z u)²)| ≤ s² η` from the half-ball Green
  identity `integral_halfBall_euler_green` of piece a1 (integrated in the radius).
* Cauchy–Schwarz `b² ≤ a c` (`wInt_sq_le`).
* `log_three_point_of_perturbed`: a perturbed frequency system gives convexity of
  `log (a + δ)` up to an explicit error (the frequency `2 b / (a + δ)` is monotone up to a linear
  term, then the mean value inequality on `[t₁, t₂]` and `[t₂, t₃]`). No second derivative of the
  face terms is needed.

Piece a3 turns `m` into plain `L²` norms (`(r² - ρ²)/2 · ∫_{B_ρ} u² ≤ ∫ w_r u² ≤ r²/2 ∫_{B_r} u²`)
and bounds the inner term `m r₁` on the thin cap `H ∩ B_{r₁}(P)` by the Cauchy data.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff

/-! ## Section 1: almost log-convexity from a perturbed frequency system -/

/-- Mean-value bound from a derivative bound on a closed interval. -/
theorem sub_le_of_hasDerivAt_le {f f' : ℝ → ℝ} {p q m : ℝ} (hpq : p ≤ q)
    (hf : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (hm : ∀ t ∈ Icc p q, f' t ≤ m) :
    f q - f p ≤ m * (q - p) := by
  have hmono : MonotoneOn (fun t ↦ m * t - f t) (Icc p q) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun t ↦ m - f' t)
    · exact fun t ht ↦ (((hasDerivAt_id t).const_mul m).sub (hf t ht)).continuousAt
        |>.continuousWithinAt
    · intro t ht
      have h := ((hasDerivAt_id t).const_mul m).fun_sub (hf t (interior_subset ht))
      simp only [id, mul_one] at h
      exact h.hasDerivWithinAt
    · intro t ht; linarith [hm t (interior_subset ht)]
  have := hmono ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  simp only at this; linarith

/-- Mean-value lower bound from a derivative bound on a closed interval. -/
theorem le_sub_of_le_hasDerivAt {f f' : ℝ → ℝ} {p q m : ℝ} (hpq : p ≤ q)
    (hf : ∀ t ∈ Icc p q, HasDerivAt f (f' t) t) (hm : ∀ t ∈ Icc p q, m ≤ f' t) :
    m * (q - p) ≤ f q - f p := by
  have := sub_le_of_hasDerivAt_le (f := fun t ↦ -f t) (f' := fun t ↦ -f' t) (m := -m) hpq
    (fun t ht ↦ (hf t ht).neg) (fun t ht ↦ by linarith [hm t ht])
  linarith

/-- **Almost log-convexity.** If `a' = 2 b + α`, `b' = 2 c + β` on `[t₁, t₃]`, with `a, c ≥ 0`,
`b² ≤ a c`, `|α| ≤ ηa`, `|β| ≤ ηb`, `|b| ≤ B`, then for every `δ > 0`, `L = log (a + δ)` is
convex up to an explicit error:
`L t₂ ≤ θ L t₁ + (1 - θ) L t₃ + T (K T + 2 ηa / δ)`, `θ = (t₃ - t₂) / (t₃ - t₁)`, `T = t₃ - t₁`,
`K = 2 ηb / δ + 2 B ηa / δ²`. -/
theorem log_three_point_of_perturbed {a b c α β : ℝ → ℝ} {t₁ t₂ t₃ ηa ηb B δ : ℝ}
    (h12 : t₁ < t₂) (h23 : t₂ < t₃) (hδ : 0 < δ)
    (ha : ∀ t ∈ Icc t₁ t₃, HasDerivAt a (2 * b t + α t) t)
    (hb : ∀ t ∈ Icc t₁ t₃, HasDerivAt b (2 * c t + β t) t)
    (ha0 : ∀ t ∈ Icc t₁ t₃, 0 ≤ a t) (hc0 : ∀ t ∈ Icc t₁ t₃, 0 ≤ c t)
    (hcs : ∀ t ∈ Icc t₁ t₃, b t ^ 2 ≤ a t * c t)
    (hα : ∀ t ∈ Icc t₁ t₃, |α t| ≤ ηa) (hβ : ∀ t ∈ Icc t₁ t₃, |β t| ≤ ηb)
    (hB : ∀ t ∈ Icc t₁ t₃, |b t| ≤ B) :
    Real.log (a t₂ + δ) ≤ (t₃ - t₂) / (t₃ - t₁) * Real.log (a t₁ + δ) +
      (1 - (t₃ - t₂) / (t₃ - t₁)) * Real.log (a t₃ + δ) +
      (t₃ - t₁) * ((2 * ηb / δ + 2 * B * ηa / δ ^ 2) * (t₃ - t₁) + 2 * (ηa / δ)) := by
  set K := 2 * ηb / δ + 2 * B * ηa / δ ^ 2 with hK
  set e := ηa / δ with he
  set L : ℝ → ℝ := fun t ↦ Real.log (a t + δ)
  set G : ℝ → ℝ := fun t ↦ 2 * b t / (a t + δ)
  have hpos : ∀ t ∈ Icc t₁ t₃, 0 < a t + δ := fun t ht ↦ by linarith [ha0 t ht]
  have hηa : 0 ≤ ηa := (abs_nonneg _).trans (hα t₁ ⟨le_rfl, by linarith⟩)
  have hηb : 0 ≤ ηb := (abs_nonneg _).trans (hβ t₁ ⟨le_rfl, by linarith⟩)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB t₁ ⟨le_rfl, by linarith⟩)
  have hK0 : 0 ≤ K := by positivity
  have he0 : 0 ≤ e := by positivity
  -- derivatives
  have hL : ∀ t ∈ Icc t₁ t₃, HasDerivAt L ((2 * b t + α t) / (a t + δ)) t := fun t ht ↦
    ((ha t ht).add_const δ).log (hpos t ht).ne'
  have hG : ∀ t ∈ Icc t₁ t₃, HasDerivAt G
      ((2 * (2 * c t + β t) * (a t + δ) - 2 * b t * (2 * b t + α t)) / (a t + δ) ^ 2) t :=
    fun t ht ↦ ((hb t ht).const_mul 2).div ((ha t ht).add_const δ) (hpos t ht).ne'
  -- `G' ≥ -K`
  have hG' : ∀ t ∈ Icc t₁ t₃,
      -K ≤ (2 * (2 * c t + β t) * (a t + δ) - 2 * b t * (2 * b t + α t)) / (a t + δ) ^ 2 := by
    intro t ht
    have hp := hpos t ht
    have hA : δ ≤ a t + δ := by linarith [ha0 t ht]
    have h1 : 2 * b t * (2 * b t) ≤ 2 * (2 * c t) * (a t + δ) := by
      nlinarith [hcs t ht, hc0 t ht, ha0 t ht]
    have hβt := abs_le.mp (hβ t ht)
    have hαb : |b t * α t| ≤ B * ηa := by
      rw [abs_mul]; exact mul_le_mul (hB t ht) (hα t ht) (abs_nonneg _) hB0
    have hαb' := abs_le.mp hαb
    rw [le_div_iff₀ (by positivity)]
    -- lower bound numerator by `2 β (a+δ) - 2 b α`
    have hnum : 2 * (-ηb) * (a t + δ) - 2 * (B * ηa) ≤
        2 * (2 * c t + β t) * (a t + δ) - 2 * b t * (2 * b t + α t) := by
      nlinarith
    have hKd : -K * (a t + δ) ^ 2 ≤ 2 * (-ηb) * (a t + δ) - 2 * (B * ηa) := by
      have e1 : 2 * ηb * (a t + δ) ≤ 2 * ηb / δ * (a t + δ) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        nlinarith [mul_le_mul_of_nonneg_left hA (by positivity : 0 ≤ 2 * ηb * (a t + δ))]
      have e2 : 2 * (B * ηa) ≤ 2 * B * ηa / δ ^ 2 * (a t + δ) ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have : δ ^ 2 ≤ (a t + δ) ^ 2 := by nlinarith
        nlinarith [mul_nonneg hB0 hηa]
      simp only [hK]; nlinarith
    linarith
  -- `G + K t` is monotone on `[t₁, t₃]`
  have hmono : MonotoneOn (fun t ↦ G t + K * t) (Icc t₁ t₃) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun t ↦ (2 * (2 * c t + β t) * (a t + δ) - 2 * b t * (2 * b t + α t)) /
        (a t + δ) ^ 2 + K)
    · exact fun t ht ↦ ((hG t ht).add ((hasDerivAt_id t).const_mul K)).continuousAt
        |>.continuousWithinAt |>.congr (fun _ _ ↦ rfl) rfl
    · intro t ht
      have h := (hG t (interior_subset ht)).fun_add ((hasDerivAt_id t).const_mul K)
      simp only [id, mul_one] at h
      exact h.hasDerivWithinAt
    · intro t ht; linarith [hG' t (interior_subset ht)]
  have hm2 : t₂ ∈ Icc t₁ t₃ := ⟨h12.le, h23.le⟩
  -- `L' ≤ G + e` and `L' ≥ G - e`
  have hLG : ∀ t ∈ Icc t₁ t₃, |(2 * b t + α t) / (a t + δ) - G t| ≤ e := by
    intro t ht
    have hp := hpos t ht
    have : (2 * b t + α t) / (a t + δ) - G t = α t / (a t + δ) := by
      simp only [G]; field_simp; ring
    rw [this, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have hA : δ ≤ a t + δ := by linarith [ha0 t ht]
    calc |α t| ≤ ηa := hα t ht
      _ = e * δ := by simp only [he]; field_simp
      _ ≤ e * (a t + δ) := mul_le_mul_of_nonneg_left hA he0
  -- `G τ ≤ G t₂ + K (t₂ - τ)` for `τ ≤ t₂`, and `G τ ≥ G t₂ - K (τ - t₂)` for `τ ≥ t₂`
  have hleft : L t₂ - L t₁ ≤ (G t₂ + K * (t₂ - t₁) + e) * (t₂ - t₁) := by
    refine sub_le_of_hasDerivAt_le h12.le (fun t ht ↦ hL t ⟨ht.1, ht.2.trans h23.le⟩) ?_
    intro t ht
    have ht' : t ∈ Icc t₁ t₃ := ⟨ht.1, ht.2.trans h23.le⟩
    have h1 := hmono ht' hm2 ht.2
    have h2 := (abs_le.mp (hLG t ht')).2
    simp only at h1
    nlinarith [ht.1]
  have hright : (G t₂ - K * (t₃ - t₂) - e) * (t₃ - t₂) ≤ L t₃ - L t₂ := by
    refine le_sub_of_le_hasDerivAt h23.le (fun t ht ↦ hL t ⟨h12.le.trans ht.1, ht.2⟩) ?_
    intro t ht
    have ht' : t ∈ Icc t₁ t₃ := ⟨h12.le.trans ht.1, ht.2⟩
    have h1 := hmono hm2 ht' ht.1
    have h2 := (abs_le.mp (hLG t ht')).1
    simp only at h1
    nlinarith [ht.2]
  -- combine
  set h₁ := t₂ - t₁
  set h₂ := t₃ - t₂
  have hh₁ : 0 < h₁ := by simp only [h₁]; linarith
  have hh₂ : 0 < h₂ := by simp only [h₂]; linarith
  have hT : t₃ - t₁ = h₁ + h₂ := by simp only [h₁, h₂]; ring
  rw [hT]
  have hθ : 1 - h₂ / (h₁ + h₂) = h₁ / (h₁ + h₂) := by field_simp; ring
  rw [hθ]
  have key : (h₁ + h₂) * L t₂ ≤ h₂ * L t₁ + h₁ * L t₃ +
      (h₁ + h₂) * ((h₁ + h₂) * (K * (h₁ + h₂) + 2 * e)) := by
    have e1 : h₂ * (L t₂ - L t₁) ≤ h₂ * ((G t₂ + K * h₁ + e) * h₁) :=
      mul_le_mul_of_nonneg_left hleft hh₂.le
    have e2 : h₁ * ((G t₂ - K * h₂ - e) * h₂) ≤ h₁ * (L t₃ - L t₂) :=
      mul_le_mul_of_nonneg_left hright hh₁.le
    have e3 : h₁ * h₂ * (K * (h₁ + h₂) + 2 * e) ≤
        (h₁ + h₂) * ((h₁ + h₂) * (K * (h₁ + h₂) + 2 * e)) := by
      have : 0 ≤ K * (h₁ + h₂) + 2 * e := by positivity
      have : h₁ * h₂ ≤ (h₁ + h₂) * (h₁ + h₂) := by nlinarith
      nlinarith
    nlinarith
  have hs : 0 < h₁ + h₂ := by linarith
  calc L t₂ = ((h₁ + h₂) * L t₂) / (h₁ + h₂) := by field_simp
    _ ≤ (h₂ * L t₁ + h₁ * L t₃ + (h₁ + h₂) * ((h₁ + h₂) * (K * (h₁ + h₂) + 2 * e))) /
        (h₁ + h₂) := div_le_div_of_nonneg_right key hs.le
    _ = _ := by field_simp; rfl

/-! ## Section 2: weighted half-space integrals and their radial derivative -/

open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D

variable {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The Euler operator centred at `P`: `Z_P f x = f' x (x - P) = (x - P) · ∇ f x`. -/
def eulerAt (P : 𝔼 n) (f : (𝔼 n) → ℝ) (x : 𝔼 n) : ℝ := fderiv ℝ f x (x - P)

/-- Weighted half-space integral `∫_{x_last > 0} w_s (x - P) F x`, `w_s y = (s² - |y|²)₊ / 2`. -/
def wInt (P : 𝔼 n) (s : ℝ) (F : (𝔼 n) → ℝ) : ℝ :=
  ∫ x in upperHalf n, ballWeight s (x - P) * F x

/-- Weighted face integral `∫_{x_last = 0} w_s (x - P) F x`. -/
def wFace (P : 𝔼 n) (s : ℝ) (F : (𝔼 n) → ℝ) : ℝ :=
  ∫ x', ballWeight s (face x' - P) * F (face x')

theorem ballWeight_eq_max {s : ℝ} (hs : 0 ≤ s) (y : 𝔼 n) :
    ballWeight s y = max (s ^ 2 - ‖y‖ ^ 2) 0 / 2 := by
  unfold ballWeight
  rcases le_total ‖y‖ s with h | h
  · rw [min_eq_left h, max_eq_left (by nlinarith [norm_nonneg y])]
  · rw [min_eq_right h, max_eq_right (by nlinarith)]; simp

theorem ballWeight_of_le {s : ℝ} {y : 𝔼 n} (h : ‖y‖ ≤ s) :
    ballWeight s y = (s ^ 2 - ‖y‖ ^ 2) / 2 := by
  simp [ballWeight, min_eq_left h]

theorem continuous_ballWeight_sub (P : 𝔼 n) (s : ℝ) :
    Continuous fun x : 𝔼 n ↦ ballWeight s (x - P) := by
  unfold ballWeight
  fun_prop

theorem ballWeight_sub_eq_zero {P x : 𝔼 n} {s : ℝ} (h : x ∉ closedBall P s) :
    ballWeight s (x - P) = 0 :=
  ballWeight_eq_zero (by simpa [mem_closedBall, dist_eq_norm] using h)

theorem integrable_ballWeight_mul (P : 𝔼 n) (s : ℝ) {F : (𝔼 n) → ℝ} (hF : Continuous F) :
    Integrable fun x ↦ ballWeight s (x - P) * F x :=
  ((continuous_ballWeight_sub P s).mul hF).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall P s) fun x hx ↦ by
      simp [ballWeight_sub_eq_zero hx])

/-- **Radial derivative of the weighted integral**: `d/ds ∫_H w_s F = s ∫_{H ∩ B̄_s} F`. -/
theorem hasDerivAt_wInt {P : 𝔼 n} {F : (𝔼 n) → ℝ} (hF : Continuous F) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun r ↦ wInt P r F) (s * ∫ x in upperHalf n ∩ closedBall P s, F x) s := by
  set μ := volume.restrict (upperHalf n)
  have hsph : ∀ᵐ x ∂μ, x ∉ sphere P s := ae_restrict_of_ae
    (measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere_of_ne_zero volume P hs.ne'))
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := μ) (x₀ := s)
    (F := fun r x ↦ ballWeight r (x - P) * F x)
    (F' := fun x ↦ s * (closedBall P s).indicator F x)
    (bound := fun x ↦ 4 * s * (closedBall P (2 * s)).indicator (fun x ↦ |F x|) x)
    (s := ball s (s / 2)) (ball_mem_nhds s (by positivity))
    (Eventually.of_forall fun r ↦ ((continuous_ballWeight_sub P r).mul hF).aestronglyMeasurable)
    (integrable_ballWeight_mul P s hF).integrableOn
    ((hF.aestronglyMeasurable.indicator measurableSet_closedBall).const_mul s)
    ?lip
    (((hF.abs.continuousOn.integrableOn_compact (isCompact_closedBall P (2 * s))
      ).integrable_indicator measurableSet_closedBall).const_mul (4 * s)).integrableOn
    ?diff
  case lip =>
    refine Eventually.of_forall fun x ↦ LipschitzOnWith.of_dist_le_mul fun r hr r' hr' ↦ ?_
    rw [mem_ball, Real.dist_eq, abs_lt] at hr hr'
    have hr0 : 0 ≤ r := by linarith
    have hr0' : 0 ≤ r' := by linarith
    rw [Real.coe_nnabs, Real.dist_eq, Real.dist_eq]
    by_cases hx : x ∈ closedBall P (2 * s)
    · rw [indicator_of_mem hx, ballWeight_eq_max hr0, ballWeight_eq_max hr0', ← sub_mul, abs_mul]
      have h1 : |max (r ^ 2 - ‖x - P‖ ^ 2) 0 / 2 - max (r' ^ 2 - ‖x - P‖ ^ 2) 0 / 2| ≤
          2 * s * |r - r'| := by
        rw [← sub_div, abs_div, abs_two]
        have := abs_max_sub_max_le_abs (r ^ 2 - ‖x - P‖ ^ 2) (r' ^ 2 - ‖x - P‖ ^ 2) 0
        have e : r ^ 2 - ‖x - P‖ ^ 2 - (r' ^ 2 - ‖x - P‖ ^ 2) = (r + r') * (r - r') := by ring
        rw [e, abs_mul, abs_of_nonneg (by linarith : 0 ≤ r + r')] at this
        have : (r + r') * |r - r'| ≤ 4 * s * |r - r'| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg (r - r')]
      have h2 : 0 ≤ 4 * s * |F x| := by positivity
      rw [abs_of_nonneg h2]
      calc _ ≤ 2 * s * |r - r'| * |F x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ 4 * s * |F x| * |r - r'| := by nlinarith [abs_nonneg (r - r'), abs_nonneg (F x)]
    · have hz : ∀ ρ, ρ < 2 * s → ballWeight ρ (x - P) = 0 := fun ρ hρ ↦
        ballWeight_sub_eq_zero fun h ↦ hx (closedBall_subset_closedBall hρ.le h)
      rw [hz r (by linarith), hz r' (by linarith)]
      simp only [zero_mul, sub_self, abs_zero]
      positivity
  case diff =>
    filter_upwards [hsph] with x hx
    rw [mem_sphere, dist_eq_norm] at hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have hev : (fun r ↦ ballWeight r (x - P) * F x) =ᶠ[𝓝 s]
          fun r ↦ (r ^ 2 - ‖x - P‖ ^ 2) / 2 * F x := by
        filter_upwards [lt_mem_nhds hlt] with r hr
        rw [ballWeight_of_le hr.le]
      have hd : HasDerivAt (fun r : ℝ ↦ (r ^ 2 - ‖x - P‖ ^ 2) / 2 * F x) (s * F x) s := by
        have := (((hasDerivAt_pow 2 s).sub_const (‖x - P‖ ^ 2)).div_const 2).mul_const (F x)
        convert this using 1; push_cast; ring
      rw [indicator_of_mem (by simpa [mem_closedBall, dist_eq_norm] using hlt.le)]
      exact hd.congr_of_eventuallyEq hev
    · have hev : (fun r ↦ ballWeight r (x - P) * F x) =ᶠ[𝓝 s] fun _ ↦ 0 := by
        filter_upwards [gt_mem_nhds hgt] with r hr
        rw [ballWeight_sub_eq_zero (by simpa [mem_closedBall, dist_eq_norm] using hr), zero_mul]
      rw [indicator_of_notMem (by simpa [mem_closedBall, dist_eq_norm] using hgt), mul_zero]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
  have h2 := key.2
  rw [integral_const_mul, integral_indicator measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall, inter_comm] at h2
  exact h2

theorem eulerAt_eq_sum (P : 𝔼 n) (h : (𝔼 n) → ℝ) (x : 𝔼 n) :
    eulerAt P h x = ∑ j, (x - P) j * fderiv ℝ h x (EuclideanSpace.single j 1) := by
  have hv : x - P = ∑ j, (x - P) j • EuclideanSpace.single j (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (x - P)
    simpa using this.symm
  unfold eulerAt
  conv_lhs => rw [hv]
  simp [map_sum, smul_eq_mul]

theorem norm_sq_eq_sum_coord (y : 𝔼 n) : ‖y‖ ^ 2 = ∑ j, y j * y j := by
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

theorem face_sub_last (P : 𝔼 n) (x' : Fin n → ℝ) :
    (face x' - P) (Fin.last n) = -P (Fin.last n) := by
  simp [face, slicePt_apply_self]

/-- **Weighted integration by parts on the half space.** For `F` of class `C¹` and `s > 0`,
`s² ∫_{H ∩ B̄_s(P)} F = (N + 2) ∫_H w_s F + ∫_H w_s Z_P F - P_last ∫_{face} w_s F`, `N = n + 1`. -/
theorem wInt_ibp {P : 𝔼 n} {F : (𝔼 n) → ℝ} (hF : ContDiff ℝ 1 F) {s : ℝ} (hs : 0 < s) :
    s ^ 2 * ∫ x in upperHalf n ∩ closedBall P s, F x =
      (n + 3) * wInt P s F + wInt P s (eulerAt P F) - P (Fin.last n) * wFace P s F := by
  classical
  set e : Fin (n + 1) → 𝔼 n := fun j ↦ EuclideanSpace.single j (1 : ℝ) with he
  set w : (𝔼 n) → ℝ := fun x ↦ ballWeight s (x - P) with hw_def
  set q : Fin (n + 1) → (𝔼 n) → ℝ := fun j x ↦ (x - P) j * F x with hq_def
  have hco j x : HasFDerivAt (fun x : 𝔼 n ↦ (x - P) j)
      (EuclideanSpace.proj j : (𝔼 n) →L[ℝ] ℝ) x := by
    have := ((EuclideanSpace.proj j : (𝔼 n) →L[ℝ] ℝ).hasFDerivAt (x := x)).sub_const (P j)
    simpa using this
  have hcoc j : ContDiff ℝ 1 (fun x : 𝔼 n ↦ (x - P) j) := by
    have : (fun x : 𝔼 n ↦ (x - P) j) = fun x ↦ (EuclideanSpace.proj j : (𝔼 n) →L[ℝ] ℝ) x - P j := by
      funext x; simp
    rw [this]; exact (ContinuousLinearMap.contDiff _).sub contDiff_const
  have hqc j : ContDiff ℝ 1 (q j) := (hcoc j).mul hF
  have hq' j x : fderiv ℝ (q j) x (e j) = F x + (x - P) j * fderiv ℝ F x (e j) := by
    have h := (hco j x).mul ((hF.differentiable one_ne_zero) x).hasFDerivAt
    rw [show q j = (fun x : 𝔼 n ↦ (x - P) j) * F from rfl, h.fderiv]
    simp [he]; ring
  have hwc : Continuous w := continuous_ballWeight_sub P s
  have hint j : Integrable fun x ↦
      ballWeight s (x - P) * fderiv ℝ (q j) x (EuclideanSpace.single j 1) -
      (closedBall P s).indicator (fun x ↦ (x - P) j * q j x) x := by
    refine Integrable.sub ?_ ?_
    · exact integrable_ballWeight_mul P s
        (((hqc j).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    · exact (((hcoc j).continuous.mul (hqc j).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall P s)).integrable_indicator measurableSet_closedBall
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
    integral_upperHalf_slice (P := P) hs (hqc j) j
  rw [Finset.sum_ite_eq' Finset.univ (Fin.last n), ite_eq_left (Finset.mem_univ _),
    ← integral_finsetSum _ fun j _ ↦ (hint j).integrableOn] at hsum
  have hpt : ∀ x ∈ upperHalf n, ∑ j, (ballWeight s (x - P) * fderiv ℝ (q j) x (e j) -
      (closedBall P s).indicator (fun x ↦ (x - P) j * q j x) x) =
      (n + 3) * (w x * F x) + w x * eulerAt P F x - s ^ 2 * (closedBall P s).indicator F x := by
    intro x _
    by_cases hB : x ∈ closedBall P s
    · have hle : ‖x - P‖ ≤ s := by simpa [mem_closedBall, dist_eq_norm] using hB
      simp only [indicator_of_mem hB, hq', hw_def, eulerAt_eq_sum]
      rw [ballWeight_of_le hle, norm_sq_eq_sum_coord, Finset.sum_sub_distrib]
      simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, hq_def]
      push_cast
      simp only [he]
      have h3 : ∑ i, (x - P) i * ((x - P) i * F x) = (∑ i, (x - P) i * (x - P) i) * F x := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h3]; ring
    · simp [indicator_of_notMem hB, hw_def, ballWeight_sub_eq_zero hB]
  rw [setIntegral_congr_fun measurableSet_upperHalf hpt] at hsum
  have hZc : Continuous (eulerAt P F) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply (continuous_id.sub continuous_const)
  have i1 : IntegrableOn (fun x ↦ (n + 3 : ℝ) * (w x * F x)) (upperHalf n) :=
    ((integrable_ballWeight_mul P s hF.continuous).const_mul _).integrableOn
  have i2 : IntegrableOn (fun x ↦ w x * eulerAt P F x) (upperHalf n) :=
    (integrable_ballWeight_mul P s hZc).integrableOn
  have i3 : IntegrableOn (fun x ↦ s ^ 2 * (closedBall P s).indicator F x) (upperHalf n) :=
    (((hF.continuous.continuousOn.integrableOn_compact (isCompact_closedBall P s)
      ).integrable_indicator measurableSet_closedBall).const_mul _).integrableOn
  have i12 : IntegrableOn (fun x ↦ (n + 3 : ℝ) * (w x * F x) + w x * eulerAt P F x)
      (upperHalf n) := i1.add i2
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    setIntegral_indicator measurableSet_closedBall] at hsum
  have hR : ∫ x', ballWeight s (face x' - P) * q (Fin.last n) (face x') =
      -P (Fin.last n) * wFace P s F := by
    simp only [hq_def, face_sub_last, wFace, ← integral_const_mul]
    congr 1; ext x'; ring
  rw [hR] at hsum
  simp only [wInt]
  linarith

/-! ## Section 3: the log-radius derivative, the Euler image, Cauchy–Schwarz -/

/-- The scaled weighted integral in the logarithmic radius `t = log s`:
`ã_F t = s^{-(N+2)} ∫_H w_s F`, `s = exp t`. -/
def wTilde (P : 𝔼 n) (F : (𝔼 n) → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(n + 3 : ℝ) * t) * wInt P (Real.exp t) F

/-- `d/dt ã_F = ã_{Z_P F} - P_last · s^{-(N+2)} ∫_{face} w_s F`. -/
theorem hasDerivAt_wTilde {P : 𝔼 n} {F : (𝔼 n) → ℝ} (hF : ContDiff ℝ 1 F) (t : ℝ) :
    HasDerivAt (wTilde P F) (wTilde P (eulerAt P F) t -
      Real.exp (-(n + 3 : ℝ) * t) * (P (Fin.last n) * wFace P (Real.exp t) F)) t := by
  have h1 : HasDerivAt (fun t ↦ Real.exp (-(n + 3 : ℝ) * t))
      (Real.exp (-(n + 3 : ℝ) * t) * (-(n + 3 : ℝ) * 1)) t :=
    (Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul _)
  have h2 :=
    (hasDerivAt_wInt (P := P) hF.continuous (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
  have hib := wInt_ibp (P := P) hF (Real.exp_pos t)
  have h : HasDerivAt (wTilde P F) _ t := h1.mul h2
  refine h.congr_deriv ?_
  rw [wTilde, show Real.exp t * (∫ x in upperHalf n ∩ closedBall P (Real.exp t), F x) * Real.exp t =
    Real.exp t ^ 2 * (∫ x in upperHalf n ∩ closedBall P (Real.exp t), F x) by ring, hib]
  ring

theorem eulerAt_eq_euler_comp (P : 𝔼 n) (u : (𝔼 n) → ℝ) :
    eulerAt P u = fun x ↦ euler (fun z ↦ u (P + z)) (-P + x) := by
  funext x
  simp only [eulerAt, euler, fderiv_comp_add_left, add_neg_cancel_left]
  congr 1; abel

theorem contDiff_eulerAt {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (eulerAt P u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_id.sub contDiff_const)

open Laplacian in
/-- `Z_P u` is harmonic where `u` is. -/
theorem laplacian_eulerAt_eq_zero {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {U : Set (𝔼 n)}
    (hU : IsOpen U) (hΔ : ∀ x ∈ U, Δ u x = 0) {x : 𝔼 n} (hx : x ∈ U) :
    Δ (eulerAt P u) x = 0 := by
  set v : (𝔼 n) → ℝ := fun z ↦ u (P + z)
  have hv : ContDiff ℝ ∞ v := hu.comp (contDiff_const.add contDiff_id)
  have hU' : IsOpen ((fun z ↦ P + z) ⁻¹' U) := hU.preimage (continuous_const.add continuous_id)
  have hΔv : ∀ z ∈ (fun z ↦ P + z) ⁻¹' U, Δ v z = 0 := fun z hz ↦ by
    rw [laplacian_comp_add_left]; exact hΔ _ hz
  rw [eulerAt_eq_euler_comp, laplacian_comp_add_left]
  exact laplacian_euler_eq_zero hv hU' hΔv (by simpa using hx)

theorem eulerAt_mul {P : 𝔼 n} {f g : (𝔼 n) → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (x : 𝔼 n) :
    eulerAt P (fun y ↦ f y * g y) x = eulerAt P f x * g x + f x * eulerAt P g x := by
  simp only [eulerAt, fderiv_fun_mul (hf x) (hg x)]
  simp; ring

theorem wInt_nonneg_of_sq (P : 𝔼 n) {s : ℝ} (hs : 0 ≤ s) (f : (𝔼 n) → ℝ) :
    0 ≤ wInt P s (fun x ↦ f x ^ 2) :=
  setIntegral_nonneg measurableSet_upperHalf fun _ _ ↦
    mul_nonneg (ballWeight_nonneg hs _) (sq_nonneg _)

theorem wInt_add (P : 𝔼 n) (s : ℝ) {F G : (𝔼 n) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    wInt P s (fun x ↦ F x + G x) = wInt P s F + wInt P s G := by
  simp only [wInt, mul_add]
  exact integral_add (integrable_ballWeight_mul P s hF).integrableOn
    (integrable_ballWeight_mul P s hG).integrableOn

theorem wInt_const_mul (P : 𝔼 n) (s c : ℝ) (F : (𝔼 n) → ℝ) :
    wInt P s (fun x ↦ c * F x) = c * wInt P s F := by
  simp only [wInt, ← integral_const_mul]
  congr 1; ext x; ring

/-- Cauchy–Schwarz for the weighted integral. -/
theorem wInt_sq_le (P : 𝔼 n) {s : ℝ} (hs : 0 ≤ s) {f g : (𝔼 n) → ℝ} (hf : Continuous f)
    (hg : Continuous g) :
    wInt P s (fun x ↦ f x * g x) ^ 2 ≤ wInt P s (fun x ↦ f x ^ 2) * wInt P s (fun x ↦ g x ^ 2) := by
  have hq : ∀ y : ℝ, 0 ≤ wInt P s (fun x ↦ g x ^ 2) * (y * y) +
      2 * wInt P s (fun x ↦ f x * g x) * y + wInt P s (fun x ↦ f x ^ 2) := by
    intro y
    have h0 := wInt_nonneg_of_sq P hs (fun x ↦ f x + y * g x)
    have e : (fun x ↦ (f x + y * g x) ^ 2) =
        fun x ↦ ((y * y) * g x ^ 2 + (2 * y) * (f x * g x)) + f x ^ 2 := by
      funext x; ring
    rw [e, wInt_add P s (F := fun x ↦ y * y * g x ^ 2 + 2 * y * (f x * g x))
      (G := fun x ↦ f x ^ 2) (by fun_prop) (by fun_prop),
      wInt_add P s (F := fun x ↦ y * y * g x ^ 2) (G := fun x ↦ 2 * y * (f x * g x))
      (by fun_prop) (by fun_prop), wInt_const_mul P s (y * y) (fun x ↦ g x ^ 2),
      wInt_const_mul P s (2 * y) (fun x ↦ f x * g x)] at h0
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

theorem ballWeight_le {s : ℝ} (y : 𝔼 n) : ballWeight s y ≤ s ^ 2 / 2 := by
  unfold ballWeight
  have := sq_nonneg (min ‖y‖ s)
  linarith

/-- `∫_H w_s f² ≤ (s² / 2) ∫_{H ∩ B̄_r} f²` for `s ≤ r`. -/
theorem wInt_sq_le_ball (P : 𝔼 n) {s r : ℝ} (hsr : s ≤ r) {f : (𝔼 n) → ℝ} (hf : Continuous f) :
    wInt P s (fun x ↦ f x ^ 2) ≤ s ^ 2 / 2 * ∫ x in upperHalf n ∩ closedBall P r, f x ^ 2 := by
  have hi : IntegrableOn (fun x ↦ (closedBall P r).indicator (fun x ↦ f x ^ 2) x) (upperHalf n) :=
    ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall P r)).integrable_indicator
      measurableSet_closedBall |>.integrableOn
  rw [← setIntegral_indicator measurableSet_closedBall, ← integral_const_mul]
  refine setIntegral_mono_on (integrable_ballWeight_mul P s (hf.pow 2)).integrableOn
    (hi.const_mul _) measurableSet_upperHalf fun x _ ↦ ?_
  by_cases hx : x ∈ closedBall P r
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (ballWeight_le _) (sq_nonneg _)
  · rw [indicator_of_notMem hx, mul_zero,
      ballWeight_sub_eq_zero (fun h ↦ hx (closedBall_subset_closedBall hsr h)), zero_mul]

/-! ## Section 4: the Green defect and its weighted bound -/

/-- The unit normal coordinate vector `e_last`. -/
def eLast (n : ℕ) : 𝔼 n := EuclideanSpace.single (Fin.last n) (1 : ℝ)

/-- The Green defect `u Z_P² u - (Z_P u)²`, whose half-ball integral is a face flux. -/
def greenDefect (P : 𝔼 n) (u : (𝔼 n) → ℝ) (x : 𝔼 n) : ℝ :=
  u x * eulerAt P (eulerAt P u) x - eulerAt P u x ^ 2

/-- The Cauchy-data flux `u ∂ₙ(Z_P u) - Z_P u ∂ₙ u` (on the face it involves only the
Cauchy data of `u` and their tangential derivatives). -/
def greenFlux (P : 𝔼 n) (u : (𝔼 n) → ℝ) (x : 𝔼 n) : ℝ :=
  u x * fderiv ℝ (eulerAt P u) x (eLast n) - eulerAt P u x * fderiv ℝ u x (eLast n)

theorem continuous_greenDefect {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous (greenDefect P u) :=
  (hu.continuous.mul (contDiff_eulerAt (contDiff_eulerAt hu)).continuous).sub
    ((contDiff_eulerAt hu).continuous.pow 2)

open Laplacian in
/-- The half-ball integral of the Green defect is the weighted face flux (piece a1). -/
theorem setIntegral_greenDefect {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hΔ : ∀ x ∈ upperHalf n ∩ ball P R, Δ u x = 0) {σ : ℝ} (hσ : 0 < σ) (hσR : σ < R) :
    ∫ x in upperHalf n ∩ closedBall P σ, greenDefect P u x = wFace P σ (greenFlux P u) := by
  have hU : IsOpen (upperHalf n ∩ ball P R) :=
    (isOpen_lt continuous_const (by fun_prop)).inter isOpen_ball
  have hsub : upperHalf n ∩ closedBall P σ ⊆ upperHalf n ∩ ball P R :=
    inter_subset_inter_right _ (closedBall_subset_ball hσR)
  have h := integral_halfBall_euler_green (P := P) hσ
    ((contDiff_eulerAt (P := P) hu).of_le (by simp)) (hu.of_le (by simp))
    (fun x hx ↦ laplacian_eulerAt_eq_zero hu hU hΔ (hsub hx)) (fun x hx ↦ hΔ x (hsub hx))
  refine Eq.trans ?_ h
  refine setIntegral_congr_fun ((measurableSet_upperHalf).inter measurableSet_closedBall) ?_
  intro x _
  simp only [greenDefect, eulerAt]; ring

open Laplacian in
/-- **Weighted Green bound.** If the face flux is at most `η` on every half ball of radius
`σ ≤ s`, then `|∫_H w_s (u Z² u - (Z u)²)| ≤ s² η`. -/
theorem abs_wInt_greenDefect_le {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hΔ : ∀ x ∈ upperHalf n ∩ ball P R, Δ u x = 0) {s η : ℝ} (hs : 0 < s) (hsR : s < R)
    (hΓ : ∀ σ ∈ Ioc 0 s, |wFace P σ (greenFlux P u)| ≤ η) :
    |wInt P s (greenDefect P u)| ≤ s ^ 2 * η := by
  set D := greenDefect P u
  have hD : Continuous D := continuous_greenDefect hu
  have hη : 0 ≤ η := (abs_nonneg _).trans (hΓ s ⟨hs, le_rfl⟩)
  set C := ∫ x in upperHalf n ∩ closedBall P s, |D x|
  have hC : 0 ≤ C := setIntegral_nonneg ((measurableSet_upperHalf).inter measurableSet_closedBall)
    fun _ _ ↦ abs_nonneg _
  have hder : ∀ σ ∈ Ioc 0 s, HasDerivAt (fun r ↦ wInt P r D) (σ * wFace P σ (greenFlux P u)) σ :=
    fun σ hσ ↦ by
      have := hasDerivAt_wInt (P := P) hD hσ.1
      rwa [setIntegral_greenDefect hu hΔ hσ.1 (hσ.2.trans_lt hsR)] at this
  have hsmall : ∀ r ∈ Ioc 0 s, |wInt P r D| ≤ r ^ 2 / 2 * C := by
    intro r hr
    have hi : Integrable (fun x ↦ r ^ 2 / 2 * (closedBall P s).indicator (fun x ↦ |D x|) x)
        (volume.restrict (upperHalf n)) :=
      (((hD.abs.continuousOn.integrableOn_compact (isCompact_closedBall P s)).integrable_indicator
        measurableSet_closedBall).const_mul _).integrableOn
    have h := norm_integral_le_of_norm_le (f := fun x ↦ ballWeight r (x - P) * D x) hi
      (Eventually.of_forall fun x ↦ ?_)
    · rw [integral_const_mul, setIntegral_indicator measurableSet_closedBall,
        Real.norm_eq_abs] at h
      exact h
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ballWeight_nonneg hr.1.le _)]
      by_cases hx : x ∈ closedBall P s
      · rw [indicator_of_mem hx]
        exact mul_le_mul_of_nonneg_right (ballWeight_le _) (abs_nonneg _)
      · rw [indicator_of_notMem hx, mul_zero,
          ballWeight_sub_eq_zero (fun h ↦ hx (closedBall_subset_closedBall hr.2 h)), zero_mul]
  have hall : ∀ r ∈ Ioo 0 s, |wInt P s D| ≤ s ^ 2 * η + r ^ 2 * C := by
    intro r hr
    have hsub : Icc r s ⊆ Ioc 0 s := fun σ hσ ↦ ⟨hr.1.trans_le hσ.1, hσ.2⟩
    have hup := sub_le_of_hasDerivAt_le (m := s * η) hr.2.le (fun σ hσ ↦ hder σ (hsub hσ))
      (fun σ hσ ↦ by
        have h1 := (abs_le.mp (hΓ σ (hsub hσ))).2
        have hσ0 : 0 < σ := (hsub hσ).1
        nlinarith [hσ.2])
    have hlo := le_sub_of_le_hasDerivAt (m := -(s * η)) hr.2.le (fun σ hσ ↦ hder σ (hsub hσ))
      (fun σ hσ ↦ by
        have h1 := (abs_le.mp (hΓ σ (hsub hσ))).1
        have hσ0 : 0 < σ := (hsub hσ).1
        nlinarith [hσ.2])
    have hr0 := abs_le.mp (hsmall r ⟨hr.1, hr.2.le⟩)
    rw [abs_le]
    constructor <;> nlinarith [hr.1, hr.2]
  have hlim : Tendsto (fun r : ℝ ↦ s ^ 2 * η + r ^ 2 * C) (𝓝[>] 0) (𝓝 (s ^ 2 * η)) := by
    have : Continuous fun r : ℝ ↦ s ^ 2 * η + r ^ 2 * C := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (Filter.mem_of_superset (Ioo_mem_nhdsGT hs) fun r hr ↦ hall r hr)

/-! ## Section 5: the half-ball three-ball inequality with a Cauchy-data error -/

/-- The scaled weighted half-ball mean `r^{-(N+2)} ∫_{x_last > 0} w_r (x - P) u²`, `N = n + 1`. -/
def halfBallMean (P : 𝔼 n) (u : (𝔼 n) → ℝ) (r : ℝ) : ℝ :=
  (r ^ (n + 3))⁻¹ * wInt P r (fun x ↦ u x ^ 2)

/-- The explicit additive error of `halfBall_three_ball` (logarithmic scale). -/
def halfBallError (n : ℕ) (r₁ r₃ η M δ : ℝ) : ℝ :=
  (Real.log r₃ - Real.log r₁) *
    ((2 * ((r₁ ^ (n + 3))⁻¹ * ((r₃ ^ 2 + 1) * η)) / δ +
        2 * ((r₁ ^ (n + 3))⁻¹ * (r₃ ^ 2 * M)) * ((r₁ ^ (n + 3))⁻¹ * η) / δ ^ 2) *
      (Real.log r₃ - Real.log r₁) + 2 * ((r₁ ^ (n + 3))⁻¹ * η / δ))

theorem exp_neg_mul_eq (t : ℝ) : Real.exp (-(n + 3 : ℝ) * t) = (Real.exp t ^ (n + 3))⁻¹ := by
  rw [neg_mul, Real.exp_neg, ← Real.exp_nat_mul]; push_cast; ring_nf

theorem wTilde_log (P : 𝔼 n) (F : (𝔼 n) → ℝ) {r : ℝ} (hr : 0 < r) :
    wTilde P F (Real.log r) = (r ^ (n + 3))⁻¹ * wInt P r F := by
  rw [wTilde, exp_neg_mul_eq, Real.exp_log hr]

open Laplacian in
/-- **Half-ball three-ball inequality with a Cauchy-data error (AH89 rung 2, piece a2).**
`H = {x_last > 0}`, `P` any point (in the application `P` lies below the face, `P_last = -d`),
`u` smooth with `Δ u = 0` on `H ∩ B(P, R)`, `0 < r₁ < r₂ < r₃ < R`, and
`m(r) = r^{-(N+2)} ∫_H (r² - |x - P|²)₊/2 · u²`. Assume the a priori bounds
`∫_{H ∩ B̄_{r₃}} u² ≤ M`, `∫_{H ∩ B̄_{r₃}} (Z_P u)² ≤ M`, and that the three face integrals
(which involve only the Cauchy data of `u` on the face and their tangential derivatives) are
at most `η`:
`|P_last ∫_{face} w_s u²|`, `|P_last ∫_{face} w_s u Z_P u|` for `s ∈ [r₁, r₃]`, and
`|∫_{face} w_σ (u ∂ₙ Z_P u - Z_P u ∂ₙ u)|` for `σ ∈ (0, r₃]`. Then for every `δ > 0`,
`log (m r₂ + δ) ≤ θ log (m r₁ + δ) + (1 - θ) log (m r₃ + δ) + halfBallError n r₁ r₃ η M δ`,
`θ = log (r₃ / r₂) / log (r₃ / r₁)`. With `η = 0` and `δ → 0` this is the exact three-ball
inequality; with `δ ≍ √η` the error is `O(1)` and the bound is of Hölder type in `η`. -/
theorem halfBall_three_ball {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hΔ : ∀ x ∈ upperHalf n ∩ ball P R, Δ u x = 0) {r₁ r₂ r₃ η M δ : ℝ} (h1 : 0 < r₁)
    (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h3 : r₃ < R) (hδ : 0 < δ)
    (hM₀ : ∫ x in upperHalf n ∩ closedBall P r₃, u x ^ 2 ≤ M)
    (hM₁ : ∫ x in upperHalf n ∩ closedBall P r₃, eulerAt P u x ^ 2 ≤ M)
    (hΦ₀ : ∀ s ∈ Icc r₁ r₃, |P (Fin.last n) * wFace P s (fun x ↦ u x ^ 2)| ≤ η)
    (hΦ₁ : ∀ s ∈ Icc r₁ r₃, |P (Fin.last n) * wFace P s (fun x ↦ u x * eulerAt P u x)| ≤ η)
    (hΓ : ∀ σ ∈ Ioc 0 r₃, |wFace P σ (greenFlux P u)| ≤ η) :
    Real.log (halfBallMean P u r₂ + δ) ≤
      threeBallExponent r₁ r₂ r₃ * Real.log (halfBallMean P u r₁ + δ) +
        (1 - threeBallExponent r₁ r₂ r₃) * Real.log (halfBallMean P u r₃ + δ) +
        halfBallError n r₁ r₃ η M δ := by
  have h2 : 0 < r₂ := h1.trans h12
  have hr3 : 0 < r₃ := h2.trans h23
  set Zu := eulerAt P u with hZu_def
  have hZ : ContDiff ℝ ∞ Zu := contDiff_eulerAt hu
  have hud : Differentiable ℝ u := hu.differentiable (by simp)
  have hZd : Differentiable ℝ Zu := hZ.differentiable (by simp)
  have huc : Continuous u := hu.continuous
  have hZc : Continuous Zu := hZ.continuous
  set κ := (r₁ ^ (n + 3))⁻¹ with hκ
  set ex : ℝ → ℝ := fun t ↦ Real.exp (-(n + 3 : ℝ) * t) with hex
  set a := wTilde P (fun x ↦ u x ^ 2)
  set b := wTilde P (fun x ↦ u x * Zu x)
  set c := wTilde P (fun x ↦ Zu x ^ 2)
  set α : ℝ → ℝ := fun t ↦ -(ex t * (P (Fin.last n) * wFace P (Real.exp t) (fun x ↦ u x ^ 2)))
  set β : ℝ → ℝ := fun t ↦ ex t * wInt P (Real.exp t) (greenDefect P u) -
    ex t * (P (Fin.last n) * wFace P (Real.exp t) (fun x ↦ u x * Zu x))
  set t₁ := Real.log r₁
  set t₂ := Real.log r₂
  set t₃ := Real.log r₃
  have hts : ∀ t ∈ Icc t₁ t₃, Real.exp t ∈ Icc r₁ r₃ := fun t ht ↦
    ⟨by rw [← Real.exp_log h1]; exact Real.exp_le_exp.mpr ht.1,
     by rw [← Real.exp_log hr3]; exact Real.exp_le_exp.mpr ht.2⟩
  have hex_le : ∀ t ∈ Icc t₁ t₃, ex t ≤ κ := fun t ht ↦ by
    simp only [hex, exp_neg_mul_eq, hκ]
    exact inv_anti₀ (pow_pos h1 _) (pow_le_pow_left₀ h1.le (hts t ht).1 _)
  have hex_pos : ∀ t, 0 < ex t := fun t ↦ Real.exp_pos _
  -- derivative of `a`
  have ha : ∀ t ∈ Icc t₁ t₃, HasDerivAt a (2 * b t + α t) t := by
    intro t _
    have h := hasDerivAt_wTilde (P := P) (F := fun x ↦ u x ^ 2) ((hu.pow 2).of_le (by simp)) t
    refine h.congr_deriv ?_
    have hE : eulerAt P (fun x ↦ u x ^ 2) = fun x ↦ 2 * (u x * Zu x) := by
      funext x
      have := eulerAt_mul (P := P) hud hud x
      simp only [sq]; rw [this]; ring
    rw [hE]
    simp only [wTilde, wInt_const_mul, α, b, ex]
    ring
  -- derivative of `b`
  have hb : ∀ t ∈ Icc t₁ t₃, HasDerivAt b (2 * c t + β t) t := by
    intro t _
    have h := hasDerivAt_wTilde (P := P) (F := fun x ↦ u x * Zu x) ((hu.mul hZ).of_le (by simp)) t
    refine h.congr_deriv ?_
    have hE : eulerAt P (fun x ↦ u x * Zu x) = fun x ↦ 2 * Zu x ^ 2 + greenDefect P u x := by
      funext x
      rw [eulerAt_mul (P := P) hud hZd x, greenDefect]
      ring
    rw [hE, wTilde, wInt_add P _ (F := fun x ↦ 2 * Zu x ^ 2) (by fun_prop)
      (continuous_greenDefect hu), wInt_const_mul]
    simp only [β, c, wTilde, ex]
    ring
  have ha0 : ∀ t ∈ Icc t₁ t₃, 0 ≤ a t := fun t _ ↦
    mul_nonneg (Real.exp_pos _).le (wInt_nonneg_of_sq P (Real.exp_pos t).le u)
  have hc0 : ∀ t ∈ Icc t₁ t₃, 0 ≤ c t := fun t _ ↦
    mul_nonneg (Real.exp_pos _).le (wInt_nonneg_of_sq P (Real.exp_pos t).le Zu)
  have hcs : ∀ t ∈ Icc t₁ t₃, b t ^ 2 ≤ a t * c t := by
    intro t _
    have h := wInt_sq_le P (Real.exp_pos t).le huc hZc
    have he := (hex_pos t).le
    simp only [a, b, c, wTilde]
    rw [mul_pow]
    calc _ ≤ ex t ^ 2 * (wInt P (Real.exp t) (fun x ↦ u x ^ 2) *
          wInt P (Real.exp t) (fun x ↦ Zu x ^ 2)) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hα : ∀ t ∈ Icc t₁ t₃, |α t| ≤ κ * η := by
    intro t ht
    simp only [α, abs_neg, abs_mul, abs_of_pos (hex_pos t)]
    rw [← abs_mul]
    exact mul_le_mul (hex_le t ht) (hΦ₀ _ (hts t ht)) (abs_nonneg _) (by positivity)
  have hβ : ∀ t ∈ Icc t₁ t₃, |β t| ≤ κ * ((r₃ ^ 2 + 1) * η) := by
    intro t ht
    have hs := hts t ht
    have hD := abs_wInt_greenDefect_le (P := P) hu hΔ (Real.exp_pos t) (hs.2.trans_lt h3)
      (η := η) fun σ hσ ↦ hΓ σ ⟨hσ.1, hσ.2.trans hs.2⟩
    have hs2 : Real.exp t ^ 2 ≤ r₃ ^ 2 := pow_le_pow_left₀ (Real.exp_pos t).le hs.2 2
    have hη : 0 ≤ η := (abs_nonneg _).trans (hΓ r₃ ⟨hr3, le_rfl⟩)
    have h1' := hΦ₁ _ hs
    have hsum : |wInt P (Real.exp t) (greenDefect P u) -
        P (Fin.last n) * wFace P (Real.exp t) (fun x ↦ u x * Zu x)| ≤ (r₃ ^ 2 + 1) * η := by
      refine (abs_sub _ _).trans ?_
      nlinarith
    simp only [β]
    rw [← mul_sub, abs_mul, abs_of_pos (hex_pos t)]
    exact mul_le_mul (hex_le t ht) hsum (abs_nonneg _) (by positivity)
  have hM0 : 0 ≤ M := (setIntegral_nonneg ((measurableSet_upperHalf).inter measurableSet_closedBall)
    fun _ _ ↦ sq_nonneg _).trans hM₀
  have hAup : ∀ t ∈ Icc t₁ t₃, ∀ f : (𝔼 n) → ℝ, Continuous f →
      ∫ x in upperHalf n ∩ closedBall P r₃, f x ^ 2 ≤ M →
      wTilde P (fun x ↦ f x ^ 2) t ≤ κ * (r₃ ^ 2 * M) := by
    intro t ht f hf hfM
    have hs := hts t ht
    have h := wInt_sq_le_ball P hs.2 hf
    have hI : 0 ≤ ∫ x in upperHalf n ∩ closedBall P r₃, f x ^ 2 :=
      setIntegral_nonneg ((measurableSet_upperHalf).inter measurableSet_closedBall)
        fun _ _ ↦ sq_nonneg _
    have hs2 : Real.exp t ^ 2 ≤ r₃ ^ 2 := pow_le_pow_left₀ (Real.exp_pos t).le hs.2 2
    have hW : wInt P (Real.exp t) (fun x ↦ f x ^ 2) ≤ r₃ ^ 2 * M := by
      refine h.trans ?_
      have : 0 ≤ Real.exp t ^ 2 := sq_nonneg _
      nlinarith
    have hW0 := wInt_nonneg_of_sq P (Real.exp_pos t).le f
    exact mul_le_mul (hex_le t ht) hW hW0 (by positivity)
  have hB : ∀ t ∈ Icc t₁ t₃, |b t| ≤ κ * (r₃ ^ 2 * M) := by
    intro t ht
    have hX : 0 ≤ κ * (r₃ ^ 2 * M) := by positivity
    have h1' := hAup t ht u huc hM₀
    have h2' := hAup t ht Zu hZc hM₁
    have := hcs t ht
    have hsq : b t ^ 2 ≤ (κ * (r₃ ^ 2 * M)) ^ 2 := by
      nlinarith [ha0 t ht, hc0 t ht]
    exact abs_le_of_sq_le_sq' hsq hX |> fun h ↦ abs_le.mpr h
  have hmain := log_three_point_of_perturbed (Real.log_lt_log h1 h12) (Real.log_lt_log h2 h23) hδ
    ha hb ha0 hc0 hcs hα hβ hB
  have hθ : (t₃ - t₂) / (t₃ - t₁) = threeBallExponent r₁ r₂ r₃ := by
    rw [threeBallExponent, Real.log_div hr3.ne' h2.ne', Real.log_div hr3.ne' h1.ne']
  rw [hθ] at hmain
  simp only [a, wTilde_log P _ h1, wTilde_log P _ h2, wTilde_log P _ hr3] at hmain
  exact hmain

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D
