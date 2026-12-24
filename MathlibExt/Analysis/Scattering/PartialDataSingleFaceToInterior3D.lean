/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallHolder3D

/-!
# From face Cauchy data to an interior ball: a Hölder rate in `ε` (AH89, rung 2, piece b1)

Piece b of AH89 rung 2 must turn the half-ball estimate `halfBall_holder_of_cauchy` (piece a3)
into the loss hypothesis `hloss` of `PartialDataSingleFaceLogLog3D` (piece c). This file is the
harmonic-analysis half of that step, **b1**; it is Mathlib-only and states every constant.

## Main results

* `halfBall_holder_rate`: choose `r₁ = d + √ε` and `δ = √ε` in piece a3 (`P_last = -d < 0`).
  The cap of `H ∩ B̄_{r₁}` has height `√ε`, so `capMean ≲ ε²`; `η/δ, η/δ² ≲ 1`, so the error
  exponent stays bounded; `θ(r₁) ≥ θ₀ = log (r₃/r₂) / log (r₃/d)`. Result:
  `∫_{H ∩ B̄_ρ} u² ≤ faceHolderConst · ε^{θ₀/2}`.
* `harmonic_chain`: propagation of smallness along a chain of balls of radius `ρ` (centres `ρ`
  apart, harmonic on `B(x_i, 4ρ)`) by the rung-1 three-ball inequality with radii `ρ, 2ρ, 3ρ`:
  `∫_{B̄(x_k, ρ)} u² ≤ δ₀^{θ^k} M^{1-θ^k}`, `θ = log (3/2) / log 3`.
* `face_to_interior_holder`: the two composed, from the face Cauchy data to any interior ball
  reached by a chain: `C^t M'^{1-t} ε^{θ₀ t / 2}`, `t = θ^k`.
* `rpow_le_log_rate`, `holder_le_log_loss`: `A ε^τ ≤ A (μ/(τ e))^μ (log (1/ε))^{-μ}`, the
  `lossDist` shape of piece c (`lossDist C₁ μ ε = C₁ (log (1/ε))^{-μ}`), for every `μ > 0`.
  Because the propagation target is a fixed interior set, the loss is Hölder, which is stronger
  than the log-type loss piece c assumes.
* `harmonic_chain_ae` (b2, link 4): the chain bound for a function that is only a.e. equal, on
  each ball of the chain, to a smooth harmonic representative (one per slab of the collar);
  `dist_straightChain_le`, `straightChain_mem_segment`: straight chains `a + (i/k)(b - a)`.
* `frame_path`, `frame_chain` (b2, link 4 geometry): every point of the cubic frame
  `frameSet r m = {r ≤ ‖x‖_∞ ≤ m}` is joined to `(m, 0, 0)` by four segments inside the frame, so
  smallness on the ball at `(m, 0, 0)` reaches every `ρ`-ball centred in the frame in `4 N` steps
  (`4 m ≤ N ρ`): `δ₀^{θ^{4N}} M^{1-θ^{4N}}`.

## Not in this file (piece b2, needed before `hloss` is proved)

The DtN-difference shell estimate is in `PartialDataSingleFaceShellDtN3D`. Still to do: smooth
representatives of `w` near the measured face (slab sine series) and on interior balls (Weyl's
lemma), weak→pointwise face data, the transport of the face data to `halfBall_holder_rate`'s
coordinates, and the assembly with `holder_le_log_loss`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallHolder3D

/-! ## Section 1: Hölder rate implies the log-type loss -/

/-- `x^μ e^{-x} ≤ (μ/e)^μ` for `x ≥ 0`, `μ > 0`. -/
theorem rpow_mul_exp_neg_le {x μ : ℝ} (hx : 0 ≤ x) (hμ : 0 < μ) :
    x ^ μ * Real.exp (-x) ≤ (μ / Real.exp 1) ^ μ := by
  have h1 : x / μ ≤ Real.exp (x / μ - 1) := by
    have := Real.add_one_le_exp (x / μ - 1); linarith
  have h2 : (x / μ) ^ μ ≤ Real.exp (x / μ - 1) ^ μ :=
    Real.rpow_le_rpow (by positivity) h1 hμ.le
  rw [← Real.exp_mul, Real.div_rpow hx hμ.le] at h2
  have he : Real.exp ((x / μ - 1) * μ) = Real.exp x * Real.exp (-μ) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  rw [he, div_le_iff₀ (by positivity)] at h2
  rw [Real.div_rpow hμ.le (Real.exp_pos 1).le, ← Real.exp_mul, one_mul, le_div_iff₀ (by positivity)]
  have hex := Real.exp_pos x
  calc x ^ μ * Real.exp (-x) * Real.exp μ
      = x ^ μ * (Real.exp (-x) * Real.exp μ) := by ring
    _ ≤ Real.exp x * Real.exp (-μ) * μ ^ μ * (Real.exp (-x) * Real.exp μ) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = μ ^ μ := by
        rw [show Real.exp x * Real.exp (-μ) * μ ^ μ * (Real.exp (-x) * Real.exp μ) =
          μ ^ μ * ((Real.exp x * Real.exp (-x)) * (Real.exp μ * Real.exp (-μ))) by ring,
          ← Real.exp_add, ← Real.exp_add]; simp

/-- **A Hölder rate is a log-type loss.** For `0 < ε < 1`, `τ, μ > 0`:
`ε^τ ≤ (μ / (τ e))^μ · (log (1/ε))^{-μ}`. -/
theorem rpow_le_log_rate {ε τ μ : ℝ} (hε : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) (hμ : 0 < μ) :
    ε ^ τ ≤ (μ / (τ * Real.exp 1)) ^ μ * Real.log (1 / ε) ^ (-μ) := by
  set ℓ := Real.log (1 / ε)
  have hℓ : 0 < ℓ := Real.log_pos (by rw [one_div]; exact one_lt_inv_iff₀.mpr ⟨hε, hε1⟩)
  have hεe : ε ^ τ = Real.exp (-(τ * ℓ)) := by
    rw [Real.rpow_def_of_pos hε]; congr 1
    simp only [ℓ, one_div, Real.log_inv]; ring
  have key := rpow_mul_exp_neg_le (mul_pos hτ hℓ).le hμ
  rw [Real.mul_rpow hτ.le hℓ.le] at key
  rw [hεe, Real.rpow_neg hℓ.le, Real.div_rpow hμ.le (by positivity),
    Real.mul_rpow hτ.le (Real.exp_pos 1).le]
  have hτμ : 0 < τ ^ μ := Real.rpow_pos_of_pos hτ μ
  have hℓμ : 0 < ℓ ^ μ := Real.rpow_pos_of_pos hℓ μ
  rw [Real.div_rpow hμ.le (Real.exp_pos 1).le] at key
  rw [le_div_iff₀ (Real.rpow_pos_of_pos (Real.exp_pos 1) μ)] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ hℓμ]
  calc Real.exp (-(τ * ℓ)) * (τ ^ μ * Real.exp 1 ^ μ) * ℓ ^ μ
      = τ ^ μ * ℓ ^ μ * Real.exp (-(τ * ℓ)) * Real.exp 1 ^ μ := by ring
    _ ≤ μ ^ μ := key

/-! ## Section 2: chains of balls -/

section Chain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The three-ball exponent of the radii `ρ, 2ρ, 3ρ`: `log (3/2) / log 3`. -/
def chainExponent : ℝ := threeBallExponent 1 2 3

theorem threeBallExponent_scale {ρ : ℝ} (hρ : 0 < ρ) :
    threeBallExponent ρ (2 * ρ) (3 * ρ) = chainExponent := by
  simp only [chainExponent, threeBallExponent]
  congr 2 <;> field_simp

theorem chainExponent_mem : 0 < chainExponent ∧ chainExponent < 1 :=
  threeBallExponent_mem one_pos one_lt_two (by norm_num)

theorem rpow_chain_step {δ₀ M t θ : ℝ} (hδ₀ : 0 ≤ δ₀) (hM : 0 ≤ M) (ht : t ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    (δ₀ ^ t * M ^ (1 - t)) ^ θ * M ^ (1 - θ) = δ₀ ^ (t * θ) * M ^ (1 - t * θ) := by
  rw [Real.mul_rpow (Real.rpow_nonneg hδ₀ _) (Real.rpow_nonneg hM _), ← Real.rpow_mul hδ₀,
    ← Real.rpow_mul hM, mul_assoc, ← Real.rpow_add' hM]
  · ring_nf
  · nlinarith

theorem integrableOn_sq_closedBall {u : E → ℝ} (hu : Continuous u) (x : E)
    (r : ℝ) : IntegrableOn (fun y ↦ u y ^ 2) (closedBall x r) volume :=
  (hu.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall x r)

open Laplacian in
/-- **Propagation of smallness along a chain of balls.** Let `Δ u = 0` on each `B(x_i, 4ρ)`,
consecutive centres at distance `≤ ρ`, `∫_{B̄(x_i, 3ρ)} u² ≤ M` for `i < k`, and
`∫_{B̄(x_0, ρ)} u² ≤ δ₀`. Then `∫_{B̄(x_k, ρ)} u² ≤ δ₀^{θ^k} M^{1-θ^k}`,
`θ = chainExponent = log (3/2) / log 3`. -/
theorem harmonic_chain {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {ρ M δ₀ : ℝ} (hρ : 0 < ρ)
    (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀) (x : ℕ → E) :
    ∀ k : ℕ, (∀ i < k, ∀ y ∈ ball (x i) (4 * ρ), Δ u y = 0) →
      (∀ i < k, dist (x (i + 1)) (x i) ≤ ρ) →
      (∀ i < k, ∫ y in closedBall (x i) (3 * ρ), u y ^ 2 ≤ M) →
      (∫ y in closedBall (x 0) ρ, u y ^ 2 ≤ δ₀) →
      ∫ y in closedBall (x k) ρ, u y ^ 2 ≤
        δ₀ ^ (chainExponent ^ k) * M ^ (1 - chainExponent ^ k) := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  intro k
  induction k with
  | zero =>
    intro _ _ _ h0
    simpa using h0
  | succ k ih =>
    intro hΔ hstep hbig h0
    have hD := ih (fun i hi ↦ hΔ i (by omega)) (fun i hi ↦ hstep i (by omega))
      (fun i hi ↦ hbig i (by omega)) h0
    have hsub : closedBall (x (k + 1)) ρ ⊆ closedBall (x k) (2 * ρ) := by
      intro y hy
      rw [mem_closedBall] at hy ⊢
      linarith [dist_triangle y (x (k + 1)) (x k), hstep k (by omega)]
    have hmono : ∫ y in closedBall (x (k + 1)) ρ, u y ^ 2 ≤
        ∫ y in closedBall (x k) (2 * ρ), u y ^ 2 :=
      setIntegral_mono_set (integrableOn_sq_closedBall hu.continuous _ _)
        (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hsub)
    have hprop := harmonic_propagation_of_smallness hu (R := 4 * ρ) (r₁ := ρ) (r₂ := 2 * ρ)
      (r₃ := 3 * ρ)
      (hΔ k (by omega))
      hρ (by linarith) (by linarith) (by linarith) hD (hbig k (by omega))
    rw [threeBallExponent_scale hρ] at hprop
    refine hmono.trans (hprop.trans (le_of_eq ?_))
    rw [rpow_chain_step hδ₀ hM (pow_le_one₀ hθ0.le hθ1.le) hθ0.le hθ1, pow_succ]

end Chain

/-! ## Section 3: choosing `r₁` and `δ` in terms of `ε` -/

variable {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

/-- `cauchyEta n r₃ d ε K ≤ etaConst n r₃ d K · ε` for `ε ≤ 1`. -/
def etaConst (n : ℕ) (r₃ d K : ℝ) : ℝ := r₃ ^ 2 / 2 * (2 * r₃) ^ n * (d * (1 + K) + 2 * K)

/-- Bound for `halfBallError` once `r₁ ≥ d`, `η ≤ c ε`, `δ = √ε`. -/
def errConst (n : ℕ) (d r₃ c M : ℝ) : ℝ :=
  (Real.log r₃ - Real.log d) *
    ((2 * (d ^ (n + 3))⁻¹ * (r₃ ^ 2 + 1) * c + 2 * (d ^ (n + 3))⁻¹ * (r₃ ^ 2 * M) *
        (d ^ (n + 3))⁻¹ * c) * (Real.log r₃ - Real.log d) + 2 * (d ^ (n + 3))⁻¹ * c)

/-- `capMean ≤ capConst · ε²` for the cap of height `√ε`. -/
def capConst (n : ℕ) (d K V : ℝ) : ℝ := (d ^ (n + 1))⁻¹ / 2 * ((2 + K) ^ 2 * V)

/-- The constant of `halfBall_holder_rate`. -/
def faceHolderConst (n : ℕ) (d r₂ r₃ ρ K M V : ℝ) : ℝ :=
  2 * r₂ ^ (n + 3) / (r₂ ^ 2 - ρ ^ 2) *
    (Real.exp (errConst n d r₃ (etaConst n r₃ d K) M) *
      (capConst n d K V + 1) ^ threeBallExponent d r₂ r₃ *
        ((r₃ ^ (n + 3))⁻¹ * (r₃ ^ 2 / 2 * M) + 1))

theorem cauchyEta_le {r₃ d ε K : ℝ} (hr₃ : 0 ≤ r₃) (hd : 0 ≤ d) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) :
    cauchyEta n r₃ d ε K ≤ etaConst n r₃ d K * ε := by
  have hS : 0 ≤ r₃ ^ 2 / 2 * (2 * r₃) ^ n := by positivity
  have h : d * (ε ^ 2 + ε * K) + 2 * (ε * K) ≤ (d * (1 + K) + 2 * K) * ε := by
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hd]
  unfold cauchyEta etaConst
  calc _ ≤ r₃ ^ 2 / 2 * (2 * r₃) ^ n * ((d * (1 + K) + 2 * K) * ε) :=
        mul_le_mul_of_nonneg_left h hS
    _ = _ := by ring

theorem threeBallExponent_anti {d r₁ r₂ r₃ : ℝ} (hd : 0 < d) (hdr : d ≤ r₁) (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) : threeBallExponent d r₂ r₃ ≤ threeBallExponent r₁ r₂ r₃ := by
  have hr₁ : 0 < r₁ := hd.trans_le hdr
  have hr₂ : 0 < r₂ := hr₁.trans h12
  have hr₃ : 0 < r₃ := hr₂.trans h23
  unfold threeBallExponent
  have hnum : 0 ≤ Real.log (r₃ / r₂) := Real.log_nonneg (by rw [le_div_iff₀ hr₂]; linarith)
  have hden : 0 < Real.log (r₃ / r₁) := Real.log_pos (by rw [lt_div_iff₀ hr₁]; linarith)
  apply div_le_div_of_nonneg_left hnum hden
  exact Real.log_le_log (div_pos hr₃ hr₁) (div_le_div_of_nonneg_left hr₃.le hd hdr)

theorem halfBallError_le {d r₁ r₃ η M c s : ℝ} (hd : 0 < d) (hdr : d ≤ r₁) (h13 : r₁ ≤ r₃)
    (hM : 0 ≤ M) (hη : 0 ≤ η) (hs : 0 < s) (hηs : η / s ≤ c) (hηs2 : η / s ^ 2 ≤ c) :
    halfBallError n r₁ r₃ η M s ≤ errConst n d r₃ c M := by
  have hr₁ : 0 < r₁ := hd.trans_le hdr
  have hA0 : 0 ≤ Real.log r₃ - Real.log r₁ := by linarith [Real.log_le_log hr₁ h13]
  have hA : Real.log r₃ - Real.log r₁ ≤ Real.log r₃ - Real.log d := by
    linarith [Real.log_le_log hd hdr]
  have hi : (r₁ ^ (n + 3))⁻¹ ≤ (d ^ (n + 3))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hdr _)
  have hi0 : 0 ≤ (r₁ ^ (n + 3))⁻¹ := by positivity
  have hc : 0 ≤ c := (div_nonneg hη hs.le).trans hηs
  have heq : halfBallError n r₁ r₃ η M s =
      (Real.log r₃ - Real.log r₁) *
        ((2 * (r₁ ^ (n + 3))⁻¹ * (r₃ ^ 2 + 1) * (η / s) + 2 * (r₁ ^ (n + 3))⁻¹ * (r₃ ^ 2 * M) *
            (r₁ ^ (n + 3))⁻¹ * (η / s ^ 2)) * (Real.log r₃ - Real.log r₁) +
          2 * (r₁ ^ (n + 3))⁻¹ * (η / s)) := by
    unfold halfBallError; ring
  rw [heq, errConst]
  have hηs0 : 0 ≤ η / s := div_nonneg hη hs.le
  have hηs20 : 0 ≤ η / s ^ 2 := div_nonneg hη (by positivity)
  have hA0' : 0 ≤ Real.log r₃ - Real.log d := hA0.trans hA
  gcongr

theorem capMean_le {d r₁ ε K V₁ V : ℝ} (hd : 0 < d) (hdr : d ≤ r₁) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hK : 0 ≤ K) (hV₁ : 0 ≤ V₁) (hV : V₁ ≤ V) :
    capMean n r₁ (Real.sqrt ε) ε K V₁ ≤ capConst n d K V * ε ^ 2 := by
  have hr₁ : 0 < r₁ := hd.trans_le hdr
  set s := Real.sqrt ε
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hss : s ^ 2 = ε := Real.sq_sqrt hε
  have hlin : ε + s * ε + K * s ^ 2 ≤ (2 + K) * ε := by
    rw [hss]; nlinarith [mul_le_mul_of_nonneg_right hs1 hε]
  have hlin0 : 0 ≤ ε + s * ε + K * s ^ 2 := by positivity
  have hsq : (ε + s * ε + K * s ^ 2) ^ 2 * V₁ ≤ (2 + K) ^ 2 * ε ^ 2 * V := by
    have := pow_le_pow_left₀ hlin0 hlin 2
    rw [mul_pow] at this
    exact mul_le_mul this hV hV₁ (by positivity)
  have hpow : (r₁ ^ (n + 3))⁻¹ * (r₁ ^ 2 / 2) = (r₁ ^ (n + 1))⁻¹ / 2 := by
    rw [show n + 3 = (n + 1) + 2 by ring, pow_add]; field_simp
  have hi : (r₁ ^ (n + 1))⁻¹ ≤ (d ^ (n + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le hdr _)
  unfold capMean capConst
  calc (r₁ ^ (n + 3))⁻¹ * (r₁ ^ 2 / 2 * ((ε + s * ε + K * s ^ 2) ^ 2 * V₁))
      = (r₁ ^ (n + 1))⁻¹ / 2 * ((ε + s * ε + K * s ^ 2) ^ 2 * V₁) := by
        rw [← hpow]; ring
    _ ≤ (d ^ (n + 1))⁻¹ / 2 * ((2 + K) ^ 2 * ε ^ 2 * V) := by
        gcongr
    _ = _ := by ring

open Laplacian in
/-- **Hölder rate in `ε` near the face (AH89 rung 2, piece b1).** `P` strictly below the face,
`P_last = -d`, `d > 0`; `u` smooth, `Δ u = 0` on `H ∩ B(P, R)`. Choose `r₁ = d + √ε` and
`δ = √ε` in `halfBall_holder_of_cauchy`. With the a priori bounds `M` (`L²` of `u`, `Z_P u` on
`H ∩ B̄_{r₃}`) and `K` (sup of `Z_P u`, `∂ₙ Z_P u`, `∂ₙ² u`), and Cauchy data `|u|, |∂ₙ u| ≤ ε`
on the face disc, for `0 < ε ≤ 1` with `d + √ε < r₂` and `(capConst + 1) √ε ≤ 1`:
`∫_{H ∩ B̄_ρ} u² ≤ faceHolderConst · ε^{θ₀/2}`, `θ₀ = log (r₃/r₂) / log (r₃/d)`. Every
constant is explicit and independent of `ε`. -/
theorem halfBall_holder_rate {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hΔ : ∀ x ∈ upperHalf n ∩ ball P R, Δ u x = 0) {d r₂ r₃ ρ ε K M : ℝ} (hd : 0 < d)
    (hPd : P (Fin.last n) = -d) (hdr : d + Real.sqrt ε < r₂) (h23 : r₂ < r₃) (h3 : r₃ < R)
    (hρ : 0 ≤ ρ) (hρ2 : ρ < r₂) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K)
    (hM₀ : ∫ x in upperHalf n ∩ closedBall P r₃, u x ^ 2 ≤ M)
    (hM₁ : ∫ x in upperHalf n ∩ closedBall P r₃, eulerAt P u x ^ 2 ≤ M)
    (hface : ∀ x', face x' ∈ closedBall P r₃ →
      |u (face x')| ≤ ε ∧ |pd (eLast n) u (face x')| ≤ ε)
    (hsup : ∀ y ∈ closedBall P r₃, 0 ≤ y (Fin.last n) →
      |eulerAt P u y| ≤ K ∧ |pd (eLast n) (eulerAt P u) y| ≤ K ∧
        |pd (eLast n) (pd (eLast n) u) y| ≤ K)
    (hsmall : (capConst n d K (volume.real (closedBall P r₂)) + 1) * Real.sqrt ε ≤ 1) :
    ∫ x in upperHalf n ∩ closedBall P ρ, u x ^ 2 ≤
      faceHolderConst n d r₂ r₃ ρ K M (volume.real (closedBall P r₂)) *
        ε ^ (threeBallExponent d r₂ r₃ / 2) := by
  set s := Real.sqrt ε with hs_def
  have hs : 0 < s := Real.sqrt_pos.mpr hε
  have hs1 : s ≤ 1 := Real.sqrt_le_one.mpr hε1
  have hss : s ^ 2 = ε := Real.sq_sqrt hε.le
  set r₁ := d + s
  have hdr₁ : d ≤ r₁ := by linarith
  have h1 : 0 < r₁ := by linarith
  have hr₂ : 0 < r₂ := h1.trans hdr
  have hr₃ : 0 < r₃ := hr₂.trans h23
  have hM : 0 ≤ M := (setIntegral_nonneg_of_ae_restrict (ae_of_all _ fun _ ↦ sq_nonneg _)).trans hM₀
  have hP : P (Fin.last n) ≤ 0 := by rw [hPd]; linarith
  have hA := halfBall_holder_of_cauchy hu hΔ hP (r₁ := r₁) h1 hdr h23 h3 hρ hρ2 hs hε.le hK
    hM₀ hM₁ hface hsup
  have habs : |P (Fin.last n)| = d := by rw [hPd, abs_neg, abs_of_pos hd]
  have hcap_h : r₁ + P (Fin.last n) = s := by rw [hPd]; ring
  rw [habs, hcap_h] at hA
  set V := volume.real (closedBall P r₂)
  set V₁ := volume.real (closedBall P r₁)
  set c := etaConst n r₃ d K
  set η := cauchyEta n r₃ d ε K
  set θ := threeBallExponent r₁ r₂ r₃
  set θ₀ := threeBallExponent d r₂ r₃
  set cc := capConst n d K V
  set μ₃ := (r₃ ^ (n + 3))⁻¹ * (r₃ ^ 2 / 2 * M)
  obtain ⟨hθ0, hθ1⟩ := threeBallExponent_mem h1 hdr h23
  obtain ⟨hθ00, hθ01⟩ := threeBallExponent_mem hd (by linarith : d < r₂) h23
  have hθθ : θ₀ ≤ θ := threeBallExponent_anti hd hdr₁ hdr h23
  -- the error term
  have hη0 : 0 ≤ η := by unfold η cauchyEta; positivity
  have hηc : η ≤ c * ε := cauchyEta_le hr₃.le hd.le hε.le hε1
  have hc : 0 ≤ c := by unfold c etaConst; positivity
  have hηs : η / s ≤ c := by
    rw [div_le_iff₀ hs]
    calc η ≤ c * ε := hηc
      _ = c * s * s := by rw [← hss]; ring
      _ ≤ c * s := by nlinarith [mul_nonneg hc hs.le]
  have hηs2 : η / s ^ 2 ≤ c := by rw [hss, div_le_iff₀ hε]; exact hηc
  have hE := halfBallError_le (n := n) hd hdr₁ (hdr.trans h23).le hM hη0 hs hηs hηs2
  -- the inner mean
  have hV₁0 : 0 ≤ V₁ := measureReal_nonneg
  have hV₁V : V₁ ≤ V :=
    measureReal_mono (closedBall_subset_closedBall hdr.le) measure_closedBall_lt_top.ne
  have hcap := capMean_le (n := n) hd hdr₁ hε.le hε1 hK hV₁0 hV₁V
  have hcc : 0 ≤ cc := by unfold cc capConst; positivity
  have hε2s : ε ^ 2 ≤ s := by
    rw [← hss]; nlinarith [pow_le_one₀ hs.le hs1 (n := 3), pow_pos hs 3]
  set a := capMean n r₁ s ε K V₁ + s
  have ha0 : 0 < a := by
    have : 0 ≤ capMean n r₁ s ε K V₁ := by unfold capMean; positivity
    linarith
  have ha : a ≤ (cc + 1) * s := by nlinarith [mul_le_mul_of_nonneg_left hε2s hcc]
  have ha_pow : a ^ θ ≤ (cc + 1) ^ θ₀ * ε ^ (θ₀ / 2) := by
    have hb0 : 0 < (cc + 1) * s := by positivity
    calc a ^ θ ≤ ((cc + 1) * s) ^ θ := Real.rpow_le_rpow ha0.le ha hθ0.le
      _ ≤ ((cc + 1) * s) ^ θ₀ := Real.rpow_le_rpow_of_exponent_ge hb0 hsmall hθθ
      _ = (cc + 1) ^ θ₀ * ε ^ (θ₀ / 2) := by
        rw [Real.mul_rpow (by positivity) hs.le, hs_def, Real.sqrt_eq_rpow, ← Real.rpow_mul hε.le]
        ring_nf
  -- the outer mean
  have hμ₃ : 0 ≤ μ₃ := by unfold μ₃; positivity
  have hb_pow : (μ₃ + s) ^ (1 - θ) ≤ μ₃ + 1 := by
    calc (μ₃ + s) ^ (1 - θ) ≤ (μ₃ + 1) ^ (1 - θ) :=
          Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ ≤ (μ₃ + 1) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = μ₃ + 1 := Real.rpow_one _
  have hpref : 0 ≤ 2 * r₂ ^ (n + 3) / (r₂ ^ 2 - ρ ^ 2) := by
    have : 0 < r₂ ^ 2 - ρ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hρ2 hρ two_ne_zero)
    positivity
  refine hA.trans ?_
  unfold faceHolderConst
  calc 2 * r₂ ^ (n + 3) / (r₂ ^ 2 - ρ ^ 2) *
        (Real.exp (halfBallError n r₁ r₃ η M s) * a ^ θ * (μ₃ + s) ^ (1 - θ))
      ≤ 2 * r₂ ^ (n + 3) / (r₂ ^ 2 - ρ ^ 2) *
        (Real.exp (errConst n d r₃ c M) * ((cc + 1) ^ θ₀ * ε ^ (θ₀ / 2)) * (μ₃ + 1)) := by
        gcongr
    _ = _ := by ring

/-! ## Section 4: from the face to an interior ball -/

open Laplacian in
/-- **Face Cauchy data control an interior ball, Hölder rate (AH89 rung 2, piece b1).**
Under the hypotheses of `halfBall_holder_rate`, take a chain of centres `x 0, …, x k` with
`B̄(x 0, ρc) ⊆ H ∩ B̄(P, ρ)`, consecutive centres `ρc` apart at most, `Δ u = 0` on each
`B(x i, 4ρc)` and `∫_{B̄(x i, 3ρc)} u² ≤ M'` for `i < k`. Then, with `t = chainExponent^k`,
`∫_{B̄(x k, ρc)} u² ≤ C^t · M'^{1-t} · ε^{θ₀ t / 2}`, `C = faceHolderConst`. -/
theorem face_to_interior_holder {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hΔ : ∀ x ∈ upperHalf n ∩ ball P R, Δ u x = 0) {d r₂ r₃ ρ ε K M : ℝ} (hd : 0 < d)
    (hPd : P (Fin.last n) = -d) (hdr : d + Real.sqrt ε < r₂) (h23 : r₂ < r₃) (h3 : r₃ < R)
    (hρ : 0 ≤ ρ) (hρ2 : ρ < r₂) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 0 ≤ K)
    (hM₀ : ∫ x in upperHalf n ∩ closedBall P r₃, u x ^ 2 ≤ M)
    (hM₁ : ∫ x in upperHalf n ∩ closedBall P r₃, eulerAt P u x ^ 2 ≤ M)
    (hface : ∀ x', face x' ∈ closedBall P r₃ →
      |u (face x')| ≤ ε ∧ |pd (eLast n) u (face x')| ≤ ε)
    (hsup : ∀ y ∈ closedBall P r₃, 0 ≤ y (Fin.last n) →
      |eulerAt P u y| ≤ K ∧ |pd (eLast n) (eulerAt P u) y| ≤ K ∧
        |pd (eLast n) (pd (eLast n) u) y| ≤ K)
    (hsmall : (capConst n d K (volume.real (closedBall P r₂)) + 1) * Real.sqrt ε ≤ 1)
    {ρc M' : ℝ} (hρc : 0 < ρc) (hM' : 0 ≤ M') (x : ℕ → 𝔼 n) (k : ℕ)
    (hstart : closedBall (x 0) ρc ⊆ upperHalf n ∩ closedBall P ρ)
    (hΔc : ∀ i < k, ∀ y ∈ ball (x i) (4 * ρc), Δ u y = 0)
    (hstep : ∀ i < k, dist (x (i + 1)) (x i) ≤ ρc)
    (hbig : ∀ i < k, ∫ y in closedBall (x i) (3 * ρc), u y ^ 2 ≤ M') :
    ∫ y in closedBall (x k) ρc, u y ^ 2 ≤
      faceHolderConst n d r₂ r₃ ρ K M (volume.real (closedBall P r₂)) ^ (chainExponent ^ k) *
        M' ^ (1 - chainExponent ^ k) *
          ε ^ (threeBallExponent d r₂ r₃ / 2 * chainExponent ^ k) := by
  set C := faceHolderConst n d r₂ r₃ ρ K M (volume.real (closedBall P r₂))
  set θ₀ := threeBallExponent d r₂ r₃
  set t := chainExponent ^ k
  have hhalf := halfBall_holder_rate hu hΔ hd hPd hdr h23 h3 hρ hρ2 hε hε1 hK hM₀ hM₁ hface hsup
    hsmall
  have hint : IntegrableOn (fun y ↦ u y ^ 2) (upperHalf n ∩ closedBall P ρ) volume :=
    (integrableOn_sq_closedBall hu.continuous P ρ).mono_set inter_subset_right
  have h0 : ∫ y in closedBall (x 0) ρc, u y ^ 2 ≤ C * ε ^ (θ₀ / 2) :=
    (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hstart)).trans
      hhalf
  have hI0 : 0 ≤ ∫ y in closedBall (x 0) ρc, u y ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
  have hεa : 0 < ε ^ (θ₀ / 2) := Real.rpow_pos_of_pos hε _
  have hC : 0 ≤ C := by
    by_contra hneg
    have hneg : C < 0 := not_le.1 hneg
    nlinarith [mul_neg_of_neg_of_pos hneg hεa]
  have hchain := harmonic_chain hu hρc hM' (mul_nonneg hC hεa.le) x k hΔc hstep hbig h0
  refine hchain.trans (le_of_eq ?_)
  rw [Real.mul_rpow hC hεa.le, ← Real.rpow_mul hε.le]
  ring

/-- **The same bound as a log-type loss**, the shape `lossDist C₁ μ ε = C₁ (log (1/ε))^{-μ}` that
the composition step (`PartialDataSingleFaceLogLog3D`, `hloss`) takes: for `0 < ε < 1`, `μ > 0`,
`A · ε^τ ≤ (A (μ/(τ e))^μ) · (log (1/ε))^{-μ}`. -/
theorem holder_le_log_loss {A ε τ μ : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ)
    (hμ : 0 < μ) :
    A * ε ^ τ ≤ A * (μ / (τ * Real.exp 1)) ^ μ * Real.log (1 / ε) ^ (-μ) := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_le_log_rate hε hε1 hτ hμ) hA

/-! ## Section 5: chains with a.e. smooth representatives, straight chains (piece b2, link 4) -/

section ChainAE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem setIntegral_sq_congr_ae {w U : E → ℝ} {x : E} {r R : ℝ} (hrR : r < R)
    (hwU : ∀ᵐ y ∂(volume.restrict (ball x R)), w y = U y) :
    ∫ y in closedBall x r, w y ^ 2 = ∫ y in closedBall x r, U y ^ 2 := by
  refine setIntegral_congr_ae measurableSet_closedBall ?_
  have h := ae_restrict_iff' (μ := volume) measurableSet_ball |>.1 hwU
  filter_upwards [h] with y hy hyr
  rw [hy (closedBall_subset_ball hrR hyr)]

open Laplacian in
/-- **Chain of balls with a.e. representatives.** `w` is any function; on each `B(x_i, 4ρ)`,
`i < k`, it agrees a.e. with a smooth `U i` harmonic there. Then the conclusion of
`harmonic_chain` holds for `w`: `∫_{B̄(x_k, ρ)} w² ≤ δ₀^{θ^k} M^{1-θ^k}`. This is the form
needed when `w` is only an `L²` class, smooth harmonic on pieces (one representative per slab of
the collar). -/
theorem harmonic_chain_ae {w : E → ℝ} (U : ℕ → E → ℝ) (hU : ∀ i, ContDiff ℝ ∞ (U i))
    {ρ M δ₀ : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀) (x : ℕ → E) :
    ∀ k : ℕ, (∀ i < k, ∀ y ∈ ball (x i) (4 * ρ), Δ (U i) y = 0) →
      (∀ i < k, ∀ᵐ y ∂(volume.restrict (ball (x i) (4 * ρ))), w y = U i y) →
      (∀ i < k, dist (x (i + 1)) (x i) ≤ ρ) →
      (∀ i < k, ∫ y in closedBall (x i) (3 * ρ), w y ^ 2 ≤ M) →
      (∫ y in closedBall (x 0) ρ, w y ^ 2 ≤ δ₀) →
      ∫ y in closedBall (x k) ρ, w y ^ 2 ≤
        δ₀ ^ (chainExponent ^ k) * M ^ (1 - chainExponent ^ k) := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  intro k
  induction k with
  | zero =>
    intro _ _ _ _ h0
    simpa using h0
  | succ k ih =>
    intro hΔ hae hstep hbig h0
    have hD := ih (fun i hi ↦ hΔ i (by omega)) (fun i hi ↦ hae i (by omega))
      (fun i hi ↦ hstep i (by omega)) (fun i hi ↦ hbig i (by omega)) h0
    have hk := hae k (by omega)
    have hsub : closedBall (x (k + 1)) ρ ⊆ closedBall (x k) (2 * ρ) := by
      intro y hy
      rw [mem_closedBall] at hy ⊢
      linarith [dist_triangle y (x (k + 1)) (x k), hstep k (by omega)]
    -- integrability of `w²` on `B̄(x k, 2ρ)` from the smooth representative
    have hint : IntegrableOn (fun y ↦ w y ^ 2) (closedBall (x k) (2 * ρ)) volume := by
      refine (integrableOn_sq_closedBall (hU k).continuous (x k) (2 * ρ)).congr_fun_ae ?_
      have h := ae_restrict_iff' (μ := volume) measurableSet_ball |>.1 hk
      have h' : ∀ᵐ y ∂(volume.restrict (closedBall (x k) (2 * ρ))), U k y ^ 2 = w y ^ 2 := by
        rw [ae_restrict_iff' measurableSet_closedBall]
        filter_upwards [h] with y hy hyr
        rw [hy (closedBall_subset_ball (by linarith) hyr)]
      exact h'
    have hmono : ∫ y in closedBall (x (k + 1)) ρ, w y ^ 2 ≤
        ∫ y in closedBall (x k) (2 * ρ), w y ^ 2 :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ sq_nonneg _) (ae_of_all _ hsub)
    rw [setIntegral_sq_congr_ae (by linarith) hk] at hmono
    rw [setIntegral_sq_congr_ae (by linarith) hk] at hD
    have hbigk := hbig k (by omega)
    rw [setIntegral_sq_congr_ae (by linarith) hk] at hbigk
    have hprop := harmonic_propagation_of_smallness (hU k) (R := 4 * ρ) (r₁ := ρ) (r₂ := 2 * ρ)
      (r₃ := 3 * ρ) (hΔ k (by omega)) hρ (by linarith) (by linarith) (by linarith) hD hbigk
    rw [threeBallExponent_scale hρ] at hprop
    refine hmono.trans (hprop.trans (le_of_eq ?_))
    rw [rpow_chain_step hδ₀ hM (pow_le_one₀ hθ0.le hθ1.le) hθ0.le hθ1, pow_succ]

/-- Two chains compose: a bound `δ₀^{t₁} M^{1-t₁}` fed into a chain of exponent `t₂` gives
`δ₀^{t₁ t₂} M^{1 - t₁ t₂}`. -/
theorem rpow_chain_compose {δ₀ M t₁ t₂ : ℝ} (hδ₀ : 0 ≤ δ₀) (hM : 0 ≤ M) (ht₁ : t₁ ≤ 1)
    (ht₂0 : 0 ≤ t₂) (ht₂ : t₂ < 1) :
    (δ₀ ^ t₁ * M ^ (1 - t₁)) ^ t₂ * M ^ (1 - t₂) = δ₀ ^ (t₁ * t₂) * M ^ (1 - t₁ * t₂) :=
  rpow_chain_step hδ₀ hM ht₁ ht₂0 ht₂

end ChainAE

section StraightChain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Straight chains.** The points `a + (i/k)(b - a)` are `‖b - a‖/k` apart, so `k ≥ ‖b - a‖/ρ`
steps of size `≤ ρ` reach `b` from `a`. -/
theorem dist_straightChain_le {a b : E} {ρ : ℝ} {k : ℕ} (hk : 0 < k)
    (hkρ : ‖b - a‖ ≤ k * ρ) (i : ℕ) :
    dist (a + (((i + 1 : ℕ) : ℝ) / k) • (b - a)) (a + ((i : ℝ) / k) • (b - a)) ≤ ρ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul]
  have : (((i + 1 : ℕ) : ℝ) / k - (i : ℝ) / k) = 1 / k := by push_cast; field_simp; ring
  rw [this, Real.norm_eq_abs, abs_of_pos (by positivity), one_div, inv_mul_le_iff₀ hk']
  linarith

theorem straightChain_zero (a b : E) (k : ℕ) : a + (((0 : ℕ) : ℝ) / k) • (b - a) = a := by simp

theorem straightChain_last (a b : E) {k : ℕ} (hk : 0 < k) :
    a + (((k : ℕ) : ℝ) / k) • (b - a) = b := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [div_self hk', one_smul]; abel

/-- Points of a straight chain lie on the segment `[a, b]`. -/
theorem straightChain_mem_segment (a b : E) {k i : ℕ} (hi : i ≤ k) (hk : 0 < k) :
    a + ((i : ℝ) / k) • (b - a) ∈ segment ℝ a b := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [segment_eq_image']
  refine ⟨(i : ℝ) / k, ⟨by positivity, ?_⟩, rfl⟩
  rw [div_le_one hk']; exact_mod_cast hi

end StraightChain

section FrameChain

/-! ### Chains around a cubic frame (link 4 geometry)

The frame `frameSet r m = {r ≤ ‖x‖_∞ ≤ m}` in `ℝ³`. Every point of it is joined to the front
point `(m, 0, 0)` by four straight segments inside the frame (`frame_path`), so the three-ball
chain carries smallness from a ball at `(m, 0, 0)` to every ball centred in the frame
(`frame_chain`), with `4 N` steps when `4 m ≤ N ρ`. -/

open Laplacian in
/-- One straight segment of a chain inside a set `F` on which `w` has local smooth harmonic
representatives. -/
theorem segment_chain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {w : E → ℝ} {F : Set E}
    {ρ M δ : ℝ} {N : ℕ} (hN : 0 < N)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hrep : ∀ x ∈ F, ∃ U : E → ℝ, ContDiff ℝ ∞ U ∧ (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧
      ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), w y = U y)
    (hbig : ∀ x ∈ F, ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ M)
    {a b : E} (hseg : segment ℝ a b ⊆ F) (hab : ‖b - a‖ ≤ N * ρ)
    (h0 : ∫ y in closedBall a ρ, w y ^ 2 ≤ δ) :
    ∫ y in closedBall b ρ, w y ^ 2 ≤ δ ^ (chainExponent ^ N) * M ^ (1 - chainExponent ^ N) := by
  classical
  set x : ℕ → E := fun i => a + ((i : ℝ) / N) • (b - a) with hx
  have hxF : ∀ i ≤ N, x i ∈ F := fun i hi ↦ hseg (straightChain_mem_segment a b hi hN)
  set U : ℕ → E → ℝ := fun i => if h : x i ∈ F then (hrep _ h).choose else 0
  have hU : ∀ i, ContDiff ℝ ∞ (U i) := by
    intro i
    by_cases h : x i ∈ F
    · simp only [U, h, dite_true]; exact (hrep _ h).choose_spec.1
    · simp only [U, h, dite_false]; exact contDiff_const
  have hspec : ∀ i ≤ N, (∀ y ∈ ball (x i) (4 * ρ), Δ (U i) y = 0) ∧
      ∀ᵐ y ∂(volume.restrict (ball (x i) (4 * ρ))), w y = U i y := by
    intro i hi
    have h := hxF i hi
    simp only [U, h, dite_true]
    exact (hrep _ h).choose_spec.2
  have hx0 : x 0 = a := straightChain_zero a b N
  have hxN : x N = b := straightChain_last a b hN
  have := harmonic_chain_ae U hU hρ hM hδ x N (fun i hi ↦ (hspec i hi.le).1)
    (fun i hi ↦ (hspec i hi.le).2) (fun i _ ↦ dist_straightChain_le hN hab i)
    (fun i hi ↦ hbig _ (hxF i hi.le)) (by rw [hx0]; exact h0)
  rwa [hxN] at this

/-- The max-norm on `ℝ³`. -/
def supNorm3 (x : EuclideanSpace ℝ (Fin 3)) : ℝ := max |x 0| (max |x 1| |x 2|)

/-- The closed cubic frame `{r ≤ ‖x‖_∞ ≤ m}`. -/
def frameSet (r m : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | r ≤ supNorm3 x ∧ supNorm3 x ≤ m}

/-- The front point `(m, 0, 0)`. -/
def frontPoint (m : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[m, 0, 0]

theorem abs_le_supNorm3 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |x i| ≤ supNorm3 x := by
  unfold supNorm3
  fin_cases i
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem abs_apply_le_norm3 (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i

theorem supNorm3_le_norm (x : EuclideanSpace ℝ (Fin 3)) : supNorm3 x ≤ ‖x‖ :=
  max_le (abs_apply_le_norm3 x 0) (max_le (abs_apply_le_norm3 x 1) (abs_apply_le_norm3 x 2))

theorem norm_le_two_supNorm3 (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ≤ 2 * supNorm3 x := by
  have hs : 0 ≤ supNorm3 x := (abs_nonneg _).trans (abs_le_supNorm3 x 0)
  have hi : ∀ i, x i ^ 2 ≤ supNorm3 x ^ 2 := fun i ↦ by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_supNorm3 x i) 2
  have hsq := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
  have h2 : ‖x‖ ^ 2 ≤ (2 * supNorm3 x) ^ 2 := by
    rw [hsq]; nlinarith [hi 0, hi 1, hi 2]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

theorem supNorm3_le_add (x y : EuclideanSpace ℝ (Fin 3)) :
    supNorm3 x ≤ supNorm3 y + ‖x - y‖ := by
  have h : ∀ i, |x i| ≤ supNorm3 y + ‖x - y‖ := fun i ↦ by
    have h1 := abs_apply_le_norm3 (x - y) i
    have h2 := abs_le_supNorm3 y i
    simp only [PiLp.sub_apply] at h1
    have := abs_sub_abs_le_abs_sub (x i) (y i)
    linarith
  exact max_le (h 0) (max_le (h 1) (h 2))

/-- Balls of radius `t` around frame points stay in the slightly larger frame. -/
theorem supNorm3_mem_ball {x y : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hy : y ∈ ball x t) :
    supNorm3 x - t < supNorm3 y ∧ supNorm3 y < supNorm3 x + t := by
  rw [mem_ball, dist_eq_norm] at hy
  have h1 := supNorm3_le_add x y
  have h2 := supNorm3_le_add y x
  rw [norm_sub_rev] at h1
  constructor <;> linarith

theorem supNorm3_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    supNorm3 (c • x) = |c| * supNorm3 x := by
  simp only [supNorm3, PiLp.smul_apply, smul_eq_mul, abs_mul]
  rw [mul_max_of_nonneg _ _ (abs_nonneg c), mul_max_of_nonneg _ _ (abs_nonneg c)]

theorem norm_sub_le_of_supNorm3 {a b : EuclideanSpace ℝ (Fin 3)} {m : ℝ}
    (ha : supNorm3 a ≤ m) (hb : supNorm3 b ≤ m) : ‖b - a‖ ≤ 4 * m := by
  have := norm_sub_le b a
  have := norm_le_two_supNorm3 a
  have := norm_le_two_supNorm3 b
  linarith

/-- A segment between points of the cube `‖·‖_∞ ≤ m` along which one coordinate stays at a value
of size `≥ r` lies in the frame. -/
theorem segment_subset_frameSet_of_const {r m : ℝ} {a b : EuclideanSpace ℝ (Fin 3)}
    (ha : supNorm3 a ≤ m) (hb : supNorm3 b ≤ m) (j : Fin 3) (hj : a j = b j) (hr : r ≤ |a j|) :
    segment ℝ a b ⊆ frameSet r m := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩
  have hc : ∀ i, |(s • a + t • b) i| ≤ m := fun i ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |s * a i + t * b i| ≤ s * |a i| + t * |b i| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
      _ ≤ s * m + t * m := by
          gcongr
          · exact (abs_le_supNorm3 a i).trans ha
          · exact (abs_le_supNorm3 b i).trans hb
      _ = m := by rw [← add_mul, hst, one_mul]
  refine ⟨?_, max_le (hc 0) (max_le (hc 1) (hc 2))⟩
  have hyj : (s • a + t • b) j = a j := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ← hj]
    rw [← add_mul, hst, one_mul]
  exact hr.trans (hyj ▸ abs_le_supNorm3 _ j)

/-- The radial segment from a frame point out to the outer cube `‖·‖_∞ = m`. -/
theorem segment_radial_subset_frameSet {r m : ℝ} (hr : 0 < r) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ frameSet r m) : segment ℝ z ((m / supNorm3 z) • z) ⊆ frameSet r m := by
  rintro y ⟨s, t, hs, ht, hst, rfl⟩
  have hS : 0 < supNorm3 z := hr.trans_le hz.1
  have hm : 0 ≤ m := hS.le.trans hz.2
  have e1 : s • z + t • ((m / supNorm3 z) • z) = (s + t * (m / supNorm3 z)) • z := by
    rw [smul_smul, add_smul]
  have e2 : (s + t * (m / supNorm3 z)) * supNorm3 z = s * supNorm3 z + t * m := by
    field_simp
  have hc : 0 ≤ s + t * (m / supNorm3 z) := by positivity
  rw [e1]
  change r ≤ supNorm3 _ ∧ supNorm3 _ ≤ m
  rw [supNorm3_smul, abs_of_nonneg hc, e2]
  constructor
  · nlinarith [hz.1, hz.2]
  · nlinarith [hz.1, hz.2]

/-- **Four-segment paths in the frame.** Every frame point is joined to `(m, 0, 0)` by four
segments inside the frame, through points of the cube `‖·‖_∞ ≤ m`. -/
theorem frame_path {r m : ℝ} (hr : 0 < r) {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ frameSet r m) :
    ∃ p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 3),
      supNorm3 p₁ ≤ m ∧ supNorm3 p₂ ≤ m ∧ supNorm3 p₃ ≤ m ∧
      segment ℝ (frontPoint m) p₃ ⊆ frameSet r m ∧ segment ℝ p₃ p₂ ⊆ frameSet r m ∧
      segment ℝ p₂ p₁ ⊆ frameSet r m ∧ segment ℝ p₁ z ⊆ frameSet r m := by
  have hS : 0 < supNorm3 z := hr.trans_le hz.1
  have hm : 0 ≤ m := hS.le.trans hz.2
  have hrm : r ≤ m := hz.1.trans hz.2
  set p₁ := (m / supNorm3 z) • z with hp₁
  have hp₁m : supNorm3 p₁ = m := by
    rw [supNorm3_smul, abs_of_nonneg (by positivity)]; field_simp
  have hseg₁ : segment ℝ p₁ z ⊆ frameSet r m := by
    rw [segment_symm]; exact segment_radial_subset_frameSet hr hz
  have hc : ∀ i, |p₁ i| ≤ m := fun i ↦ hp₁m ▸ abs_le_supNorm3 p₁ i
  have hfront : supNorm3 (frontPoint m) ≤ m := by
    simp [supNorm3, frontPoint, abs_of_nonneg hm, hm]
  have hmax : |p₁ 0| = m ∨ |p₁ 1| = m ∨ |p₁ 2| = m := by
    have h := hp₁m
    unfold supNorm3 at h
    rcases le_total |p₁ 0| (max |p₁ 1| |p₁ 2|) with h0 | h0
    · rw [max_eq_right h0] at h
      rcases le_total |p₁ 1| |p₁ 2| with h1 | h1
      · rw [max_eq_right h1] at h; exact Or.inr (Or.inr h)
      · rw [max_eq_left h1] at h; exact Or.inr (Or.inl h)
    · rw [max_eq_left h0] at h; exact Or.inl h
  by_cases hB : p₁ 0 = -m
  · -- back face: go up to the edge `x 1 = m`, across, then down the front face
    refine ⟨p₁, !₂[-m, m, p₁ 2], !₂[m, m, p₁ 2], hp₁m.le, ?_, ?_, ?_, ?_, ?_, hseg₁⟩
    · simp [supNorm3, abs_of_nonneg hm, hc 2]
    · simp [supNorm3, abs_of_nonneg hm, hc 2]
    · exact segment_subset_frameSet_of_const hfront
        (by simp [supNorm3, abs_of_nonneg hm, hc 2]) 0 (by simp [frontPoint])
        (by simp [frontPoint, abs_of_nonneg hm, hrm])
    · exact segment_subset_frameSet_of_const (by simp [supNorm3, abs_of_nonneg hm, hc 2])
        (by simp [supNorm3, abs_of_nonneg hm, hc 2]) 1 (by simp) (by simp [abs_of_nonneg hm, hrm])
    · exact segment_subset_frameSet_of_const (by simp [supNorm3, abs_of_nonneg hm, hc 2])
        hp₁m.le 0 (by simp [hB]) (by simp [abs_of_nonneg hm, hrm])
  · -- otherwise move the first coordinate to `m`, then slide on the front face
    refine ⟨p₁, p₁, !₂[m, p₁ 1, p₁ 2], hp₁m.le, hp₁m.le, ?_, ?_, ?_, ?_, hseg₁⟩
    · simp [supNorm3, abs_of_nonneg hm, hc 1, hc 2]
    · exact segment_subset_frameSet_of_const hfront
        (by simp [supNorm3, abs_of_nonneg hm, hc 1, hc 2]) 0 (by simp [frontPoint])
        (by simp [frontPoint, abs_of_nonneg hm, hrm])
    · have hq : supNorm3 (!₂[m, p₁ 1, p₁ 2] : EuclideanSpace ℝ (Fin 3)) ≤ m := by
        simp [supNorm3, abs_of_nonneg hm, hc 1, hc 2]
      rcases hmax with h0 | h1 | h2
      · have hp0 : p₁ 0 = m := by
          rcases abs_eq hm |>.1 h0 with h | h
          · exact h
          · exact absurd h hB
        exact segment_subset_frameSet_of_const hq hp₁m.le 0 (by simp [hp0])
          (by simp [abs_of_nonneg hm, hrm])
      · exact segment_subset_frameSet_of_const hq hp₁m.le 1 (by simp) (by simp [h1, hrm])
      · exact segment_subset_frameSet_of_const hq hp₁m.le 2 (by simp) (by simp [h2, hrm])
    · rw [segment_same]
      exact Set.singleton_subset_iff.2 ⟨show r ≤ supNorm3 p₁ by rw [hp₁m]; exact hrm, hp₁m.le⟩

open Laplacian in
/-- **Chain around the frame.** If `w` has local smooth harmonic representatives on the
`4ρ`-balls centred in the frame, is `L²`-bounded by `M` on the `3ρ`-balls, and is `δ₀`-small on
the `ρ`-ball at `(m, 0, 0)`, then it is `δ₀^{θ^{4N}} M^{1 - θ^{4N}}`-small on every `ρ`-ball
centred in the frame, provided `4 m ≤ N ρ`. -/
theorem frame_chain {w : EuclideanSpace ℝ (Fin 3) → ℝ} {r m ρ M δ₀ : ℝ} {N : ℕ} (hN : 0 < N)
    (hρ : 0 < ρ) (hM : 0 ≤ M) (hδ₀ : 0 ≤ δ₀) (hr : 0 < r) (hlen : 4 * m ≤ N * ρ)
    (hrep : ∀ x ∈ frameSet r m, ∃ U : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ U ∧
      (∀ y ∈ ball x (4 * ρ), Δ U y = 0) ∧ ∀ᵐ y ∂(volume.restrict (ball x (4 * ρ))), w y = U y)
    (hbig : ∀ x ∈ frameSet r m, ∫ y in closedBall x (3 * ρ), w y ^ 2 ≤ M)
    (h0 : ∫ y in closedBall (frontPoint m) ρ, w y ^ 2 ≤ δ₀) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ frameSet r m) :
    ∫ y in closedBall z ρ, w y ^ 2 ≤
      δ₀ ^ (chainExponent ^ (4 * N)) * M ^ (1 - chainExponent ^ (4 * N)) := by
  obtain ⟨hθ0, hθ1⟩ := chainExponent_mem
  set t := chainExponent ^ N with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t < 1 := pow_lt_one₀ hθ0.le hθ1 hN.ne'
  have hm : 0 ≤ m := (hr.trans_le hz.1).le.trans hz.2
  have hfront : supNorm3 (frontPoint m) ≤ m := by
    simp [supNorm3, frontPoint, abs_of_nonneg hm, hm]
  obtain ⟨p₁, p₂, p₃, h₁, h₂, h₃, s₄, s₃, s₂, s₁⟩ := frame_path hr hz
  have hzm : supNorm3 z ≤ m := hz.2
  have len : ∀ {a b : EuclideanSpace ℝ (Fin 3)}, supNorm3 a ≤ m → supNorm3 b ≤ m →
      ‖b - a‖ ≤ N * ρ := fun ha hb ↦ (norm_sub_le_of_supNorm3 ha hb).trans hlen
  have e₁ := segment_chain hN hρ hM hδ₀ hrep hbig s₄ (len hfront h₃) h0
  have e₂ := segment_chain hN hρ hM (by positivity) hrep hbig s₃ (len h₃ h₂) e₁
  rw [rpow_chain_compose hδ₀ hM ht1.le ht0 ht1] at e₂
  have htt : t * t ≤ 1 := by nlinarith
  have e₃ := segment_chain hN hρ hM (by positivity) hrep hbig s₂ (len h₂ h₁) e₂
  rw [rpow_chain_compose hδ₀ hM htt ht0 ht1] at e₃
  have httt : t * t * t ≤ 1 := by nlinarith [mul_nonneg ht0 ht0]
  have e₄ := segment_chain hN hρ hM (by positivity) hrep hbig s₁ (len h₁ hzm) e₃
  rw [rpow_chain_compose hδ₀ hM httt ht0 ht1] at e₄
  have hp : chainExponent ^ (4 * N) = t * t * t * t := by rw [ht, mul_comm, pow_mul]; ring
  rwa [hp]

end FrameChain

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceToInterior3D
