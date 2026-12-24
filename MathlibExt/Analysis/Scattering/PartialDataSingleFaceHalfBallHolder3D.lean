/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D

/-!
# Hölder-type half-ball estimate from pointwise Cauchy data (AH89, rung 2, piece a3)

`halfBall_holder_of_cauchy` turns the half-ball three-ball inequality with a Cauchy-data error
(`halfBall_three_ball`, piece a2) into a plain `L²` bound near the face. Inputs: `P` on or below
the face, a priori bounds (`L²` of `u` and `Z_P u`, sup of `Z_P u`, `∂ₙ Z_P u`, `∂ₙ² u`), and
the size `ε` of the Cauchy data `u, ∂ₙ u` on the face disc. Output:
`∫_{H ∩ B̄_ρ} u² ≤ C · e^E · (capMean + δ)^θ · (outer + δ)^{1-θ}` for every `δ > 0`, every
`ρ < r₂`, with every constant explicit.

## Route

* `abs_wFace_le`: a weighted face integral is at most `s²/2 · sup · (2s)ⁿ` (the face disc lies
  in a box); this bounds the three face integrals of piece a2 by `cauchyEta`.
* `abs_le_on_cap`: on the cap `H ∩ B̄(P, r₁)`, of height `h = r₁ + P_last`, a two-step mean value
  argument along the normal gives `|u| ≤ ε + h ε + K h²`; `setIntegral_sq_le_on_cap` integrates it.
* `setIntegral_sq_le_wInt`: `(r² - ρ²)/2 · ∫_{H ∩ B̄_ρ} u² ≤ ∫_H w_r u²`.
* Exponentiate the log inequality of piece a2.

For the log-log route (piece b), `δ` and `r₁` are chosen in terms of `ε`; for example
`r₁ - |P_last| ≍ ε^{1/2}` makes `capMean ≲ ε²`, and `δ ≍ √η ≍ √ε` keeps `E` bounded.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallHolder3D

open MeasureTheory Set Metric Filter
open scoped Topology ContDiff
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallThreeBall3D

variable {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

/-! ## Section 1: face integrals from pointwise bounds -/

theorem face_apply_castSucc (x' : Fin n → ℝ) (i : Fin n) : face x' (Fin.castSucc i) = x' i := by
  simp only [face, slicePt, Fin.insertNth_last']
  exact Fin.snoc_castSucc (α := fun _ ↦ ℝ) _ _ _

/-- The face disc `{x' | face x' ∈ B̄(P, s)}` lies in a box of side `2 s`. -/
theorem face_mem_closedBall_subset (P : 𝔼 n) (s : ℝ) :
    {x' : Fin n → ℝ | face x' ∈ closedBall P s} ⊆
      Icc (fun i ↦ P (Fin.castSucc i) - s) (fun i ↦ P (Fin.castSucc i) + s) := by
  intro x' hx
  simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm] at hx
  have h : ∀ i, |x' i - P (Fin.castSucc i)| ≤ s := fun i ↦ by
    have := PiLp.norm_apply_le (face x' - P) (Fin.castSucc i)
    rw [PiLp.sub_apply, face_apply_castSucc, Real.norm_eq_abs] at this
    linarith
  exact ⟨fun i ↦ by linarith [(abs_le.mp (h i)).1], fun i ↦ by linarith [(abs_le.mp (h i)).2]⟩

/-- A weighted face integral is at most `s²/2 · A · (2s)ⁿ` if `|F| ≤ A` on the face disc. -/
theorem abs_wFace_le {P : 𝔼 n} {s A : ℝ} (hs : 0 ≤ s) {F : (𝔼 n) → ℝ}
    (hF : ∀ x', face x' ∈ closedBall P s → |F (face x')| ≤ A) (hA : 0 ≤ A) :
    |wFace P s F| ≤ s ^ 2 / 2 * A * (2 * s) ^ n := by
  set a : Fin n → ℝ := fun i ↦ P (Fin.castSucc i) - s
  set b : Fin n → ℝ := fun i ↦ P (Fin.castSucc i) + s
  have hab : a ≤ b := fun i ↦ by simp only [a, b]; linarith
  have hi : Integrable (fun x' : Fin n → ℝ ↦ (Icc a b).indicator (fun _ ↦ s ^ 2 / 2 * A) x') :=
    (integrableOn_const (C := s ^ 2 / 2 * A) (by
      simpa using (measure_Icc_lt_top (a := a) (b := b)).ne)).integrable_indicator measurableSet_Icc
  have h := norm_integral_le_of_norm_le
    (f := fun x' ↦ ballWeight s (face x' - P) * F (face x')) hi (Eventually.of_forall fun x' ↦ ?_)
  · rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Icc_pi_toReal hab, Real.norm_eq_abs] at h
    simp only [a, b, add_sub_sub_cancel, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      at h
    rw [wFace]
    calc _ ≤ (s + s) ^ n * (s ^ 2 / 2 * A) := h
      _ = _ := by rw [← two_mul]; ring
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ballWeight_nonneg hs _)]
    by_cases hx : face x' ∈ closedBall P s
    · rw [indicator_of_mem (face_mem_closedBall_subset P s hx)]
      exact mul_le_mul (ballWeight_le _) (hF x' hx) (abs_nonneg _) (by positivity)
    · rw [ballWeight_sub_eq_zero hx, zero_mul]
      exact indicator_nonneg (fun _ _ ↦ by positivity) _

/-! ## Section 2: the thin cap `H ∩ B̄(P, r)` and a Taylor bound from the Cauchy data -/

theorem face_apply_last (x' : Fin n → ℝ) : face x' (Fin.last n) = 0 := slicePt_apply_self _ _ _

theorem eLast_apply_castSucc (i : Fin n) : eLast n (Fin.castSucc i) = 0 := by
  simp [eLast, Fin.castSucc_ne_last]

theorem eLast_apply_last : eLast n (Fin.last n) = 1 := by simp [eLast]

/-- Every point is its face foot plus its height times `e_last`. -/
theorem eq_face_add (x : 𝔼 n) :
    x = face (fun i ↦ x (Fin.castSucc i)) + x (Fin.last n) • eLast n := by
  ext k
  induction k using Fin.lastCases with
  | last => simp [face_apply_last, eLast_apply_last]
  | cast i => simp [face_apply_castSucc, eLast_apply_castSucc]

/-- The vertical segment from the face foot of `x` to `x` stays in `B̄(P, r)` when `P` lies on
or below the face. -/
theorem face_add_mem_closedBall {P x : 𝔼 n} {r τ : ℝ} (hP : P (Fin.last n) ≤ 0)
    (hx : x ∈ closedBall P r) (hτ0 : 0 ≤ τ) (hτ : τ ≤ x (Fin.last n)) :
    face (fun i ↦ x (Fin.castSucc i)) + τ • eLast n ∈ closedBall P r := by
  rw [mem_closedBall, dist_eq_norm] at hx ⊢
  refine le_trans ?_ hx
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun k _ ↦ ?_)
  induction k using Fin.lastCases with
  | last =>
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, face_apply_last, eLast_apply_last,
      smul_eq_mul, mul_one, zero_add, Real.norm_eq_abs, sq_abs]
    nlinarith
  | cast i => simp [face_apply_castSucc, eLast_apply_castSucc]

theorem hasDerivAt_line {h : (𝔼 n) → ℝ} (hh : Differentiable ℝ h) (b v : 𝔼 n) (τ : ℝ) :
    HasDerivAt (fun τ ↦ h (b + τ • v)) (pd v h (b + τ • v)) τ := by
  have hp : HasDerivAt (fun τ : ℝ ↦ b + τ • v) v τ := by
    simpa using ((hasDerivAt_id τ).smul_const v).const_add b
  exact (hh _).hasFDerivAt.comp_hasDerivAt τ hp

/-- **Taylor bound on the cap.** If `P` lies on or below the face, `|u| ≤ ε` and `|∂ₙ u| ≤ ε` on
the face disc and `|∂ₙ² u| ≤ K` on `B̄(P, r) ∩ {x_last ≥ 0}`, then on `H ∩ B̄(P, r)`, whose
height is at most `h = r + P_last`, `|u| ≤ ε + h ε + K h²`. -/
theorem abs_le_on_cap {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {r ε K : ℝ}
    (hP : P (Fin.last n) ≤ 0) (hK : 0 ≤ K)
    (hface : ∀ x', face x' ∈ closedBall P r → |u (face x')| ≤ ε ∧ |pd (eLast n) u (face x')| ≤ ε)
    (hK2 : ∀ y ∈ closedBall P r, 0 ≤ y (Fin.last n) → |pd (eLast n) (pd (eLast n) u) y| ≤ K)
    {x : 𝔼 n} (hx : x ∈ upperHalf n ∩ closedBall P r) :
    |u x| ≤ ε + (r + P (Fin.last n)) * ε + K * (r + P (Fin.last n)) ^ 2 := by
  set e := eLast n
  set x' : Fin n → ℝ := fun i ↦ x (Fin.castSucc i)
  set b := face x'
  set t := x (Fin.last n)
  have ht0 : 0 < t := hx.1
  have hth : t ≤ r + P (Fin.last n) := by
    have h1 := PiLp.norm_apply_le (x - P) (Fin.last n)
    have h2 : ‖x - P‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx.2
    rw [PiLp.sub_apply, Real.norm_eq_abs] at h1
    linarith [le_abs_self (x (Fin.last n) - P (Fin.last n))]
  have hseg : ∀ τ ∈ Icc 0 t, b + τ • e ∈ closedBall P r ∧ 0 ≤ (b + τ • e) (Fin.last n) := by
    intro τ hτ
    refine ⟨face_add_mem_closedBall hP hx.2 hτ.1 hτ.2, ?_⟩
    simp [b, e, face_apply_last, eLast_apply_last, hτ.1]
  have hb : b ∈ closedBall P r := by simpa using (hseg 0 ⟨le_rfl, ht0.le⟩).1
  obtain ⟨hA, hB⟩ := hface x' hb
  have hu1 : Differentiable ℝ u := hu.differentiable (by simp)
  have hpd1 : Differentiable ℝ (pd e u) := (contDiff_pd hu e).differentiable (by simp)
  set B := pd e u b
  -- first derivative stays within `K τ` of its face value
  have h1 : ∀ τ ∈ Icc 0 t, |pd e u (b + τ • e) - B| ≤ K * τ := by
    intro τ hτ
    have hd : ∀ σ ∈ Icc 0 τ, HasDerivAt (fun σ ↦ pd e u (b + σ • e))
        (pd e (pd e u) (b + σ • e)) σ := fun σ _ ↦ hasDerivAt_line hpd1 b e σ
    have hbd : ∀ σ ∈ Icc 0 τ, |pd e (pd e u) (b + σ • e)| ≤ K := fun σ hσ ↦ by
      have := hseg σ ⟨hσ.1, hσ.2.trans hτ.2⟩
      exact hK2 _ this.1 this.2
    have up := sub_le_of_hasDerivAt_le (m := K) hτ.1 hd fun σ hσ ↦ (abs_le.mp (hbd σ hσ)).2
    have lo := le_sub_of_le_hasDerivAt (m := -K) hτ.1 hd fun σ hσ ↦ (abs_le.mp (hbd σ hσ)).1
    simp only [zero_smul, add_zero] at up lo
    rw [abs_le]; constructor <;> nlinarith
  -- second step
  have hd2 : ∀ τ ∈ Icc 0 t, HasDerivAt (fun τ ↦ u (b + τ • e) - τ * B)
      (pd e u (b + τ • e) - B) τ := fun τ _ ↦ by
    have h := (hasDerivAt_line hu1 b e τ).fun_sub ((hasDerivAt_id τ).mul_const B)
    simp only [id, one_mul] at h
    exact h
  have up := sub_le_of_hasDerivAt_le (m := K * t) ht0.le hd2 fun τ hτ ↦
    ((abs_le.mp (h1 τ hτ)).2).trans (mul_le_mul_of_nonneg_left hτ.2 hK)
  have lo := le_sub_of_le_hasDerivAt (m := -(K * t)) ht0.le hd2 fun τ hτ ↦ by
    have := (abs_le.mp (h1 τ hτ)).1
    nlinarith [hτ.2]
  simp only [zero_smul, add_zero, zero_mul, sub_zero] at up lo
  have hx' : u x = u (b + t • e) := by rw [← eq_face_add x]
  rw [hx']
  have hBt : |t * B| ≤ (r + P (Fin.last n)) * ε := by
    rw [abs_mul, abs_of_pos ht0]; exact mul_le_mul hth hB (abs_nonneg _) (by linarith)
  have hKt : K * t * t ≤ K * (r + P (Fin.last n)) ^ 2 := by
    have : t * t ≤ (r + P (Fin.last n)) ^ 2 := by nlinarith
    nlinarith
  have hAb := abs_le.mp hA
  have hBb := abs_le.mp hBt
  rw [abs_le]; constructor <;> nlinarith

/-- `L²` bound on the cap from the pointwise Taylor bound. -/
theorem setIntegral_sq_le_on_cap {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {r ε K : ℝ}
    (hP : P (Fin.last n) ≤ 0) (hK : 0 ≤ K)
    (hface : ∀ x', face x' ∈ closedBall P r → |u (face x')| ≤ ε ∧ |pd (eLast n) u (face x')| ≤ ε)
    (hK2 : ∀ y ∈ closedBall P r, 0 ≤ y (Fin.last n) → |pd (eLast n) (pd (eLast n) u) y| ≤ K) :
    ∫ x in upperHalf n ∩ closedBall P r, u x ^ 2 ≤
      (ε + (r + P (Fin.last n)) * ε + K * (r + P (Fin.last n)) ^ 2) ^ 2 *
        volume.real (closedBall P r) := by
  set C := ε + (r + P (Fin.last n)) * ε + K * (r + P (Fin.last n)) ^ 2
  have hfin : volume (upperHalf n ∩ closedBall P r) < ⊤ :=
    (measure_mono inter_subset_right).trans_lt measure_closedBall_lt_top
  have h := norm_setIntegral_le_of_norm_le_const (f := fun x ↦ u x ^ 2) (C := C ^ 2) hfin
    fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_on_cap hu hP hK hface hK2 hx) 2
  rw [Real.norm_eq_abs] at h
  refine (le_abs_self _).trans (h.trans ?_)
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right
    measure_closedBall_lt_top.ne) (sq_nonneg _)

/-- `(r² - ρ²)/2 · ∫_{H ∩ B̄_ρ} f² ≤ ∫_H w_r f²` for `0 ≤ ρ ≤ r`. -/
theorem setIntegral_sq_le_wInt (P : 𝔼 n) {ρ r : ℝ} (hρ : 0 ≤ ρ) (hρr : ρ ≤ r) {f : (𝔼 n) → ℝ}
    (hf : Continuous f) :
    (r ^ 2 - ρ ^ 2) / 2 * ∫ x in upperHalf n ∩ closedBall P ρ, f x ^ 2 ≤
      wInt P r (fun x ↦ f x ^ 2) := by
  have hi : IntegrableOn (fun x ↦ (closedBall P ρ).indicator (fun x ↦ f x ^ 2) x) (upperHalf n) :=
    ((hf.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall P ρ)).integrable_indicator
      measurableSet_closedBall |>.integrableOn
  rw [← setIntegral_indicator measurableSet_closedBall, ← integral_const_mul]
  refine setIntegral_mono_on (hi.const_mul _)
    (integrable_ballWeight_mul P r (hf.pow 2)).integrableOn measurableSet_upperHalf fun x _ ↦ ?_
  by_cases hx : x ∈ closedBall P ρ
  · rw [indicator_of_mem hx]
    have hn : ‖x - P‖ ≤ ρ := by simpa [mem_closedBall, dist_eq_norm] using hx
    rw [ballWeight_of_le (hn.trans hρr)]
    have : ‖x - P‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [indicator_of_notMem hx, mul_zero]
    exact mul_nonneg (ballWeight_nonneg (hρ.trans hρr) _) (sq_nonneg _)

/-! ## Section 3: the Hölder-type half-ball estimate -/

/-- Size of the three face integrals of `halfBall_three_ball` in terms of the pointwise sizes:
`ε` for the Cauchy data `u, ∂ₙ u` and `K` for `Z_P u, ∂ₙ Z_P u` on the face disc of radius `r₃`. -/
def cauchyEta (n : ℕ) (r₃ d ε K : ℝ) : ℝ :=
  r₃ ^ 2 / 2 * (2 * r₃) ^ n * (d * (ε ^ 2 + ε * K) + 2 * (ε * K))

/-- Bound for the inner mean `m r₁` on the cap of height `h = r₁ + P_last`. -/
def capMean (n : ℕ) (r₁ h ε K V : ℝ) : ℝ :=
  (r₁ ^ (n + 3))⁻¹ * (r₁ ^ 2 / 2 * ((ε + h * ε + K * h ^ 2) ^ 2 * V))

theorem face_weight_mono {s r₃ A : ℝ} (hs : 0 ≤ s) (hs3 : s ≤ r₃) (hA : 0 ≤ A) :
    s ^ 2 / 2 * A * (2 * s) ^ n ≤ r₃ ^ 2 / 2 * (2 * r₃) ^ n * A := by
  have h1 : s ^ 2 ≤ r₃ ^ 2 := pow_le_pow_left₀ hs hs3 2
  have h2 : (2 * s) ^ n ≤ (2 * r₃) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
  have h3 : 0 ≤ (2 * s) ^ n := by positivity
  calc s ^ 2 / 2 * A * (2 * s) ^ n = (s ^ 2 / 2 * (2 * s) ^ n) * A := by ring
    _ ≤ (r₃ ^ 2 / 2 * (2 * r₃) ^ n) * A := by
      apply mul_le_mul_of_nonneg_right _ hA
      apply mul_le_mul (by linarith) h2 h3 (by positivity)

open Laplacian in
/-- **Hölder-type half-ball estimate from pointwise Cauchy data (AH89 rung 2, piece a3).**
`H = {x_last > 0}`, `P` on or below the face (`P_last ≤ 0`), `u` smooth with `Δ u = 0` on
`H ∩ B(P, R)`, `0 < r₁ < r₂ < r₃ < R`, `0 ≤ ρ < r₂`, `δ > 0`. Assume
* a priori: `∫_{H ∩ B̄_{r₃}} u² ≤ M`, `∫_{H ∩ B̄_{r₃}} (Z_P u)² ≤ M`, and
  `|Z_P u|, |∂ₙ Z_P u|, |∂ₙ² u| ≤ K` on `B̄_{r₃} ∩ {x_last ≥ 0}`;
* Cauchy data: `|u| ≤ ε` and `|∂ₙ u| ≤ ε` on the face disc `{x_last = 0} ∩ B̄_{r₃}`.
Then, with `θ = log (r₃/r₂) / log (r₃/r₁)`, `η = cauchyEta n r₃ |P_last| ε K`,
`h = r₁ + P_last` (the height of the cap `H ∩ B̄_{r₁}`) and `V = |B̄_{r₁}|`,
`∫_{H ∩ B̄_ρ} u² ≤ 2 r₂^{N+2} / (r₂² - ρ²) · e^E · (capMean + δ)^θ · (r₃^{-N} M / 2 + δ)^{1-θ}`,
`E = halfBallError n r₁ r₃ η M δ`. With `P` strictly below the face, `r₁` close to `|P_last|`
makes the cap thin (`h` small), and then `capMean ≲ (ε + K h²)²` is small. -/
theorem halfBall_holder_of_cauchy {P : 𝔼 n} {u : (𝔼 n) → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hΔ : ∀ x ∈ upperHalf n ∩ ball P R, Δ u x = 0) (hP : P (Fin.last n) ≤ 0)
    {r₁ r₂ r₃ ρ ε K M δ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) (h3 : r₃ < R)
    (hρ : 0 ≤ ρ) (hρ2 : ρ < r₂) (hδ : 0 < δ) (hε : 0 ≤ ε) (hK : 0 ≤ K)
    (hM₀ : ∫ x in upperHalf n ∩ closedBall P r₃, u x ^ 2 ≤ M)
    (hM₁ : ∫ x in upperHalf n ∩ closedBall P r₃, eulerAt P u x ^ 2 ≤ M)
    (hface : ∀ x', face x' ∈ closedBall P r₃ →
      |u (face x')| ≤ ε ∧ |pd (eLast n) u (face x')| ≤ ε)
    (hsup : ∀ y ∈ closedBall P r₃, 0 ≤ y (Fin.last n) →
      |eulerAt P u y| ≤ K ∧ |pd (eLast n) (eulerAt P u) y| ≤ K ∧
        |pd (eLast n) (pd (eLast n) u) y| ≤ K) :
    ∫ x in upperHalf n ∩ closedBall P ρ, u x ^ 2 ≤
      2 * r₂ ^ (n + 3) / (r₂ ^ 2 - ρ ^ 2) *
        (Real.exp (halfBallError n r₁ r₃ (cauchyEta n r₃ |P (Fin.last n)| ε K) M δ) *
          (capMean n r₁ (r₁ + P (Fin.last n)) ε K (volume.real (closedBall P r₁)) + δ) ^
            threeBallExponent r₁ r₂ r₃ *
          ((r₃ ^ (n + 3))⁻¹ * (r₃ ^ 2 / 2 * M) + δ) ^ (1 - threeBallExponent r₁ r₂ r₃)) := by
  have h2 : 0 < r₂ := h1.trans h12
  have hr3 : 0 < r₃ := h2.trans h23
  set d := |P (Fin.last n)|
  set η := cauchyEta n r₃ d ε K
  set S := r₃ ^ 2 / 2 * (2 * r₃) ^ n
  have hS : 0 ≤ S := by positivity
  have hd : 0 ≤ d := abs_nonneg _
  have hfaceS : ∀ s ≤ r₃, ∀ x', face x' ∈ closedBall P s →
      (|u (face x')| ≤ ε ∧ |pd (eLast n) u (face x')| ≤ ε) ∧
      |eulerAt P u (face x')| ≤ K ∧ |pd (eLast n) (eulerAt P u) (face x')| ≤ K := by
    intro s hs x' hx
    have hx3 : face x' ∈ closedBall P r₃ := closedBall_subset_closedBall hs hx
    have h0 : 0 ≤ face x' (Fin.last n) := by rw [face_apply_last]
    exact ⟨hface x' hx3, (hsup _ hx3 h0).1, (hsup _ hx3 h0).2.1⟩
  -- the three face integrals
  have hΦ₀ : ∀ s ∈ Icc r₁ r₃, |P (Fin.last n) * wFace P s (fun x ↦ u x ^ 2)| ≤ η := by
    intro s hs
    have hs0 : 0 ≤ s := h1.le.trans hs.1
    have hw := abs_wFace_le (P := P) (A := ε ^ 2) hs0 (F := fun x ↦ u x ^ 2)
      (fun x' hx ↦ by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfaceS s hs.2 x' hx).1.1 2)
      (sq_nonneg _)
    rw [abs_mul]
    calc d * |wFace P s (fun x ↦ u x ^ 2)| ≤ d * (S * ε ^ 2) :=
          mul_le_mul_of_nonneg_left (hw.trans (face_weight_mono hs0 hs.2 (sq_nonneg _))) hd
      _ ≤ η := by
        have : S * (d * (ε ^ 2 + ε * K) + 2 * (ε * K)) - d * (S * ε ^ 2) =
            S * d * (ε * K) + 2 * S * (ε * K) := by ring
        have : 0 ≤ S * d * (ε * K) + 2 * S * (ε * K) := by positivity
        simp only [η, cauchyEta, S] at *; linarith
  have hΦ₁ : ∀ s ∈ Icc r₁ r₃, |P (Fin.last n) * wFace P s (fun x ↦ u x * eulerAt P u x)| ≤ η := by
    intro s hs
    have hs0 : 0 ≤ s := h1.le.trans hs.1
    have hw := abs_wFace_le (P := P) (A := ε * K) hs0 (F := fun x ↦ u x * eulerAt P u x)
      (fun x' hx ↦ by
        have h := hfaceS s hs.2 x' hx
        rw [abs_mul]; exact mul_le_mul h.1.1 h.2.1 (abs_nonneg _) hε)
      (mul_nonneg hε hK)
    rw [abs_mul]
    calc d * |wFace P s (fun x ↦ u x * eulerAt P u x)| ≤ d * (S * (ε * K)) :=
          mul_le_mul_of_nonneg_left (hw.trans (face_weight_mono hs0 hs.2 (mul_nonneg hε hK))) hd
      _ ≤ η := by
        have : S * (d * (ε ^ 2 + ε * K) + 2 * (ε * K)) - d * (S * (ε * K)) =
            S * d * ε ^ 2 + 2 * S * (ε * K) := by ring
        have : 0 ≤ S * d * ε ^ 2 + 2 * S * (ε * K) := by positivity
        simp only [η, cauchyEta, S] at *; linarith
  have hΓ : ∀ σ ∈ Ioc 0 r₃, |wFace P σ (greenFlux P u)| ≤ η := by
    intro σ hσ
    have hw := abs_wFace_le (P := P) (A := 2 * (ε * K)) hσ.1.le (F := greenFlux P u)
      (fun x' hx ↦ by
        have h := hfaceS σ hσ.2 x' hx
        have e1 : |u (face x') * pd (eLast n) (eulerAt P u) (face x')| ≤ ε * K := by
          rw [abs_mul]; exact mul_le_mul h.1.1 h.2.2 (abs_nonneg _) hε
        have e2 : |eulerAt P u (face x') * pd (eLast n) u (face x')| ≤ ε * K := by
          rw [abs_mul, mul_comm ε]; exact mul_le_mul h.2.1 h.1.2 (abs_nonneg _) hK
        change |u (face x') * pd (eLast n) (eulerAt P u) (face x') -
          eulerAt P u (face x') * pd (eLast n) u (face x')| ≤ 2 * (ε * K)
        exact (abs_sub _ _).trans (by linarith))
      (by positivity)
    refine (hw.trans (face_weight_mono hσ.1.le hσ.2 (by positivity))).trans ?_
    have : S * (d * (ε ^ 2 + ε * K) + 2 * (ε * K)) - S * (2 * (ε * K)) =
        S * (d * (ε ^ 2 + ε * K)) := by ring
    have : 0 ≤ S * (d * (ε ^ 2 + ε * K)) := by positivity
    simp only [η, cauchyEta, S] at *; linarith
  have hmain := halfBall_three_ball hu hΔ h1 h12 h23 h3 hδ hM₀ hM₁ hΦ₀ hΦ₁ hΓ
  -- bounds for the inner and outer means
  set θ := threeBallExponent r₁ r₂ r₃
  obtain ⟨hθ0, hθ1⟩ := threeBallExponent_mem h1 h12 h23
  set μ₁ := capMean n r₁ (r₁ + P (Fin.last n)) ε K (volume.real (closedBall P r₁))
  set μ₃ := (r₃ ^ (n + 3))⁻¹ * (r₃ ^ 2 / 2 * M)
  have hm₁0 : 0 ≤ halfBallMean P u r₁ :=
    mul_nonneg (by positivity) (wInt_nonneg_of_sq P h1.le u)
  have hm₃0 : 0 ≤ halfBallMean P u r₃ :=
    mul_nonneg (by positivity) (wInt_nonneg_of_sq P hr3.le u)
  have hm₂0 : 0 ≤ halfBallMean P u r₂ :=
    mul_nonneg (by positivity) (wInt_nonneg_of_sq P h2.le u)
  have hm₁ : halfBallMean P u r₁ ≤ μ₁ := by
    have hcap := setIntegral_sq_le_on_cap (r := r₁) hu hP hK
      (fun x' hx ↦ hface x' (closedBall_subset_closedBall (h12.trans h23).le hx))
      (fun y hy hy0 ↦ (hsup y (closedBall_subset_closedBall (h12.trans h23).le hy) hy0).2.2)
    have hw := wInt_sq_le_ball P (le_refl r₁) hu.continuous
    simp only [halfBallMean, μ₁, capMean]
    refine mul_le_mul_of_nonneg_left (hw.trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left hcap (by positivity)
  have hm₃ : halfBallMean P u r₃ ≤ μ₃ := by
    have hw := wInt_sq_le_ball P (le_refl r₃) hu.continuous
    simp only [halfBallMean, μ₃]
    exact mul_le_mul_of_nonneg_left (hw.trans (mul_le_mul_of_nonneg_left hM₀ (by positivity)))
      (by positivity)
  have hl1 : Real.log (halfBallMean P u r₁ + δ) ≤ Real.log (μ₁ + δ) :=
    Real.log_le_log (by linarith) (by linarith)
  have hl3 : Real.log (halfBallMean P u r₃ + δ) ≤ Real.log (μ₃ + δ) :=
    Real.log_le_log (by linarith) (by linarith)
  set E := halfBallError n r₁ r₃ η M δ
  have hlog : Real.log (halfBallMean P u r₂ + δ) ≤
      θ * Real.log (μ₁ + δ) + (1 - θ) * Real.log (μ₃ + δ) + E := by
    nlinarith [mul_le_mul_of_nonneg_left hl1 hθ0.le,
      mul_le_mul_of_nonneg_left hl3 (by linarith : (0 : ℝ) ≤ 1 - θ)]
  have hμ₁ : 0 < μ₁ + δ := by linarith
  have hμ₃ : 0 < μ₃ + δ := by linarith
  have hexp : halfBallMean P u r₂ ≤ Real.exp E * (μ₁ + δ) ^ θ * (μ₃ + δ) ^ (1 - θ) := by
    have hpos : 0 < halfBallMean P u r₂ + δ := by linarith
    have := Real.exp_le_exp.mpr hlog
    rw [Real.exp_log hpos, Real.exp_add, Real.exp_add] at this
    rw [Real.rpow_def_of_pos hμ₁, Real.rpow_def_of_pos hμ₃]
    calc halfBallMean P u r₂ ≤ halfBallMean P u r₂ + δ := by linarith
      _ ≤ _ := this
      _ = _ := by rw [mul_comm (Real.log (μ₁ + δ)), mul_comm (Real.log (μ₃ + δ))]; ring
  -- back to plain `L²`
  have hlow := setIntegral_sq_le_wInt P hρ hρ2.le hu.continuous (f := u)
  have hr2p : 0 < r₂ ^ 2 - ρ ^ 2 := by nlinarith
  have hW : wInt P r₂ (fun x ↦ u x ^ 2) = r₂ ^ (n + 3) * halfBallMean P u r₂ := by
    simp only [halfBallMean]; field_simp
  rw [hW] at hlow
  rw [div_mul_eq_mul_div, le_div_iff₀ hr2p]
  have := mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * r₂ ^ (n + 3))
  nlinarith

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceHalfBallHolder3D
