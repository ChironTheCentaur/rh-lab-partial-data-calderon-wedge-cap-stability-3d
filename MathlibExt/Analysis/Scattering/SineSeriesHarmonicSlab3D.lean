/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

/-!
# Exponentially Decaying Sine Series & Weakly Harmonic Slab Propagation in `H¹₀(Q_L)` (AH65-A)

Provides the analytic continuation and harmonic slab uniqueness engine underlying small-patch
partial-data 3D Calderón uniqueness (`SmallPatchCalderonKnownCollar3D`, `AH65-B`):

1. **Section 1 — 1D & 2D Exponentially Decaying Sine Series Identity Theorems:**
   - `sine_series_1D_vanish_of_interval`: any 1D Dirichlet sine series `∑ c_k s_k(t)` with
     exponentially decaying coefficients `|c_k| ≤ M exp(-2 r π (k+1) / L)` (`r > 0`) extends
     holomorphically to the complex strip `{|Im z| < r}`; vanishing on any nonempty open interval
     `(a, b)` forces `c_k = 0` for EVERY `k : ℕ`.
   - `sine_series_2D_vanish_of_rect`: applying the 1D theorem twice yields coefficient vanishing
     `A n₁ n₂ = 0` for any exponentially decaying 2D sine series vanishing on any nonempty open
     rectangle `(a₁, b₁) × (a₂, b₂)`.
2. **Section 2 — 1D Weak-Derivative Constancy & `H¹₀(Q_L)` Free-Test Green Identities:**
   - Smooth 1D step function `smoothStep1D` via `ContDiffBump`, proving
     `ae_eq_zero_of_integral_mul_c2_compact_eq_zero` (via `Measure.ext_of_Ioc`) and
     `ae_eq_const_of_integral_mul_deriv_eq_zero` (1D Du Bois–Reymond constancy on `(a, b)`).
   - `h10_ibp_free_test` and `h10_green_laplacian_free_test`: integration by parts and Green's
     identity on `Q_L` for `w ∈ H¹₀(Q_L)` against arbitrary `C¹` / `C²` test functions WITHOUT
     boundary vanishing on the test function.
3. **Section 3 — Harmonic Front-Slab Series Representation, Patch Vanishing, Sub-Box Vanishing
   & 6-Face Cube Symmetries:**
   - `slab_harmonic_front_series_rep`: any `w ∈ H¹₀(Q_L)` weakly harmonic on the front slab
     `S₀ = {x ∈ Q_L | R₀ < x 0}` has transverse sine projections
     `c_{n₁,n₂}(t) = A_{n₁,n₂} sinh(μ_{n₁,n₂} (L/2 - t))` and
     `d_{n₁,n₂}(t) = -μ_{n₁,n₂} A_{n₁,n₂} cosh(μ_{n₁,n₂} (L/2 - t))` a.e. on `(R₀, L/2)` with
     exponential coefficient decay `|A_{n₁,n₂}| ≤ C_A exp(-(3/4) μ_{n₁,n₂} (L/2 - R₀))`, giving
     uniformly convergent series for `w` and `∂₀ w` on the inner sub-slab `x 0 ∈ ((R₀+L/2)/2, L/2)`.
   - `front_slab_vanish_of_patch_normal_zero`: zero weak normal derivative against separable tests
     supported on an arbitrarily small open rectangle `(a₁, b₁) × (a₂, b₂)` forces `w = 0` a.e. on
     the ENTIRE front slab `S₀`.
   - `front_slab_vanish_of_subbox_zero`: vanishing a.e. on any nonempty open sub-box inside the
     inner sub-slab forces `w = 0` a.e. on the ENTIRE front slab `S₀`.
   - `faceIso` and `pullbackH1Face`: signed coordinate-permutation symmetries of `Q_L` preserving
     `H¹₀(Q_L)` and `h1AnisoBilin L (fun _ => 1)` across all 6 faces.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D

open MeasureTheory Filter Topology Real Matrix
open scoped BigOperators RealInnerProductSpace ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

/-! ## Section 1: 1D & 2D Exponentially Decaying Sine Series Identity Theorems -/

section SineSeriesIdentity

/-- Exponential bound `‖Complex.sin z‖ ≤ exp |z.im|`. -/
theorem norm_complex_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    have hre : (-z * Complex.I).re = z.im := by simp
    rw [hre]; exact Real.exp_le_exp.mpr (le_abs_self _)
  have h2 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    have hre : (z * Complex.I).re = -z.im := by simp
    rw [hre]; exact Real.exp_le_exp.mpr (neg_le_abs _)
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2‖
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
        rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
    _ = Real.exp |z.im| := by ring

/-- Exponential bound `‖Complex.cos z‖ ≤ exp |z.im|`. -/
theorem norm_complex_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos]
  have h1 : ‖Complex.exp (z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    have hre : (z * Complex.I).re = -z.im := by simp
    rw [hre]; exact Real.exp_le_exp.mpr (neg_le_abs _)
  have h2 : ‖Complex.exp (-z * Complex.I)‖ ≤ Real.exp |z.im| := by
    rw [Complex.norm_exp]
    have hre : (-z * Complex.I).re = z.im := by simp
    rw [hre]; exact Real.exp_le_exp.mpr (le_abs_self _)
  calc ‖(Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)) / 2‖
      = ‖Complex.exp (z * Complex.I) + Complex.exp (-z * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (z * Complex.I)‖ + ‖Complex.exp (-z * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 :=
        div_le_div_of_nonneg_right (add_le_add h1 h2) (by norm_num)
    _ = Real.exp |z.im| := by ring

/-- Geometric summability of `exp (-α * (k + 1))` for `α > 0`. -/
theorem summable_exp_neg_nat_succ {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ => Real.exp (-α * ((k : ℝ) + 1))) := by
  have hr_lt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun k : ℕ => (Real.exp (-α)) ^ k) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le hr_lt
  have heq : (fun k : ℕ => Real.exp (-α * ((k : ℝ) + 1))) =
      fun k : ℕ => Real.exp (-α) * (Real.exp (-α)) ^ k := by
    funext k
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; ring
  rw [heq]
  exact hgeom.mul_left _

/-- Summability of `(k + 1) * exp (-α * (k + 1))` for `α > 0`. -/
theorem summable_nat_mul_exp_neg {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * Real.exp (-α * ((k : ℝ) + 1))) := by
  have hhalf : 0 < α / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_exp_neg_nat_succ hhalf).mul_left (2 / α))
  have hlin : (α / 2) * ((k : ℝ) + 1) ≤ Real.exp ((α / 2) * ((k : ℝ) + 1)) := by
    linarith [Real.add_one_le_exp ((α / 2) * ((k : ℝ) + 1))]
  have hbound : ((k : ℝ) + 1) ≤ (2 / α) * Real.exp ((α / 2) * ((k : ℝ) + 1)) := by
    have hmul : (α / 2) * ((k : ℝ) + 1) ≤
        (α / 2) * ((2 / α) * Real.exp ((α / 2) * ((k : ℝ) + 1))) := by
      have : (α / 2) * (2 / α) = 1 := by field_simp [hα.ne']
      rw [← mul_assoc, this, one_mul]; exact hlin
    nlinarith
  calc ((k : ℝ) + 1) * Real.exp (-α * ((k : ℝ) + 1))
      ≤ ((2 / α) * Real.exp ((α / 2) * ((k : ℝ) + 1))) * Real.exp (-α * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le
    _ = (2 / α) * Real.exp (-(α / 2) * ((k : ℝ) + 1)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Uniform bound on `|sineMode1D L k t| ≤ √(2 / L)`. -/
theorem abs_sineMode1D_le {L : ℝ} (k : ℕ) (t : ℝ) :
    |sineMode1D L k t| ≤ Real.sqrt (2 / L) := by
  unfold sineMode1D
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- **1D Exponentially Decaying Sine Series Identity Theorem:**
if `|c k| ≤ M * exp (-2 r π (k + 1) / L)` (`r > 0`) and `∑' k, c k * sineMode1D L k t = 0` on
a nonempty open interval `(a, b)`, then the series vanishes everywhere on `ℝ` and EVERY coefficient
`c k` is zero. -/
theorem sine_series_1D_vanish_of_interval {L r M a b : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hM : 0 ≤ M) (hab : a < b) {c : ℕ → ℝ}
    (hc : ∀ k : ℕ, |c k| ≤ M * Real.exp (-2 * r * (Real.pi * ((k : ℝ) + 1) / L)))
    (hvan : ∀ t ∈ Set.Ioo a b, ∑' k : ℕ, c k * sineMode1D L k t = 0) :
    (∀ t : ℝ, ∑' k : ℕ, c k * sineMode1D L k t = 0) ∧ (∀ k : ℕ, c k = 0) := by
  let U : Set ℂ := {z : ℂ | |z.im| < r}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conv : Convex ℝ U := by
    intro x hx y hy u v hu hv huv
    change |((u : ℂ) * x + (v : ℂ) * y).im| < r
    have him : ((u : ℂ) * x + (v : ℂ) * y).im = u * x.im + v * y.im := by simp
    rw [him]
    calc |u * x.im + v * y.im|
        ≤ |u * x.im| + |v * y.im| := abs_add_le _ _
      _ = u * |x.im| + v * |y.im| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      _ < u * r + v * r := by
          by_cases hu0 : u = 0
          · subst hu0; have hv1 : v = 1 := by linarith
            subst hv1; rw [zero_mul, one_mul, zero_add, zero_mul, one_mul, zero_add]; exact hy
          · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
            have h1 : u * |x.im| < u * r := mul_lt_mul_of_pos_left hx hup
            have h2 : v * |y.im| ≤ v * r := mul_le_mul_of_nonneg_left (le_of_lt hy) hv
            linarith
      _ = r := by rw [← add_mul, huv, one_mul]
  have hU_pre : IsPreconnected U := hU_conv.isPreconnected
  let ω : ℕ → ℝ := fun k => Real.pi * ((k : ℝ) + 1) / L
  let term : ℕ → ℂ → ℂ := fun k z =>
    (c k : ℂ) * (Real.sqrt (2 / L) : ℂ) * Complex.sin ((ω k : ℂ) * (z + (L / 2 : ℂ)))
  let term' : ℕ → ℂ → ℂ := fun k z =>
    (c k : ℂ) * (Real.sqrt (2 / L) : ℂ) * (ω k : ℂ) *
      Complex.cos ((ω k : ℂ) * (z + (L / 2 : ℂ)))
  let S : ℂ → ℂ := fun z => ∑' k : ℕ, term k z
  have hω_pos : ∀ k : ℕ, 0 < ω k := fun k => by dsimp only [ω]; positivity
  have hterm_deriv : ∀ k : ℕ, ∀ z ∈ U, HasDerivAt (term k) (term' k z) z := fun k z _ => by
    have hlin : HasDerivAt (fun w : ℂ => (ω k : ℂ) * (w + (L / 2 : ℂ))) (ω k : ℂ) z := by
      simpa [mul_one] using ((hasDerivAt_id z).add_const (L / 2 : ℂ)).const_mul (ω k : ℂ)
    have hsin : HasDerivAt (fun w : ℂ => Complex.sin ((ω k : ℂ) * (w + (L / 2 : ℂ))))
        (Complex.cos ((ω k : ℂ) * (z + (L / 2 : ℂ))) * (ω k : ℂ)) z := hlin.csin
    refine (hsin.const_mul ((c k : ℂ) * (Real.sqrt (2 / L) : ℂ))).congr_deriv ?_
    dsimp only [term']; ring
  let u : ℕ → ℝ := fun k =>
    (M * Real.sqrt (2 / L) * (Real.pi / L)) * (((k : ℝ) + 1) *
      Real.exp (-(r * Real.pi / L) * ((k : ℝ) + 1)))
  have hu_sum : Summable u :=
    (summable_nat_mul_exp_neg (by positivity : 0 < r * Real.pi / L)).mul_left _
  have hterm'_bd : ∀ k : ℕ, ∀ z ∈ U, ‖term' k z‖ ≤ u k := fun k z hz => by
    dsimp only [term', u]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (hω_pos k)]
    have him : |((ω k : ℂ) * (z + (L / 2 : ℂ))).im| ≤ ω k * r := by
      have h1 : ((ω k : ℂ) * (z + (L / 2 : ℂ))).im = ω k * z.im := by simp
      rw [h1, abs_mul, abs_of_pos (hω_pos k)]
      exact mul_le_mul_of_nonneg_left (le_of_lt hz) (hω_pos k).le
    have hcos : ‖Complex.cos ((ω k : ℂ) * (z + (L / 2 : ℂ)))‖ ≤ Real.exp (ω k * r) :=
      (norm_complex_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
    have hck := hc k
    have hstep1 : |c k| * Real.sqrt (2 / L) * ω k *
        ‖Complex.cos ((ω k : ℂ) * (z + (L / 2 : ℂ)))‖ ≤
        (M * Real.exp (-2 * r * ω k)) * Real.sqrt (2 / L) * ω k * Real.exp (ω k * r) := by
      have h1 := mul_le_mul_of_nonneg_right hck (Real.sqrt_nonneg (2 / L))
      have h2 := mul_le_mul_of_nonneg_right h1 (hω_pos k).le
      exact mul_le_mul h2 hcos (norm_nonneg _) (by positivity)
    refine hstep1.trans_eq ?_
    have hexp : Real.exp (-2 * r * ω k) * Real.exp (ω k * r) =
        Real.exp (-(r * Real.pi / L) * ((k : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [ω]; ring
    calc (M * Real.exp (-2 * r * ω k)) * Real.sqrt (2 / L) * ω k * Real.exp (ω k * r)
        = M * Real.sqrt (2 / L) * ω k * (Real.exp (-2 * r * ω k) * Real.exp (ω k * r)) := by ring
      _ = M * Real.sqrt (2 / L) * ω k * Real.exp (-(r * Real.pi / L) * ((k : ℝ) + 1)) := by
          rw [hexp]
      _ = M * Real.sqrt (2 / L) * (Real.pi / L) *
            (((k : ℝ) + 1) * Real.exp (-(r * Real.pi / L) * ((k : ℝ) + 1))) := by
          dsimp only [ω]; ring
  have hreal_summable : ∀ t : ℝ, Summable (fun k : ℕ => c k * sineMode1D L k t) := fun t => by
    refine Summable.of_norm_bounded
      ((summable_exp_neg_nat_succ (by positivity : 0 < 2 * r * Real.pi / L)).mul_left
        (M * Real.sqrt (2 / L))) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul]
    calc |c k| * |sineMode1D L k t|
        ≤ (M * Real.exp (-2 * r * ω k)) * Real.sqrt (2 / L) :=
          mul_le_mul (hc k) (abs_sineMode1D_le k t) (abs_nonneg _) (by positivity)
      _ = M * Real.sqrt (2 / L) * Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1)) := by
          dsimp only [ω]; ring_nf
  have hterm_real : ∀ (t : ℝ) (k : ℕ),
      term k (t : ℂ) = ((c k * sineMode1D L k t : ℝ) : ℂ) := fun t k => by
    dsimp only [term, ω]; unfold sineMode1D
    push_cast; ring
  have hS_real : ∀ t : ℝ, S (t : ℂ) = ((∑' k : ℕ, c k * sineMode1D L k t : ℝ) : ℂ) := fun t => by
    dsimp only [S]
    simp_rw [hterm_real t]
    exact (Complex.ofRealCLM.map_tsum (hreal_summable t)).symm
  have h0U : (0 : ℂ) ∈ U := by change |(0 : ℂ).im| < r; simpa using hr
  have hsum0 : Summable (fun k : ℕ => term k 0) := by
    have h0' : (0 : ℂ) = ((0 : ℝ) : ℂ) := by simp
    rw [h0']
    simp_rw [hterm_real 0]
    exact Complex.ofRealCLM.summable (hreal_summable 0)
  have hS_diff : DifferentiableOn ℂ S U := fun z hz =>
    (hasDerivAt_tsum_of_isPreconnected hu_sum hU_open hU_pre hterm_deriv hterm'_bd h0U hsum0
      hz).differentiableAt.differentiableWithinAt
  have hS_an : AnalyticOnNhd ℂ S U := hS_diff.analyticOnNhd hU_open
  let x₀ : ℝ := (a + b) / 2
  have hx₀U : (x₀ : ℂ) ∈ U := by change |((x₀ : ℂ)).im| < r; simpa using hr
  have hfreq : ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), S z = 0 := by
    rw [Filter.frequently_iff]
    intro s hs
    rcases Metric.mem_nhdsWithin_iff.mp hs with ⟨ε, hε, hsub⟩
    let δ : ℝ := min (ε / 2) ((b - a) / 4)
    have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
    refine ⟨((x₀ + δ : ℝ) : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, show x₀ + δ - x₀ = δ by ring, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · intro heq
      have hre := congrArg Complex.re heq
      simp only [Complex.ofReal_re] at hre
      linarith
    · rw [hS_real (x₀ + δ)]
      have hmem : x₀ + δ ∈ Set.Ioo a b := by
        have hδb : δ ≤ (b - a) / 4 := min_le_right _ _
        dsimp only [x₀]; exact ⟨by linarith, by linarith⟩
      rw [hvan (x₀ + δ) hmem, Complex.ofReal_zero]
  have hS_all0 : Set.EqOn S 0 U :=
    hS_an.eqOn_zero_of_preconnected_of_frequently_eq_zero hU_pre hx₀U hfreq
  have hall_real : ∀ t : ℝ, ∑' k : ℕ, c k * sineMode1D L k t = 0 := fun t => by
    have htU : (t : ℂ) ∈ U := by change |((t : ℂ)).im| < r; simpa using hr
    have h0 := hS_all0 htU
    rw [hS_real t] at h0
    exact Complex.ofReal_eq_zero.mp h0
  refine ⟨hall_real, fun m => ?_⟩
  -- Project onto `sineMode1D L m` via dominated convergence on `[-L/2, L/2]`.
  let μI : Measure ℝ := volume.restrict (Set.Ioc (-L / 2) (L / 2))
  have hfinI : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let g : ℕ → ℝ → ℝ := fun k t => c k * sineMode1D L k t * sineMode1D L m t
  have hg_int : ∀ k : ℕ, Integrable (g k) μI := fun k => by
    have hc_g : Continuous (g k) :=
      (continuous_const.mul (contDiff_sineMode1D L k).continuous).mul
        (contDiff_sineMode1D L m).continuous
    exact hc_g.integrableOn_Ioc
  have hg_sum : Summable (fun k : ℕ => ∫ t, ‖g k t‖ ∂μI) := by
    refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) ((summable_exp_neg_nat_succ (by positivity : 0 < 2 * r * Real.pi / L)).mul_left
        (M * (2 / L) * L))
    have hpt : ∀ t : ℝ, ‖g k t‖ ≤
        M * (2 / L) * Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1)) :=
      fun t => by
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
          Real.mul_self_sqrt (by positivity)
        calc |c k| * |sineMode1D L k t| * |sineMode1D L m t|
            ≤ (M * Real.exp (-2 * r * ω k)) * Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul (hc k) (abs_sineMode1D_le k t) (abs_nonneg _) (by positivity))
                (abs_sineMode1D_le m t) (abs_nonneg _) (by positivity)
          _ = M * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) * Real.exp (-2 * r * ω k) := by ring
          _ = M * (2 / L) * Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1)) := by
              rw [hsq]; dsimp only [ω]; ring_nf
    calc ∫ t, ‖g k t‖ ∂μI
        ≤ ∫ _t, (M * (2 / L) * Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1))) ∂μI :=
          integral_mono (hg_int k).norm (integrable_const _) hpt
      _ = (μI Set.univ).toReal *
            (M * (2 / L) * Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1))) := by
          rw [integral_const, Measure.real, smul_eq_mul]
      _ = M * (2 / L) * L * Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1)) := by
          have hvol : (μI Set.univ).toReal = L := by
            rw [Measure.restrict_apply_univ, Real.volume_Ioc,
              show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL.le]
          rw [hvol]; ring
  have hint_tsum := integral_tsum_of_summable_integral_norm hg_int hg_sum
  have htsum_zero : (∫ t, ∑' k : ℕ, g k t ∂μI) = 0 := by
    have hpt : ∀ t : ℝ, ∑' k : ℕ, g k t = 0 := fun t => by
      dsimp only [g]
      rw [tsum_mul_right, hall_real t, zero_mul]
    simp_rw [hpt, integral_zero]
  rw [htsum_zero] at hint_tsum
  have hterm_eval : ∀ k : ℕ, ∫ t, g k t ∂μI = if k = m then c m else 0 := fun k => by
    dsimp only [g, μI]
    rw [← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
    have hrew : (fun t : ℝ => c k * sineMode1D L k t * sineMode1D L m t) =
        fun t => c k * (sineMode1D L k t * sineMode1D L m t) := funext fun t => mul_assoc _ _ _
    rw [hrew, intervalIntegral.integral_const_mul, integral_sineMode1D_mul hL k m]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm]
  simp_rw [hterm_eval] at hint_tsum
  rw [tsum_ite_eq] at hint_tsum
  exact hint_tsum

/-- **2D Exponentially Decaying Sine Series Identity Theorem:**
if `|A n₁ n₂| ≤ M * exp (-2 r (π(n₁+1)/L + π(n₂+1)/L))` (`r > 0`) and the 2D sine series vanishes
on ANY nonempty open rectangle `(a₁, b₁) × (a₂, b₂)`, then `A n₁ n₂ = 0` for EVERY `n₁, n₂ : ℕ`. -/
theorem sine_series_2D_vanish_of_rect {L r M a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L) (hr : 0 < r)
    (hM : 0 ≤ M) (h1 : a₁ < b₁) (h2 : a₂ < b₂) {A : ℕ → ℕ → ℝ}
    (hA : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤
      M * Real.exp (-2 * r * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L)))
    (hvan : ∀ x₁ ∈ Set.Ioo a₁ b₁, ∀ x₂ ∈ Set.Ioo a₂ b₂,
      ∑' n₁ : ℕ, (∑' n₂ : ℕ, A n₁ n₂ * sineMode1D L n₂ x₂) * sineMode1D L n₁ x₁ = 0) :
    ∀ n₁ n₂ : ℕ, A n₁ n₂ = 0 := by
  have hα : 0 < 2 * r * Real.pi / L := by positivity
  have hsum_exp : Summable (fun k : ℕ => Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1))) :=
    summable_exp_neg_nat_succ hα
  let E_sum : ℝ := ∑' k : ℕ, Real.exp (-(2 * r * Real.pi / L) * ((k : ℝ) + 1))
  have hE_nn : 0 ≤ E_sum := tsum_nonneg fun _ => (Real.exp_pos _).le
  -- Step 1: Fix `x₁ ∈ (a₁, b₁)`, swap the double sum, and apply 1D uniqueness in `x₂`.
  have hcoeff2_zero : ∀ x₁ ∈ Set.Ioo a₁ b₁, ∀ n₂ : ℕ,
      ∑' n₁ : ℕ, A n₁ n₂ * sineMode1D L n₁ x₁ = 0 := fun x₁ hx₁ => by
    let c₂ : ℕ → ℝ := fun n₂ => ∑' n₁ : ℕ, A n₁ n₂ * sineMode1D L n₁ x₁
    have hc₂_bd : ∀ n₂ : ℕ,
        |c₂ n₂| ≤ (M * Real.sqrt (2 / L) * E_sum) *
          Real.exp (-2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L)) := fun n₂ => by
      have hterm_bd : ∀ n₁ : ℕ,
          ‖A n₁ n₂ * sineMode1D L n₁ x₁‖ ≤
            (M * Real.sqrt (2 / L) * Real.exp (-2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L))) *
              Real.exp (-(2 * r * Real.pi / L) * ((n₁ : ℝ) + 1)) := fun n₁ => by
        rw [Real.norm_eq_abs, abs_mul]
        calc |A n₁ n₂| * |sineMode1D L n₁ x₁|
            ≤ (M * Real.exp (-2 * r * (Real.pi * ((n₁ : ℝ) + 1) / L +
                Real.pi * ((n₂ : ℝ) + 1) / L))) * Real.sqrt (2 / L) :=
              mul_le_mul (hA n₁ n₂) (abs_sineMode1D_le n₁ x₁) (abs_nonneg _) (by positivity)
          _ = (M * Real.sqrt (2 / L) * Real.exp (-2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L))) *
                Real.exp (-(2 * r * Real.pi / L) * ((n₁ : ℝ) + 1)) := by
              rw [show -2 * r * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) =
                -2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L) +
                  -(2 * r * Real.pi / L) * ((n₁ : ℝ) + 1) by ring, Real.exp_add]
              ring
      have hsum_bd : Summable (fun n₁ : ℕ =>
          (M * Real.sqrt (2 / L) * Real.exp (-2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L))) *
            Real.exp (-(2 * r * Real.pi / L) * ((n₁ : ℝ) + 1))) := hsum_exp.mul_left _
      have hle := norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_bd hterm_bd).norm
      have hle2 := hle.trans (Summable.tsum_le_tsum hterm_bd
        (Summable.of_norm_bounded hsum_bd hterm_bd).norm hsum_bd)
      rw [Real.norm_eq_abs] at hle2
      rw [tsum_mul_left] at hle2
      calc |c₂ n₂|
          ≤ M * Real.sqrt (2 / L) * Real.exp (-2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L)) * E_sum :=
            hle2
        _ = M * Real.sqrt (2 / L) * E_sum *
              Real.exp (-2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L)) := by ring
    have hc₂_van : ∀ x₂ ∈ Set.Ioo a₂ b₂, ∑' n₂ : ℕ, c₂ n₂ * sineMode1D L n₂ x₂ = 0 :=
      fun x₂ hx₂ => by
        have hpair : Summable (fun p : ℕ × ℕ =>
            A p.1 p.2 * sineMode1D L p.1 x₁ * sineMode1D L p.2 x₂) := by
          have hprod_sum : Summable (fun p : ℕ × ℕ =>
              (M * (2 / L)) * (Real.exp (-(2 * r * Real.pi / L) * ((p.1 : ℝ) + 1)) *
                Real.exp (-(2 * r * Real.pi / L) * ((p.2 : ℝ) + 1)))) :=
            (hsum_exp.mul_of_nonneg hsum_exp (fun _ => (Real.exp_pos _).le)
              (fun _ => (Real.exp_pos _).le)).mul_left _
          refine Summable.of_norm_bounded hprod_sum fun p => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
            Real.mul_self_sqrt (by positivity)
          calc |A p.1 p.2| * |sineMode1D L p.1 x₁| * |sineMode1D L p.2 x₂|
              ≤ (M * Real.exp (-2 * r * (Real.pi * ((p.1 : ℝ) + 1) / L +
                  Real.pi * ((p.2 : ℝ) + 1) / L))) *
                  Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
                mul_le_mul (mul_le_mul (hA p.1 p.2) (abs_sineMode1D_le p.1 x₁) (abs_nonneg _)
                  (by positivity)) (abs_sineMode1D_le p.2 x₂) (abs_nonneg _) (by positivity)
            _ = M * (Real.sqrt (2 / L) * Real.sqrt (2 / L)) *
                  Real.exp (-(2 * r * Real.pi / L) * ((p.1 : ℝ) + 1) +
                    -(2 * r * Real.pi / L) * ((p.2 : ℝ) + 1)) := by ring_nf
            _ = M * (2 / L) * (Real.exp (-(2 * r * Real.pi / L) * ((p.1 : ℝ) + 1)) *
                  Real.exp (-(2 * r * Real.pi / L) * ((p.2 : ℝ) + 1))) := by
                rw [hsq, Real.exp_add]
        have hswap : ∑' n₂ : ℕ, c₂ n₂ * sineMode1D L n₂ x₂ =
            ∑' n₁ : ℕ, (∑' n₂ : ℕ, A n₁ n₂ * sineMode1D L n₂ x₂) * sineMode1D L n₁ x₁ := by
          have hl : ∀ n₂ : ℕ, c₂ n₂ * sineMode1D L n₂ x₂ =
              ∑' n₁ : ℕ, A n₁ n₂ * sineMode1D L n₁ x₁ * sineMode1D L n₂ x₂ := fun n₂ => by
            dsimp only [c₂]; rw [← tsum_mul_right]
          have hr' : ∀ n₁ : ℕ, (∑' n₂ : ℕ, A n₁ n₂ * sineMode1D L n₂ x₂) * sineMode1D L n₁ x₁ =
              ∑' n₂ : ℕ, A n₁ n₂ * sineMode1D L n₁ x₁ * sineMode1D L n₂ x₂ := fun n₁ => by
            rw [← tsum_mul_right]; congr 1; funext n₂; ring
          simp_rw [hl, hr']
          have hpair_swap : Summable (fun p : ℕ × ℕ =>
              A p.2 p.1 * sineMode1D L p.2 x₁ * sineMode1D L p.1 x₂) :=
            hpair.comp_injective (Equiv.prodComm ℕ ℕ).injective
          calc ∑' n₂ : ℕ, ∑' n₁ : ℕ, A n₁ n₂ * sineMode1D L n₁ x₁ * sineMode1D L n₂ x₂
              = ∑' p : ℕ × ℕ, A p.2 p.1 * sineMode1D L p.2 x₁ * sineMode1D L p.1 x₂ :=
                hpair_swap.tsum_prod.symm
            _ = ∑' p : ℕ × ℕ, A p.1 p.2 * sineMode1D L p.1 x₁ * sineMode1D L p.2 x₂ :=
                Equiv.tsum_eq (Equiv.prodComm ℕ ℕ)
                  (fun p : ℕ × ℕ => A p.1 p.2 * sineMode1D L p.1 x₁ * sineMode1D L p.2 x₂)
            _ = ∑' n₁ : ℕ, ∑' n₂ : ℕ, A n₁ n₂ * sineMode1D L n₁ x₁ * sineMode1D L n₂ x₂ :=
                hpair.tsum_prod
        rw [hswap]
        exact hvan x₁ hx₁ x₂ hx₂
    exact (sine_series_1D_vanish_of_interval hL hr (by positivity) h2 hc₂_bd hc₂_van).2
  -- Step 2: For each fixed `n₂`, apply the 1D identity theorem in `x₁`.
  intro n₁ n₂
  have hbd1 : ∀ k : ℕ, |A k n₂| ≤ M * Real.exp (-2 * r * (Real.pi * ((k : ℝ) + 1) / L)) :=
    fun k => by
      refine (hA k n₂).trans ?_
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hM
      have hpos : 0 ≤ 2 * r * (Real.pi * ((n₂ : ℝ) + 1) / L) := by positivity
      linarith
  exact (sine_series_1D_vanish_of_interval hL hr hM h1 hbd1
    (fun x₁ hx₁ => hcoeff2_zero x₁ hx₁ n₂)).2
    n₁

end SineSeriesIdentity

/-! ## Section 2: 1D Weak-Derivative Constancy & `H¹₀(Q_L)` Free-Test Green Identities -/

section WeakConstancyAndFreeIBP

/-- Reference smooth 1D bump centered at `0` with inner radius `1/4` and outer radius `1/2`. -/
noncomputable def unitBump1D : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private lemma integral_unitBump1D_pos : 0 < ∫ s in (-1 : ℝ)..1, unitBump1D s := by
  have hcont : Continuous (unitBump1D : ℝ → ℝ) := unitBump1D.continuous
  have h1 : (1 / 2 : ℝ) ≤ ∫ s in (-1 / 4 : ℝ)..(1 / 4), unitBump1D s := by
    have hcongr : ∫ s in (-1 / 4 : ℝ)..(1 / 4), unitBump1D s =
        ∫ _s in (-1 / 4 : ℝ)..(1 / 4), (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)] at hs
      refine unitBump1D.one_of_mem_closedBall ?_
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le]
      exact ⟨by change -(1 / 4 : ℝ) ≤ s; linarith [hs.1],
        by change s ≤ (1 / 4 : ℝ); linarith [hs.2]⟩
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; norm_num
  have h2 : ∫ s in (-1 / 4 : ℝ)..(1 / 4), unitBump1D s ≤ ∫ s in (-1 : ℝ)..1, unitBump1D s := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact setIntegral_mono_set hcont.integrableOn_Ioc
      (Eventually.of_forall fun _ => unitBump1D.nonneg)
      (Eventually.of_forall fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)
  linarith

/-- Smooth 1D step function: `0` on `(-∞, -1/2]`, `1` on `[1/2, ∞)`, `0 ≤ smoothStep1D t ≤ 1`. -/
noncomputable def smoothStep1D (t : ℝ) : ℝ :=
  (∫ s in (-1 : ℝ)..1, unitBump1D s)⁻¹ * ∫ s in (-1 : ℝ)..t, unitBump1D s

theorem contDiff_smoothStep1D : ContDiff ℝ 2 smoothStep1D := by
  unfold smoothStep1D
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => ∫ s in (-1 : ℝ)..x, unitBump1D s)
      (unitBump1D t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (unitBump1D.continuous.intervalIntegrable (-1) t)
      (unitBump1D.continuous.stronglyMeasurableAtFilter _ _)
      unitBump1D.continuous.continuousAt
  have hcd : ContDiff ℝ 2 (fun x => ∫ s in (-1 : ℝ)..x, unitBump1D s) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (hderiv t).differentiableAt, by simp, ?_⟩
    have heq : deriv (fun x => ∫ s in (-1 : ℝ)..x, unitBump1D s) = unitBump1D :=
      funext fun t => (hderiv t).deriv
    rw [heq]
    exact unitBump1D.contDiff (n := 1)
  exact contDiff_const.mul hcd

theorem smoothStep1D_eq_zero_of_le {t : ℝ} (ht : t ≤ -1 / 2) : smoothStep1D t = 0 := by
  unfold smoothStep1D
  have h0 : ∫ s in (-1 : ℝ)..t, unitBump1D s = 0 := by
    have hcongr : ∫ s in (-1 : ℝ)..t, unitBump1D s = ∫ _s in (-1 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      refine unitBump1D.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      rcases Set.mem_uIcc.mp hs with ⟨_, hst⟩ | ⟨_, hs1⟩
      · have : s ≤ -1 / 2 := le_trans hst ht
        rw [abs_of_nonpos (by linarith)]; change (1 / 2 : ℝ) ≤ -s; linarith
      · rw [abs_of_nonpos (by linarith)]; change (1 / 2 : ℝ) ≤ -s; linarith
    rw [hcongr, intervalIntegral.integral_zero]
  rw [h0, mul_zero]

theorem smoothStep1D_eq_one_of_ge {t : ℝ} (ht : 1 / 2 ≤ t) : smoothStep1D t = 1 := by
  unfold smoothStep1D
  have hsplit : ∫ s in (-1 : ℝ)..t, unitBump1D s =
      (∫ s in (-1 : ℝ)..1, unitBump1D s) + ∫ s in (1 : ℝ)..t, unitBump1D s :=
    (intervalIntegral.integral_add_adjacent_intervals
      (unitBump1D.continuous.intervalIntegrable (-1) 1)
      (unitBump1D.continuous.intervalIntegrable 1 t)).symm
  have htail : ∫ s in (1 : ℝ)..t, unitBump1D s = 0 := by
    have hcongr : ∫ s in (1 : ℝ)..t, unitBump1D s = ∫ _s in (1 : ℝ)..t, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      refine unitBump1D.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero]
      rcases Set.mem_uIcc.mp hs with ⟨h1s, _⟩ | ⟨hts, _⟩
      · rw [abs_of_nonneg (by linarith)]; change (1 / 2 : ℝ) ≤ s; linarith
      · have : 1 / 2 ≤ s := le_trans ht hts
        rw [abs_of_nonneg (by linarith)]; change (1 / 2 : ℝ) ≤ s; linarith
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hsplit, htail, add_zero, inv_mul_cancel₀ integral_unitBump1D_pos.ne']

theorem smoothStep1D_bounds (t : ℝ) : 0 ≤ smoothStep1D t ∧ smoothStep1D t ≤ 1 := by
  by_cases h1 : t ≤ -1 / 2
  · rw [smoothStep1D_eq_zero_of_le h1]; norm_num
  · by_cases h2 : 1 / 2 ≤ t
    · rw [smoothStep1D_eq_one_of_ge h2]; norm_num
    · push Not at h1 h2
      have hpos := integral_unitBump1D_pos
      unfold smoothStep1D
      have hnn : 0 ≤ ∫ s in (-1 : ℝ)..t, unitBump1D s :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ => unitBump1D.nonneg
      have hle : ∫ s in (-1 : ℝ)..t, unitBump1D s ≤ ∫ s in (-1 : ℝ)..1, unitBump1D s := by
        rw [intervalIntegral.integral_of_le (by linarith : (-1 : ℝ) ≤ t),
          intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact setIntegral_mono_set unitBump1D.continuous.integrableOn_Ioc
          (Eventually.of_forall fun _ => unitBump1D.nonneg)
          (Eventually.of_forall fun s hs => ⟨hs.1, by linarith [hs.2]⟩)
      refine ⟨mul_nonneg (inv_nonneg.mpr hpos.le) hnn, ?_⟩
      rw [inv_mul_le_iff₀ hpos, mul_one]; exact hle

/-- **1D Fundamental Lemma of Calculus of Variations (`C²_c(a, b)` tests):**
if `F` is integrable on `(a, b)` and `∫_a^b F(t) g(t) dt = 0` for every `g ∈ C²(ℝ)` vanishing
outside `(a, b)`, then `F = 0` a.e. on `(a, b)`. -/
theorem ae_eq_zero_of_integral_mul_c2_compact_eq_zero {a b : ℝ} (hab : a < b) {F : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Ioo a b) volume)
    (horth : ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → (∀ t, t ≤ a ∨ b ≤ t → g t = 0) →
      ∫ t in a..b, F t * g t = 0) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), F t = 0 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioo a b)
  have hF_int : Integrable F μ := hF
  -- Step 1: For every strictly interior subinterval `(u, v] ⊂ (a, b)`, `∫_{Ioc u v} F ∂μ = 0`.
  have hsub_int : ∀ u v : ℝ, a < u → u < v → v < b → ∫ t in Set.Ioc u v, F t ∂μ = 0 := by
    intro u v hau huv hvb
    let δ₀ : ℝ := min (u - a) (b - v)
    have hδ₀ : 0 < δ₀ := lt_min (by linarith) (by linarith)
    let ε : ℕ → ℝ := fun n => δ₀ / ((n : ℝ) + 2)
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => div_pos hδ₀ (by positivity)
    have hε_lt : ∀ n : ℕ, ε n < δ₀ := fun n => by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    let g : ℕ → ℝ → ℝ := fun n t =>
      smoothStep1D ((t - u) / ε n) * (1 - smoothStep1D ((t - v) / ε n))
    have hg_cd : ∀ n : ℕ, ContDiff ℝ 2 (g n) := fun n =>
      (contDiff_smoothStep1D.comp ((contDiff_id.sub contDiff_const).div_const (ε n))).mul
        (contDiff_const.sub
          (contDiff_smoothStep1D.comp ((contDiff_id.sub contDiff_const).div_const (ε n))))
    have hg_bd : ∀ n t, 0 ≤ g n t ∧ g n t ≤ 1 := fun n t => by
      have h1 := smoothStep1D_bounds ((t - u) / ε n)
      have h2 := smoothStep1D_bounds ((t - v) / ε n)
      refine ⟨mul_nonneg h1.1 (by linarith), ?_⟩
      calc g n t ≤ 1 * (1 - smoothStep1D ((t - v) / ε n)) :=
            mul_le_mul_of_nonneg_right h1.2 (by linarith)
        _ ≤ 1 := by linarith
    have hg_supp : ∀ n t, t ≤ a ∨ b ≤ t → g n t = 0 := fun n t ht => by
      have hεu : ε n < u - a := lt_of_lt_of_le (hε_lt n) (min_le_left _ _)
      have hεv : ε n < b - v := lt_of_lt_of_le (hε_lt n) (min_le_right _ _)
      dsimp only [g]
      rcases ht with hta | hbt
      · have hle : (t - u) / ε n ≤ -1 / 2 := by
          rw [div_le_iff₀ (hε_pos n)]; linarith
        rw [smoothStep1D_eq_zero_of_le hle, zero_mul]
      · have hge : 1 / 2 ≤ (t - v) / ε n := by
          rw [le_div_iff₀ (hε_pos n)]; linarith
        rw [smoothStep1D_eq_one_of_ge hge, sub_self, mul_zero]
    have hg_int0 : ∀ n : ℕ, ∫ t, F t * g n t ∂μ = 0 := fun n => by
      have h1 := horth (g n) (hg_cd n) (hg_supp n)
      rw [intervalIntegral.integral_of_le hab.le,
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at h1
      exact h1
    have hlim_ae : ∀ᵐ t ∂μ, Tendsto (fun n => F t * g n t) atTop
        (𝓝 ((Set.Ioc u v).indicator F t)) := by
      have hnull : μ ({u, v} : Set ℝ) = 0 := by
        have hvol0 : volume ({u, v} : Set ℝ) = 0 := by
          rw [show ({u, v} : Set ℝ) = {u} ∪ {v} by rfl]
          exact measure_union_null (by simp) (by simp)
        exact le_antisymm ((Measure.restrict_le_self ({u, v} : Set ℝ)).trans_eq hvol0) bot_le
      have hae_ne : ∀ᵐ t ∂μ, t ≠ u ∧ t ≠ v := by
        rw [ae_iff]
        have heq : {t : ℝ | ¬ (t ≠ u ∧ t ≠ v)} = {u, v} := by
          ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [heq]; exact hnull
      filter_upwards [hae_ne] with t ⟨htu, htv⟩
      have hε_lim : Tendsto ε atTop (𝓝 0) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        have h0c : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          h0.congr fun n => by simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
        have h0' : Tendsto (fun n : ℕ => δ₀ * (1 / ((n : ℝ) + 2))) atTop (𝓝 (δ₀ * 0)) :=
          h0c.const_mul δ₀
        rw [mul_zero] at h0'
        exact h0'.congr fun n => by dsimp only [ε]; ring
      by_cases hmem : t ∈ Set.Ioc u v
      · have htu' : u < t := hmem.1
        have htv' : t < v := lt_of_le_of_ne hmem.2 htv
        have hev : ∀ᶠ n in atTop, F t * g n t = F t := by
          have h1 := hε_lim.eventually (gt_mem_nhds (by linarith : 0 < 2 * (t - u)))
          have h2 := hε_lim.eventually (gt_mem_nhds (by linarith : 0 < 2 * (v - t)))
          filter_upwards [h1, h2] with n hn1 hn2
          have hs1 : smoothStep1D ((t - u) / ε n) = 1 :=
            smoothStep1D_eq_one_of_ge ((le_div_iff₀ (hε_pos n)).mpr (by linarith))
          have hs2 : smoothStep1D ((t - v) / ε n) = 0 :=
            smoothStep1D_eq_zero_of_le ((div_le_iff₀ (hε_pos n)).mpr (by linarith))
          simp [g, hs1, hs2]
        rw [Set.indicator_of_mem hmem]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
      · rw [Set.indicator_of_notMem hmem]
        have hcases : t < u ∨ v < t := by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hmem
          rcases hmem with hle | hgt
          · exact Or.inl (lt_of_le_of_ne hle htu)
          · exact Or.inr hgt
        have hev : ∀ᶠ n in atTop, F t * g n t = 0 := by
          rcases hcases with hlt | hgt
          · filter_upwards [hε_lim.eventually (gt_mem_nhds (by linarith : 0 < 2 * (u - t)))]
              with n hn
            have hs1 : smoothStep1D ((t - u) / ε n) = 0 :=
              smoothStep1D_eq_zero_of_le ((div_le_iff₀ (hε_pos n)).mpr (by linarith))
            simp [g, hs1]
          · filter_upwards [hε_lim.eventually (gt_mem_nhds (by linarith : 0 < 2 * (t - v)))]
              with n hn
            have hs2 : smoothStep1D ((t - v) / ε n) = 1 :=
              smoothStep1D_eq_one_of_ge ((le_div_iff₀ (hε_pos n)).mpr (by linarith))
            simp [g, hs2]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
    have hdom := tendsto_integral_of_dominated_convergence (fun t => ‖F t‖)
      (fun n => hF_int.aestronglyMeasurable.mul (hg_cd n).continuous.aestronglyMeasurable)
      hF_int.norm
      (fun n => Eventually.of_forall fun t => by
        change ‖F t * g n t‖ ≤ ‖F t‖
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg_bd n t).1]
        exact mul_le_of_le_one_right (abs_nonneg _) (hg_bd n t).2)
      hlim_ae
    have h0 : Tendsto (fun n => ∫ t, F t * g n t ∂μ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (hg_int0 n).symm
    have heq := tendsto_nhds_unique hdom h0
    rwa [integral_indicator measurableSet_Ioc] at heq
  -- Step 2: Extend to ALL intervals `Ioc u v` in `ℝ` by monotone exhaustion of `(a, b)`.
  have hall_Ioc : ∀ u v : ℝ, u < v → ∫ t in Set.Ioc u v, F t ∂μ = 0 := by
    intro u v huv
    let u' : ℝ := max u a
    let v' : ℝ := min v b
    by_cases hlt : u' < v'
    · let un : ℕ → ℝ := fun n => u' + (v' - u') / (3 * ((n : ℝ) + 1))
      let vn : ℕ → ℝ := fun n => v' - (v' - u') / (3 * ((n : ℝ) + 1))
      have hstep : ∀ n : ℕ, 0 < (v' - u') / (3 * ((n : ℝ) + 1)) := fun n =>
        div_pos (by linarith) (by positivity)
      have hun_gt : ∀ n, a < un n := fun n =>
        lt_of_le_of_lt (le_max_right u a) (by dsimp only [un]; linarith [hstep n])
      have hvn_lt : ∀ n, vn n < b := fun n =>
        lt_of_lt_of_le (by dsimp only [vn]; linarith [hstep n]) (min_le_right v b)
      have huvn : ∀ n, un n < vn n := fun n => by
        dsimp only [un, vn]
        have h3 : (v' - u') / (3 * ((n : ℝ) + 1)) ≤ (v' - u') / 3 :=
          div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
        linarith
      have h0n : ∀ n, ∫ t, (Set.Ioc (un n) (vn n)).indicator F t ∂μ = 0 := fun n => by
        rw [integral_indicator measurableSet_Ioc]
        exact hsub_int (un n) (vn n) (hun_gt n) (huvn n) (hvn_lt n)
      have hlim_n : ∀ᵐ t ∂μ, Tendsto (fun n => (Set.Ioc (un n) (vn n)).indicator F t) atTop
          (𝓝 ((Set.Ioc u v).indicator F t)) := by
        have hnull : μ ({u', v'} : Set ℝ) = 0 := by
          have hvol0 : volume ({u', v'} : Set ℝ) = 0 := by
            rw [show ({u', v'} : Set ℝ) = {u'} ∪ {v'} by rfl]
            exact measure_union_null (by simp) (by simp)
          exact le_antisymm ((Measure.restrict_le_self ({u', v'} : Set ℝ)).trans_eq hvol0) bot_le
        have hae_ne : ∀ᵐ t ∂μ, t ≠ u' ∧ t ≠ v' := by
          rw [ae_iff]
          have : {t : ℝ | ¬ (t ≠ u' ∧ t ≠ v')} = {u', v'} := by
            ext t; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
          rw [this]; exact hnull
        filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_ne] with t ht ⟨htu', htv'⟩
        have hdiv0 : Tendsto (fun n : ℕ => (v' - u') / (3 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
          have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((v' - u') / 3)
          rw [mul_zero] at h0
          exact h0.congr fun n => by
            have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            field_simp [hpos.ne']
        by_cases hmem : t ∈ Set.Ioc u v
        · have htu : u' < t := lt_of_le_of_ne (max_le hmem.1.le ht.1.le) (Ne.symm htu')
          have htv : t < v' := lt_of_le_of_ne (le_min hmem.2 ht.2.le) htv'
          rw [Set.indicator_of_mem hmem]
          have hev : ∀ᶠ n in atTop, (Set.Ioc (un n) (vn n)).indicator F t = F t := by
            filter_upwards [hdiv0.eventually (gt_mem_nhds (by linarith : 0 < t - u')),
              hdiv0.eventually (gt_mem_nhds (by linarith : 0 < v' - t))] with n hn1 hn2
            have ht_in : t ∈ Set.Ioc (un n) (vn n) :=
              ⟨by dsimp only [un]; linarith, by dsimp only [vn]; linarith⟩
            exact Set.indicator_of_mem ht_in F
          exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)
        · rw [Set.indicator_of_notMem hmem]
          have hnot : ∀ n, t ∉ Set.Ioc (un n) (vn n) := fun n hm => by
            apply hmem
            have h1 : u < t := lt_of_le_of_lt (le_max_left u a)
              (lt_trans (by dsimp only [un]; linarith [hstep n]) hm.1)
            have h2 : t ≤ v := le_trans hm.2
              (le_trans (by dsimp only [vn]; linarith [hstep n]) (min_le_left v b))
            exact ⟨h1, h2⟩
          exact tendsto_const_nhds.congr fun n => (Set.indicator_of_notMem (hnot n) F).symm
      have hdom := tendsto_integral_of_dominated_convergence (fun t => ‖F t‖)
        (fun n => hF_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        hF_int.norm
        (fun n => Eventually.of_forall fun t => by
          by_cases h : t ∈ Set.Ioc (un n) (vn n)
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h])
        hlim_n
      have h0 : Tendsto (fun n => ∫ t, (Set.Ioc (un n) (vn n)).indicator F t ∂μ) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n => (h0n n).symm
      have heq := tendsto_nhds_unique hdom h0
      rwa [integral_indicator measurableSet_Ioc] at heq
    · have hempty : Set.Ioc u v ∩ Set.Ioo a b = ∅ := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro ⟨hut, htv⟩ hat htb
        have h1 : u' < t := max_lt hut hat
        have h2 : t ≤ v' := le_min htv htb.le
        exact hlt (lt_of_lt_of_le h1 h2)
      rw [Measure.restrict_restrict measurableSet_Ioc, hempty, Measure.restrict_empty,
        integral_zero_measure]
  -- Step 3: Apply `Measure.ext_of_Ioc` to the positive and negative parts of `F`.
  let fpos : ℝ → ℝ := fun t => max (F t) 0
  let fneg : ℝ → ℝ := fun t => max (-F t) 0
  have hfpos_int : Integrable fpos μ := hF_int.sup (integrable_zero _ _ _)
  have hfneg_int : Integrable fneg μ := hF_int.neg.sup (integrable_zero _ _ _)
  have hfpos_nn : ∀ t, 0 ≤ fpos t := fun t => le_max_right _ _
  have hfneg_nn : ∀ t, 0 ≤ fneg t := fun t => le_max_right _ _
  have hF_split : ∀ t, F t = fpos t - fneg t := fun t => by
    dsimp only [fpos, fneg]
    rcases le_total 0 (F t) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  let νpos : Measure ℝ := μ.withDensity (fun t => ENNReal.ofReal (fpos t))
  let νneg : Measure ℝ := μ.withDensity (fun t => ENNReal.ofReal (fneg t))
  have hfin_pos : IsFiniteMeasure νpos := isFiniteMeasure_withDensity_ofReal hfpos_int.2
  have hν_apply : ∀ (g : ℝ → ℝ), Integrable g μ → (∀ t, 0 ≤ g t) →
      ∀ s : Set ℝ, MeasurableSet s →
        μ.withDensity (fun t => ENNReal.ofReal (g t)) s =
          ENNReal.ofReal (∫ t in s, g t ∂μ) := fun g hg hgnn s hs => by
    rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn
      (Eventually.of_forall hgnn)]
  have hν_eq : νpos = νneg := by
    refine @Measure.ext_of_Ioc ℝ _ _ _ _ _ _ _ νpos νneg inferInstance fun u v huv => ?_
    rw [hν_apply fpos hfpos_int hfpos_nn _ measurableSet_Ioc,
      hν_apply fneg hfneg_int hfneg_nn _ measurableSet_Ioc]
    congr 1
    have hsub := hall_Ioc u v huv
    have hcongr : ∫ t in Set.Ioc u v, F t ∂μ =
        ∫ t in Set.Ioc u v, (fpos t - fneg t) ∂μ :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ => hF_split t
    rw [hcongr, integral_sub hfpos_int.integrableOn hfneg_int.integrableOn] at hsub
    linarith
  refine hF_int.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
  have hmeas_eq : νpos s = νneg s := by rw [hν_eq]
  rw [hν_apply fpos hfpos_int hfpos_nn s hs, hν_apply fneg hfneg_int hfneg_nn s hs] at hmeas_eq
  have hint_eq : ∫ t in s, fpos t ∂μ = ∫ t in s, fneg t ∂μ :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hfpos_nn) (integral_nonneg hfneg_nn)).mp hmeas_eq
  have hcongr : ∫ t in s, F t ∂μ = ∫ t in s, (fpos t - fneg t) ∂μ :=
    setIntegral_congr_fun hs fun t _ => hF_split t
  rw [hcongr, integral_sub hfpos_int.integrableOn hfneg_int.integrableOn, hint_eq, sub_self]

/-- **1D Weak-Derivative Constancy (Du Bois–Reymond Lemma on `(a, b)`):**
if `f` is integrable on `(a, b)` and `∫_a^b f(t) φ'(t) dt = 0` for every `φ ∈ C²(ℝ)` vanishing
outside `(a, b)`, then there exists a constant `C : ℝ` with `f = C` a.e. on `(a, b)`. -/
theorem ae_eq_const_of_integral_mul_deriv_eq_zero {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Ioo a b) volume)
    (horth : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → (∀ t, t ≤ a ∨ b ≤ t → φ t = 0) →
      ∫ t in a..b, f t * deriv φ t = 0) :
    ∃ C : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), f t = C := by
  let m : ℝ := (a + b) / 2
  let r₁ : ℝ := (b - a) / 8
  let r₂ : ℝ := (b - a) / 4
  let B : ContDiffBump m := ⟨r₁, r₂, by dsimp only [r₁]; linarith, by dsimp only [r₁, r₂]; linarith⟩
  have hB_pos : 0 < ∫ t in a..b, B t := by
    have h1 : 2 * r₁ ≤ ∫ t in (m - r₁)..(m + r₁), B t := by
      have hcongr : ∫ t in (m - r₁)..(m + r₁), B t = ∫ _t in (m - r₁)..(m + r₁), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by dsimp only [r₁]; linarith)] at ht
        refine B.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        exact ⟨by change -r₁ ≤ t - m; linarith [ht.1], by change t - m ≤ r₁; linarith [ht.2]⟩
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one]; linarith
    have h2 : ∫ t in (m - r₁)..(m + r₁), B t ≤ ∫ t in a..b, B t := by
      rw [intervalIntegral.integral_of_le (by dsimp only [r₁]; linarith),
        intervalIntegral.integral_of_le hab.le]
      exact setIntegral_mono_set B.continuous.integrableOn_Ioc
        (Eventually.of_forall fun _ => B.nonneg)
        (Eventually.of_forall fun t ht => ⟨by dsimp only [m, r₁] at ht; linarith [ht.1],
          by dsimp only [m, r₁] at ht; linarith [ht.2]⟩)
    dsimp only [r₁] at h1; linarith
  have hB_supp : ∀ t, t ≤ a ∨ b ≤ t → B t = 0 := fun t ht => by
    refine B.zero_of_le_dist ?_
    rw [Real.dist_eq]
    rcases ht with hta | hbt
    · rw [abs_of_nonpos (by dsimp only [m]; linarith)]
      change r₂ ≤ -(t - m); dsimp only [m, r₂]; linarith
    · rw [abs_of_nonneg (by dsimp only [m]; linarith)]
      change r₂ ≤ t - m; dsimp only [m, r₂]; linarith
  let ρ : ℝ → ℝ := fun t => (∫ s in a..b, B s)⁻¹ * B t
  have hρ_cd : ContDiff ℝ 2 ρ := contDiff_const.mul (B.contDiff (n := 2))
  have hρ_int : ∫ s in a..b, ρ s = 1 := by
    dsimp only [ρ]
    rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hB_pos.ne']
  have hρ_supp : ∀ t, t ≤ a ∨ b ≤ t → ρ t = 0 := fun t ht => by
    dsimp only [ρ]; rw [hB_supp t ht, mul_zero]
  let C : ℝ := ∫ t in a..b, f t * ρ t
  refine ⟨C, ?_⟩
  have hF_int : IntegrableOn (fun t => f t - C) (Set.Ioo a b) volume := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    exact hf.sub (integrable_const C)
  have hF_orth : ∀ g : ℝ → ℝ, ContDiff ℝ 2 g → (∀ t, t ≤ a ∨ b ≤ t → g t = 0) →
      ∫ t in a..b, (f t - C) * g t = 0 := fun g hg hgsupp => by
    let I_g : ℝ := ∫ s in a..b, g s
    let h : ℝ → ℝ := fun t => g t - I_g * ρ t
    have hh_cd : ContDiff ℝ 2 h := hg.sub (contDiff_const.mul hρ_cd)
    have hh_supp : ∀ t, t ≤ a ∨ b ≤ t → h t = 0 := fun t ht => by
      dsimp only [h]; rw [hgsupp t ht, hρ_supp t ht, mul_zero, sub_self]
    have hh_int0 : ∫ s in a..b, h s = 0 := by
      dsimp only [h]
      have h1 : IntervalIntegrable g volume a b := hg.continuous.intervalIntegrable a b
      have h2 : IntervalIntegrable (fun s => I_g * ρ s) volume a b :=
        (hρ_cd.continuous.const_mul I_g).intervalIntegrable a b
      rw [intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const_mul, hρ_int, mul_one, sub_self]
    let φ : ℝ → ℝ := fun t => ∫ s in a..t, h s
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (h t) t := fun t =>
      intervalIntegral.integral_hasDerivAt_right (hh_cd.continuous.intervalIntegrable a t)
        (hh_cd.continuous.stronglyMeasurableAtFilter _ _) hh_cd.continuous.continuousAt
    have hφ_deriv_eq : deriv φ = h := funext fun t => (hφ_deriv t).deriv
    have hφ_cd : ContDiff ℝ 2 φ := by
      rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv]
      exact ⟨fun t => (hφ_deriv t).differentiableAt, by simp,
        by rw [hφ_deriv_eq]; exact hh_cd.of_le (by norm_num)⟩
    have hφ_supp : ∀ t, t ≤ a ∨ b ≤ t → φ t = 0 := fun t ht => by
      dsimp only [φ]
      rcases ht with hta | hbt
      · have hcongr : ∫ s in a..t, h s = ∫ _s in a..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_ge hta] at hs
          exact hh_supp s (Or.inl hs.2)
        rw [hcongr, intervalIntegral.integral_zero]
      · rw [← intervalIntegral.integral_add_adjacent_intervals
          (hh_cd.continuous.intervalIntegrable a b) (hh_cd.continuous.intervalIntegrable b t),
          hh_int0, zero_add]
        have hcongr : ∫ s in b..t, h s = ∫ _s in b..t, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le hbt] at hs
          exact hh_supp s (Or.inr hs.1)
        rw [hcongr, intervalIntegral.integral_zero]
    have h0 := horth φ hφ_cd hφ_supp
    rw [hφ_deriv_eq] at h0
    have hf_ioc : IntegrableOn f (Set.Ioc a b) volume := hf.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hfg_int : IntervalIntegrable (fun t => f t * g t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
      refine (hf_ioc.norm.const_mul (max Mg 0)).mono'
        (hf_ioc.aestronglyMeasurable.mul hg.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hMg t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
    have hfρ_int : IntervalIntegrable (fun t => f t * ρ t) volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
      obtain ⟨Mρ, hMρ⟩ := isCompact_Icc.exists_bound_of_continuousOn hρ_cd.continuous.continuousOn
      refine (hf_ioc.norm.const_mul (max Mρ 0)).mono'
        (hf_ioc.aestronglyMeasurable.mul hρ_cd.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hMρ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
    have hsplit1 : (fun t => f t * h t) = fun t => f t * g t - I_g * (f t * ρ t) :=
      funext fun t => by dsimp only [h]; ring
    have hsplit2 : (fun t => (f t - C) * g t) = fun t => f t * g t - C * g t :=
      funext fun t => by ring
    rw [hsplit1, intervalIntegral.integral_sub hfg_int (hfρ_int.const_mul I_g),
      intervalIntegral.integral_const_mul] at h0
    rw [hsplit2, intervalIntegral.integral_sub hfg_int
      ((hg.continuous.intervalIntegrable a b).const_mul C),
      intervalIntegral.integral_const_mul]
    dsimp only [C, I_g] at h0 ⊢
    linarith
  have hae := ae_eq_zero_of_integral_mul_c2_compact_eq_zero hab hF_int hF_orth
  exact hae.mono fun t ht => sub_eq_zero.mp ht

/-- **Free-Test Integration by Parts for `H¹₀(Q_L)`:**
for EVERY `w ∈ H10Box3 L hL`, EVERY `Φ ∈ C¹(ℝ³, ℝ)` (NO boundary vanishing needed on `Φ`!), and
EVERY axis `j : Fin 3`,
`∫_{Q_L} ((∂_j w) Φ + w (∂_j Φ)) dx = 0`. -/
theorem h10_ibp_free_test {L : ℝ} (hL : 0 < L) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    {Φ : R3 → ℝ} (hΦ : ContDiff ℝ 1 Φ) (j : Fin 3) :
    ∫ x in boxSetND b3 L,
      ((w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * Φ x +
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec Φ x j) = 0 := by
  let testLp : H1Ambient L := ibpTestLp L Φ hΦ j
  have hinner_eq : ∀ u : H1Box3 L,
      ⟪u.1, testLp⟫ = ∫ x in boxSetND b3 L,
        ((u.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * Φ x +
          (u.1 x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec Φ x j) := fun u => by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hΦ j)).coeFn_toLp]
      with x hx
    change ⟪u.1 x, ((memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec hΦ j)).toLp (ibpTestVec Φ j)) x⟫ = _
    rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
    have h1' : (1 : Fin 4) = Fin.succ 0 := rfl
    have h2' : (2 : Fin 4) = Fin.succ 1 := rfl
    have h3' : (3 : Fin 4) = Fin.succ 2 := rfl
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp,
      h1', h2', h3']
    fin_cases j <;> simp [Fin.succ] <;> ring
  rw [← hinner_eq w]
  have hcl : IsClosed { u : H1Box3 L | ⟪u.1, testLp⟫ = 0 } :=
    isClosed_eq ((continuous_subtype_val.inner continuous_const)) continuous_const
  refine H10Box3_closed_prop hL hcl (fun e he hbe => ?_) w hw
  -- For `e ∈ C²₀(Q_L)`, swap `e` and `Φ` in the defining IBP identity of `embH1 Φ`.
  have hΦ_ibp := (embH1 L hL Φ hΦ).2 e he hbe j
  rw [MeasureTheory.L2.inner_def] at hΦ_ibp
  rw [hinner_eq (embH1 L hL e (he.of_le (by norm_num)))]
  have hae1 : (fun x =>
      ((embH1 L hL e (he.of_le (by norm_num))).1 x j.succ * Φ x +
        (embH1 L hL e (he.of_le (by norm_num))).1 x 0 * gradVec Φ x j)) =ᵐ[μBox3 L]
      fun x => gradVec e x j * Φ x + e x * gradVec Φ x j := by
    filter_upwards [(memLp_two_μBox3_of_continuous L
      (continuous_jet4 (he.of_le (by norm_num)))).coeFn_toLp] with x hx
    change ((memLp_two_μBox3_of_continuous L
        (continuous_jet4 (he.of_le (by norm_num)))).toLp (jet4 e) x) j.succ * Φ x +
      ((memLp_two_μBox3_of_continuous L
        (continuous_jet4 (he.of_le (by norm_num)))).toLp (jet4 e) x) 0 * gradVec Φ x j = _
    rw [hx]; simp [jet4]
  have hae2 : (fun x => ⟪(embH1 L hL Φ hΦ).1 x, ibpTestLp L e (he.of_le (by norm_num)) j x⟫) =ᵐ[
      μBox3 L] fun x => Φ x * gradVec e x j + gradVec Φ x j * e x := by
    filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hΦ)).coeFn_toLp,
      (memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec (he.of_le (by norm_num)) j)).coeFn_toLp] with x h1 h2
    change ⟪((memLp_two_μBox3_of_continuous L (continuous_jet4 hΦ)).toLp (jet4 Φ)) x,
      ((memLp_two_μBox3_of_continuous L
        (continuous_ibpTestVec (he.of_le (by norm_num)) j)).toLp (ibpTestVec e j)) x⟫ = _
    rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
    have h1' : (1 : Fin 4) = Fin.succ 0 := rfl
    have h2' : (2 : Fin 4) = Fin.succ 1 := rfl
    have h3' : (3 : Fin 4) = Fin.succ 2 := rfl
    simp only [star_trivial, dotProduct, Fin.sum_univ_four, jet4, ibpTestVec, WithLp.ofLp_toLp,
      h1', h2', h3', Fin.cases_zero, Fin.cases_succ]
    fin_cases j <;> simp [Fin.succ] <;> ring
  rw [integral_congr_ae hae1]
  have hcomm : (fun x => gradVec e x j * Φ x + e x * gradVec Φ x j) =
      fun x => Φ x * gradVec e x j + gradVec Φ x j * e x := funext fun x => by ring
  rw [hcomm, ← integral_congr_ae hae2]
  exact hΦ_ibp

/-- **Free-Test Green's Laplacian Identity for `H¹₀(Q_L)`:**
for EVERY `w ∈ H10Box3 L hL` and EVERY `Ψ ∈ C²(ℝ³, ℝ)` (NO boundary vanishing required on `Ψ`!),
`h1AnisoBilin L (fun _ => 1) w (embH1 L hL Ψ _) = -∫_{Q_L} w · (∑_j ∂_{jj} Ψ) dx`. -/
theorem h10_green_laplacian_free_test {L : ℝ} (hL : 0 < L) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    {Ψ : R3 → ℝ} (hΨ : ContDiff ℝ 2 Ψ) :
    h1AnisoBilin L (fun _ => 1) w (embH1 L hL Ψ (hΨ.of_le (by norm_num))) =
      -∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        ∑ j : Fin 3, gradVec (fun z => gradVec Ψ z j) x j := by
  have hgradΨ_c1 : ∀ j : Fin 3, ContDiff ℝ 1 (fun z => gradVec Ψ z j) := fun j =>
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
      ((contDiff_succ_iff_fderiv.mp hΨ).2.2)
  have hval_lp : MemLp (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) 2 (μBox3 L) := by
    refine (Lp.memLp (h1ValLp L w)).ae_eq ?_
    filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
    change (valProjCLM.compLp w.1) x = _
    rw [hx]; rfl
  have hgrad_lp : ∀ j : Fin 3,
      MemLp (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) 2 (μBox3 L) := fun j => by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) j.succ :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).compLpL 2 (μBox3 L) w.1 |> Lp.memLp).ae_eq ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j.succ :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).coeFn_compLp w.1] with x hx
    change ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).compLp w.1) x = _
    rw [hx]; rfl
  have hint1 : ∀ j : Fin 3,
      IntegrableOn (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec Ψ x j)
        (boxSetND b3 L) volume := fun j =>
    (hgrad_lp j).integrable_mul (memLp_two_μBox3_of_continuous L (hgradΨ_c1 j).continuous)
  have hint2 : ∀ j : Fin 3,
      IntegrableOn (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
          gradVec (fun z => gradVec Ψ z j) x j) (boxSetND b3 L) volume := fun j =>
    hval_lp.integrable_mul (memLp_two_μBox3_of_continuous L
      (continuous_gradVec_coord_h1 (hgradΨ_c1 j) j))
  have hterm : ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec Ψ x j =
        -∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
          gradVec (fun z => gradVec Ψ z j) x j := fun j => by
    have hibp := h10_ibp_free_test hL hw (hgradΨ_c1 j) j
    rw [integral_add (hint1 j) (hint2 j)] at hibp
    linarith
  have hbilin : h1AnisoBilin L (fun _ => 1) w (embH1 L hL Ψ (hΨ.of_le (by norm_num))) =
      ∑ j : Fin 3, ∫ x in boxSetND b3 L,
        (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec Ψ x j := by
    unfold h1AnisoBilin
    have hae : (fun x =>
        dotProduct (fun i : Fin 3 => (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
          ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec
            (fun j : Fin 3 => ((embH1 L hL Ψ (hΨ.of_le (by norm_num))).1 x :
              EuclideanSpace ℝ (Fin 4)) j.succ))) =ᵐ[μBox3 L]
        fun x => ∑ j : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec Ψ x j := by
      filter_upwards [(memLp_two_μBox3_of_continuous L
        (continuous_jet4 (hΨ.of_le (by norm_num)))).coeFn_toLp] with x hx
      rw [Matrix.one_mulVec]
      unfold dotProduct
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      change ((memLp_two_μBox3_of_continuous L
        (continuous_jet4 (hΨ.of_le (by norm_num)))).toLp (jet4 Ψ) x) j.succ = _
      rw [hx]; simp [jet4]
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun j _ => hint1 j]
  rw [hbilin]
  simp_rw [hterm, Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ fun j _ => hint2 j]
  congr 1
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => ?_
  rw [Finset.mul_sum]

end WeakConstancyAndFreeIBP

/-! ## Section 3: Harmonic Front-Slab Series, Patch/Sub-Box Vanishing & 6-Face Symmetries -/

section HarmonicSlabAndFaceSymmetries

/-- Transverse 2D Dirichlet sine eigenvalue `μ_{n₁,n₂} = √((π(n₁+1)/L)² + (π(n₂+1)/L)²) > 0`. -/
noncomputable def slabModeEig (L : ℝ) (n₁ n₂ : ℕ) : ℝ :=
  Real.sqrt ((Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 + (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2)

theorem slabModeEig_pos {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) : 0 < slabModeEig L n₁ n₂ := by
  unfold slabModeEig; exact Real.sqrt_pos.mpr (by positivity)

theorem slabModeEig_sq {L : ℝ} (n₁ n₂ : ℕ) :
    (slabModeEig L n₁ n₂) ^ 2 =
      (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 + (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem slabModeEig_ge_sum {L : ℝ} (hL : 0 < L) (n₁ n₂ : ℕ) :
    (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) / Real.sqrt 2 ≤
      slabModeEig L n₁ n₂ := by
  set a : ℝ := Real.pi * ((n₁ : ℝ) + 1) / L
  set b : ℝ := Real.pi * ((n₂ : ℝ) + 1) / L
  have hsq : ((a + b) / Real.sqrt 2) ^ 2 ≤ (slabModeEig L n₁ n₂) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), slabModeEig_sq]
    nlinarith [sq_nonneg (a - b)]
  have hnn : 0 ≤ (a + b) / Real.sqrt 2 := by positivity
  nlinarith [slabModeEig_pos hL n₁ n₂]

/-- Measurable equivalence `(ℝ × (ℝ × ℝ)) ≃ᵐ R3` preserving 3D Lebesgue measure. -/
private noncomputable def eSlab3 : (ℝ × ℝ × ℝ) ≃ᵐ R3 where
  toFun p := WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  invFun x := (x 0, x 1, x 2)
  left_inv := fun ⟨_, _, _⟩ => rfl
  right_inv x := by ext j; fin_cases j <;> rfl
  measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun j => by fin_cases j <;> fun_prop)
  measurable_invFun :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.measurable.prodMk
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.measurable.prodMk
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.measurable)

private lemma measurePreserving_eSlab3 : MeasurePreserving eSlab3 volume volume := by
  have h1 := measurePreserving_boxCoordEquiv b3
  have h2 : MeasurePreserving (MeasurableEquiv.finTwoArrow.symm) volume volume :=
    (volume_preserving_finTwoArrow (α := ℝ)).symm
  let eq3 : (ℝ × ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.finTwoArrow.symm)).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have heq : (eSlab3 : (ℝ × ℝ × ℝ) → R3) = fun p => boxCoordEquiv b3 (eq3 p) := by
    funext ⟨a, b, c⟩; ext j
    have hinner := boxCoordEquiv_inner b3 (eq3 (a, b, c)) j
    rw [show ⟪b3 j, boxCoordEquiv b3 (eq3 (a, b, c))⟫ =
      boxCoordEquiv b3 (eq3 (a, b, c)) j by simp [b3, EuclideanSpace.inner_single_left]] at hinner
    rw [hinner]
    fin_cases j <;> rfl
  have hmp_eq3 : MeasurePreserving eq3 volume volume :=
    ((MeasurePreserving.id volume).prod h2).trans
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hcomp := h1.comp hmp_eq3
  simpa [Function.comp_def, ← heq] using hcomp

private lemma prod_restrict_eSlab3 (K : Set ℝ) :
    (volume.restrict K).prod (volume.restrict (K ×ˢ K)) =
      (volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K)) := by
  rw [Measure.prod_restrict]
  rfl

private lemma preimage_eSlab3_boxSetND (L : ℝ) :
    eSlab3 ⁻¹' boxSetND b3 L =
      Set.Ioc (-L / 2) (L / 2) ×ˢ (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) := by
  ext ⟨a, b, c⟩
  simp only [Set.mem_preimage, Set.mem_prod, boxSetND, Set.mem_ofPred_eq, Set.mem_Ioc]
  have h0 : ⟪b3 0, eSlab3 (a, b, c)⟫ = a := by
    rw [show ⟪b3 0, eSlab3 (a, b, c)⟫ = (eSlab3 (a, b, c) : R3) 0 by
      simp [b3, EuclideanSpace.inner_single_left]]
    rfl
  have h1 : ⟪b3 1, eSlab3 (a, b, c)⟫ = b := by
    rw [show ⟪b3 1, eSlab3 (a, b, c)⟫ = (eSlab3 (a, b, c) : R3) 1 by
      simp [b3, EuclideanSpace.inner_single_left]]
    rfl
  have h2 : ⟪b3 2, eSlab3 (a, b, c)⟫ = c := by
    rw [show ⟪b3 2, eSlab3 (a, b, c)⟫ = (eSlab3 (a, b, c) : R3) 2 by
      simp [b3, EuclideanSpace.inner_single_left]]
    rfl
  constructor
  · intro h; exact ⟨h0 ▸ h 0, h1 ▸ h 1, h2 ▸ h 2⟩
  · rintro ⟨ha, hb, hc⟩ j
    fin_cases j
    · change -L / 2 < ⟪b3 0, eSlab3 (a, b, c)⟫ ∧ ⟪b3 0, eSlab3 (a, b, c)⟫ ≤ L / 2
      rwa [h0]
    · change -L / 2 < ⟪b3 1, eSlab3 (a, b, c)⟫ ∧ ⟪b3 1, eSlab3 (a, b, c)⟫ ≤ L / 2
      rwa [h1]
    · change -L / 2 < ⟪b3 2, eSlab3 (a, b, c)⟫ ∧ ⟪b3 2, eSlab3 (a, b, c)⟫ ≤ L / 2
      rwa [h2]

/-- Fubini disintegration of an integrable function on `Q_L = boxSetND b3 L` into `x 0` and
`(x 1, x 2)`. -/
theorem integral_boxSetND_fubini_x0 {L : ℝ} {f : R3 → ℝ}
    (hf : IntegrableOn f (boxSetND b3 L) volume) :
    ∫ x in boxSetND b3 L, f x =
      ∫ t in Set.Ioc (-L / 2) (L / 2),
        ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
          f (WithLp.toLp 2 ![t, y.1, y.2]) := by
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  rw [← measurePreserving_eSlab3.setIntegral_preimage_emb eSlab3.measurableEmbedding (g := f),
    preimage_eSlab3_boxSetND L]
  have hf' : Integrable (fun p : ℝ × ℝ × ℝ => f (eSlab3 p))
      ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
    rw [prod_restrict_eSlab3 K]
    have hpre := (measurePreserving_eSlab3.integrableOn_comp_preimage
      eSlab3.measurableEmbedding).mpr hf
    rwa [preimage_eSlab3_boxSetND L] at hpre
  change ∫ p, f (eSlab3 p) ∂((volume : Measure (ℝ × ℝ × ℝ)).restrict (K ×ˢ (K ×ˢ K))) = _
  rw [← prod_restrict_eSlab3 K, integral_prod _ hf']
  rfl

/-- Completeness of 3D Dirichlet sine modes on any measurable subset `S ⊆ Q_L`: if `f ∈ L²(Q_L)`
has zero integral against `sineMode3D L m` on `S` for every `m : Fin 3 → ℕ`, then `f = 0` a.e.
on `S`. -/
theorem ae_eq_zero_on_subset_of_sineMode3D_orth {L : ℝ} (hL : 0 < L) {S : Set R3}
    (hS_meas : MeasurableSet S) (hS_sub : S ⊆ boxSetND b3 L) {f : R3 → ℝ}
    (hf : MemLp f 2 (μBox3 L))
    (horth : ∀ m : Fin 3 → ℕ, ∫ x in S, f x * sineMode3D L m x = 0) :
    ∀ᵐ x ∂(volume.restrict S), f x = 0 := by
  let g : R3 → ℂ := S.indicator (fun x => (f x : ℂ))
  have hg_mem : MemLp g 2 (μBox3 L) :=
    MemLp.indicator hS_meas.nullMeasurableSet (Complex.ofRealCLM.comp_memLp' hf)
  let gLp : Lp ℂ 2 (μBox3 L) := hg_mem.toLp g
  have hcoeff0 : ∀ m : Fin 3 → ℕ, (sineHilbertBasis3D hL).repr gLp m = 0 := fun m => by
    rw [HilbertBasis.repr_apply_apply]
    change inner ℂ ((sineHilbertBasis3D hL) m) gLp = 0
    have hbasis_eq : (sineHilbertBasis3D hL) m =
        (memLp_two_μBox3_of_continuous L
          (Complex.continuous_ofReal.comp (contDiff_sineMode3D L m).continuous)).toLp
          (fun x => (sineMode3D L m x : ℂ)) := by
      unfold sineHilbertBasis3D
      rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
      rfl
    rw [hbasis_eq, MeasureTheory.L2.inner_def]
    have hae : (fun x => inner ℂ
          (((memLp_two_μBox3_of_continuous L
            (Complex.continuous_ofReal.comp (contDiff_sineMode3D L m).continuous)).toLp
            (fun x => (sineMode3D L m x : ℂ))) x) (gLp x)) =ᵐ[μBox3 L]
        fun x => S.indicator (fun y => ((f y * sineMode3D L m y : ℝ) : ℂ)) x := by
      have hm_lp : MemLp (fun x : R3 => (sineMode3D L m x : ℂ)) 2 (μBox3 L) :=
        memLp_two_μBox3_of_continuous L
          (Complex.continuous_ofReal.comp (contDiff_sineMode3D L m).continuous)
      filter_upwards [hm_lp.coeFn_toLp, hg_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply]
      dsimp only [g]
      by_cases hx : x ∈ S
      · simp [Set.indicator_of_mem hx, Complex.conj_ofReal]
      · simp [Set.indicator_of_notMem hx]
    rw [integral_congr_ae hae, integral_indicator hS_meas,
      Measure.restrict_restrict hS_meas, Set.inter_eq_left.mpr hS_sub,
      integral_complex_ofReal, horth m, Complex.ofReal_zero]
  have hg0 : gLp = 0 := by
    apply (sineHilbertBasis3D hL).repr.injective
    ext m; rw [map_zero]; exact hcoeff0 m
  have hae_box : ∀ᵐ x ∂(μBox3 L), g x = 0 := by
    filter_upwards [hg_mem.coeFn_toLp, Lp.ext_iff.mp hg0,
      Lp.coeFn_zero ℂ 2 (μBox3 L)] with x h1 h2 h3
    rw [← h1, h2, h3]; rfl
  have hae_S : ∀ᵐ x ∂(volume.restrict S), g x = 0 :=
    ae_mono (Measure.restrict_mono hS_sub le_rfl) hae_box
  filter_upwards [ae_restrict_mem hS_meas, hae_S] with x hx hgx
  dsimp only [g] at hgx
  rw [Set.indicator_of_mem hx] at hgx
  exact Complex.ofReal_eq_zero.mp hgx

/-- Transverse 2D sine projection `t ↦ ∫_{(-L/2,L/2)²} u(t, y₁, y₂) s_{n₁}(y₁) s_{n₂}(y₂)` of a
3D function `u : R3 → ℝ`. -/
noncomputable def transverseProj (L : ℝ) (u : R3 → ℝ) (n₁ n₂ : ℕ) (t : ℝ) : ℝ :=
  ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
    u (WithLp.toLp 2 ![t, y.1, y.2]) * sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2

private lemma transverseProj_integrableOn {L : ℝ} {u : R3 → ℝ} (hu : MemLp u 2 (μBox3 L))
    (n₁ n₂ : ℕ) :
    IntegrableOn (transverseProj L u n₁ n₂) (Set.Ioc (-L / 2) (L / 2)) volume := by
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  have hprod_int : Integrable (fun p : ℝ × ℝ × ℝ =>
      u (eSlab3 p) * sineMode1D L n₁ p.2.1 * sineMode1D L n₂ p.2.2)
      ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
    rw [prod_restrict_eSlab3 K]
    have hc : Continuous (fun x : R3 => sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) :=
      ((contDiff_sineMode1D L n₁).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mul
      ((contDiff_sineMode1D L n₂).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
    have hcomp : IntegrableOn (fun x => u x * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2))
        (boxSetND b3 L) volume :=
      (hu.integrable_mul (memLp_two_μBox3_of_continuous L hc)).congr
        (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)
    have hpre := (measurePreserving_eSlab3.integrableOn_comp_preimage
      eSlab3.measurableEmbedding).mpr hcomp
    rw [preimage_eSlab3_boxSetND L] at hpre
    exact hpre.congr_fun (fun ⟨_, _, _⟩ _ => rfl)
      (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  exact hprod_int.integral_prod_left

private lemma transverseProj_fubini_pair {L R₀ : ℝ} (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    {u : R3 → ℝ} (hu : MemLp u 2 (μBox3 L)) (n₁ n₂ : ℕ) {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hψ0 : ∀ t, t ≤ R₀ → ψ t = 0) :
    ∫ x in boxSetND b3 L, u x * (ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) =
      ∫ t in R₀..(L / 2), transverseProj L u n₁ n₂ t * ψ t := by
  have hcont : Continuous
      (fun x : R3 => ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) :=
    ((hψ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
      ((contDiff_sineMode1D L n₁).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
      ((contDiff_sineMode1D L n₂).continuous.comp
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)
  have hint : IntegrableOn
      (fun x => u x * (ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)))
      (boxSetND b3 L) volume := hu.integrable_mul (memLp_two_μBox3_of_continuous L hcont)
  rw [integral_boxSetND_fubini_x0 hint]
  have hinner : ∀ t : ℝ,
      ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
        u (WithLp.toLp 2 ![t, y.1, y.2]) *
          (ψ ((WithLp.toLp 2 ![t, y.1, y.2] : R3) 0) *
            sineMode1D L n₁ ((WithLp.toLp 2 ![t, y.1, y.2] : R3) 1) *
            sineMode1D L n₂ ((WithLp.toLp 2 ![t, y.1, y.2] : R3) 2)) =
      transverseProj L u n₁ n₂ t * ψ t := fun t => by
    have hrew : (fun y : ℝ × ℝ =>
        u (WithLp.toLp 2 ![t, y.1, y.2]) *
          (ψ ((WithLp.toLp 2 ![t, y.1, y.2] : R3) 0) *
            sineMode1D L n₁ ((WithLp.toLp 2 ![t, y.1, y.2] : R3) 1) *
            sineMode1D L n₂ ((WithLp.toLp 2 ![t, y.1, y.2] : R3) 2))) =
        fun y => (u (WithLp.toLp 2 ![t, y.1, y.2]) * sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2) *
          ψ t := funext fun y => by
      change u (WithLp.toLp 2 ![t, y.1, y.2]) *
        (ψ t * sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2) = _
      ring
    rw [hrew, integral_mul_const]; rfl
  simp_rw [hinner]
  rw [intervalIntegral.integral_of_le hR₀_hi.le]
  have hsplit : Set.Ioc (-L / 2) (L / 2) = Set.Ioc (-L / 2) R₀ ∪ Set.Ioc R₀ (L / 2) :=
    (Set.Ioc_union_Ioc_eq_Ioc hR₀_lo hR₀_hi.le).symm
  have hdisj : Disjoint (Set.Ioc (-L / 2) R₀) (Set.Ioc R₀ (L / 2)) :=
    Set.Ioc_disjoint_Ioc_of_le le_rfl
  have hint_t : IntegrableOn (fun t => transverseProj L u n₁ n₂ t * ψ t)
      (Set.Ioc (-L / 2) (L / 2)) volume := by
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
    refine ((transverseProj_integrableOn hu n₁ n₂).norm.const_mul (max Mψ 0)).mono'
      ((transverseProj_integrableOn hu n₁ n₂).aestronglyMeasurable.mul
        hψ.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right
      ((hMψ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc
    (hint_t.mono_set (Set.Ioc_subset_Ioc_right hR₀_hi.le))
    (hint_t.mono_set (Set.Ioc_subset_Ioc_left hR₀_lo))]
  have hleft0 : ∫ t in Set.Ioc (-L / 2) R₀, transverseProj L u n₁ n₂ t * ψ t = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun t ht => by rw [hψ0 t ht.2, mul_zero]
  rw [hleft0, zero_add]

private lemma slab_mode_ode_rep {L R₀ : ℝ} (hL : 0 < L) (hR₀_lo : -L / 2 ≤ R₀)
    (hR₀_hi : R₀ < L / 2) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    (n₁ n₂ : ℕ) :
    let w0 : R3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0
    let w1 : R3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 1
    ∃ a_val : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (L / 2))),
      transverseProj L w0 n₁ n₂ t = a_val * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t)) ∧
      transverseProj L w1 n₁ n₂ t =
        -slabModeEig L n₁ n₂ * a_val * Real.cosh (slabModeEig L n₁ n₂ * (L / 2 - t)) := by
  intro w0 w1
  let R₁ : ℝ := (R₀ + L / 2) / 2
  let μ : ℝ := slabModeEig L n₁ n₂
  have hμ : 0 < μ := slabModeEig_pos hL n₁ n₂
  have hw0_lp : MemLp w0 2 (μBox3 L) := by
    refine (Lp.memLp (h1ValLp L w)).ae_eq ?_
    filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
    change (valProjCLM.compLp w.1) x = _; rw [hx]; rfl
  have hw1_lp : MemLp w1 2 (μBox3 L) := by
    refine ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).compLpL 2 (μBox3 L) w.1 |> Lp.memLp).ae_eq ?_
    filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4) :
        EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).coeFn_compLp w.1] with x hx
    change ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).compLp w.1) x = _; rw [hx]; rfl
  let c : ℝ → ℝ := transverseProj L w0 n₁ n₂
  let d : ℝ → ℝ := transverseProj L w1 n₁ n₂
  have hc_int : IntegrableOn c (Set.Ioo R₀ (L / 2)) volume :=
    (transverseProj_integrableOn hw0_lp n₁ n₂).mono_set
      (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left hR₀_lo))
  have hd_int : IntegrableOn d (Set.Ioo R₀ (L / 2)) volume :=
    (transverseProj_integrableOn hw1_lp n₁ n₂).mono_set
      (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_left hR₀_lo))
  -- Identity (A): `∫_{R₀}^{L/2} (d ψ + c ψ') = 0` for `ψ ∈ C²` vanishing on `(-∞, R₀]`.
  have hIdA : ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → (∀ t, t ≤ R₀ → ψ t = 0) →
      ∫ t in R₀..(L / 2), (d t * ψ t + c t * deriv ψ t) = 0 := fun ψ hψ hψ0 => by
    let Φ : R3 → ℝ := fun x => ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)
    have hΦ_c1 : ContDiff ℝ 1 Φ :=
      (((hψ.of_le (by norm_num)).comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (((contDiff_sineMode1D L n₁).of_le (by simp)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (((contDiff_sineMode1D L n₂).of_le (by simp)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hgradΦ0 : ∀ x : R3, gradVec Φ x 0 =
        deriv ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2) := fun x => by
      unfold gradVec
      have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add x
      have h1 : HasDerivAt (fun t : ℝ => Φ (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
          (fderiv ℝ Φ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
        have hx0 : x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = x := by simp
        have hf' : HasFDerivAt Φ (fderiv ℝ Φ x)
            (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
          rw [hx0]; exact (hΦ_c1.differentiable one_ne_zero x).hasFDerivAt
        exact hf'.comp_hasDerivAt 0 hl
      have hfun : (fun t : ℝ => Φ (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
          fun t => ψ (x 0 + t) * (sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) := by
        funext t; dsimp only [Φ]
        have e0 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by simp
        have e1 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
        have e2 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
        rw [e0, e1, e2]; ring
      have h2 : HasDerivAt (fun t : ℝ => Φ (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
          (deriv ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) 0 := by
        rw [hfun]
        have hsh : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have hdψ : HasDerivAt ψ (deriv ψ (x 0)) (x 0 + 0) := by
          rw [add_zero]; exact (hψ.differentiable (by norm_num) (x 0)).hasDerivAt
        refine ((hdψ.comp 0 hsh).mul_const _).congr_deriv ?_; ring
      exact h1.unique h2
    have hψ'_0 : ∀ t, t ≤ R₀ → deriv ψ t = 0 := fun t ht => by
      by_cases hlt : t < R₀
      · have hev : ψ =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => hψ0 s hs.le
        rw [hev.deriv_eq]; simp
      · have hteq : t = R₀ := le_antisymm ht (not_lt.mp hlt)
        rw [hteq]
        have hcont_d : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
        let seq : ℕ → ℝ := fun n => R₀ - 1 / ((n : ℝ) + 1)
        have hseq : Tendsto seq atTop (𝓝 R₀) := by
          simpa [seq, sub_zero] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h0n : ∀ n, deriv ψ (seq n) = 0 := fun n => by
          have hlt' : seq n < R₀ := by
            dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          have hev : ψ =ᶠ[𝓝 (seq n)] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt') fun s hs => hψ0 s hs.le
          rw [hev.deriv_eq]; simp
        exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.comp hseq)
          (tendsto_const_nhds.congr fun n => (h0n n).symm)
    have hibp := h10_ibp_free_test hL hw hΦ_c1 0
    have hint1 : IntegrableOn (fun x => w1 x * Φ x) (boxSetND b3 L) volume :=
      hw1_lp.integrable_mul (memLp_two_μBox3_of_continuous L hΦ_c1.continuous)
    have hint2 : IntegrableOn (fun x => w0 x * gradVec Φ x 0) (boxSetND b3 L) volume :=
      hw0_lp.integrable_mul (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hΦ_c1 0))
    change ∫ x in boxSetND b3 L, (w1 x * Φ x + w0 x * gradVec Φ x 0) = 0 at hibp
    rw [integral_add hint1 hint2] at hibp
    have h1 := transverseProj_fubini_pair hR₀_lo hR₀_hi hw1_lp n₁ n₂ hψ.continuous hψ0
    have h2_rew : ∫ x in boxSetND b3 L, w0 x * gradVec Φ x 0 =
        ∫ x in boxSetND b3 L,
          w0 x * (deriv ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) :=
      setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hgradΦ0 x]
    have h2 := transverseProj_fubini_pair hR₀_lo hR₀_hi hw0_lp n₁ n₂
      (hψ.continuous_deriv (by norm_num)) hψ'_0
    rw [h2_rew, h2, h1] at hibp
    have hd_ii : IntervalIntegrable (fun t => d t * ψ t) volume R₀ (L / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀_hi.le]
      have hd_ioc : IntegrableOn d (Set.Ioc R₀ (L / 2)) volume :=
        hd_int.congr_set_ae Ioo_ae_eq_Ioc.symm
      obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuous.continuousOn
      refine (hd_ioc.norm.const_mul (max Mψ 0)).mono'
        (hd_ioc.aestronglyMeasurable.mul hψ.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hMψ t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
    have hc_ii : IntervalIntegrable (fun t => c t * deriv ψ t) volume R₀ (L / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀_hi.le]
      have hc_ioc : IntegrableOn c (Set.Ioc R₀ (L / 2)) volume :=
        hc_int.congr_set_ae Ioo_ae_eq_Ioc.symm
      have hcd' : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
      obtain ⟨Mψ', hMψ'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd'.continuousOn
      refine (hc_ioc.norm.const_mul (max Mψ' 0)).mono'
        (hc_ioc.aestronglyMeasurable.mul hcd'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hMψ' t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
    rw [intervalIntegral.integral_add hd_ii hc_ii]
    exact hibp
  -- Identity (B): `∫_{R₀}^{L/2} (d ψ' + μ² c ψ) = 0` for `ψ ∈ C²_c(R₀, L/2)`.
  have hIdB : ∀ ψ : ℝ → ℝ, ContDiff ℝ 2 ψ → (∀ t, t ≤ R₀ ∨ L / 2 ≤ t → ψ t = 0) →
      ∫ t in R₀..(L / 2), (d t * deriv ψ t + μ ^ 2 * c t * ψ t) = 0 := fun ψ hψ hψ0 => by
    let φ : R3 → ℝ := fun x => ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)
    have hφ_c2 : ContDiff ℝ 2 φ :=
      ((hψ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (((contDiff_sineMode1D L n₁).of_le (by simp)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (((contDiff_sineMode1D L n₂).of_le (by simp)).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have hφ_bdry : VanishesBoxBdryR L φ := fun j y _ => by
      have hcoord : ∀ (i : Fin 3) (s : ℝ), boxPoint b3 i s y i = s := fun i s => by
        have h := boxPoint_inner_same b3 i s y
        rwa [show ⟪b3 i, boxPoint b3 i s y⟫ = boxPoint b3 i s y i by
          simp [b3, EuclideanSpace.inner_single_left]] at h
      fin_cases j
      · refine ⟨?_, ?_⟩
        · change ψ (boxPoint b3 0 (L / 2) y 0) * _ * _ = 0
          rw [hcoord 0 (L / 2), hψ0 (L / 2) (Or.inr le_rfl), zero_mul, zero_mul]
        · change ψ (boxPoint b3 0 (-L / 2) y 0) * _ * _ = 0
          rw [hcoord 0 (-L / 2), hψ0 (-L / 2) (Or.inl hR₀_lo), zero_mul, zero_mul]
      · refine ⟨?_, ?_⟩
        · change _ * sineMode1D L n₁ (boxPoint b3 1 (L / 2) y 1) * _ = 0
          rw [hcoord 1 (L / 2), sineMode1D_pos_half hL, mul_zero, zero_mul]
        · change _ * sineMode1D L n₁ (boxPoint b3 1 (-L / 2) y 1) * _ = 0
          rw [hcoord 1 (-L / 2), sineMode1D_neg_half, mul_zero, zero_mul]
      · refine ⟨?_, ?_⟩
        · change _ * _ * sineMode1D L n₂ (boxPoint b3 2 (L / 2) y 2) = 0
          rw [hcoord 2 (L / 2), sineMode1D_pos_half hL, mul_zero]
        · change _ * _ * sineMode1D L n₂ (boxPoint b3 2 (-L / 2) y 2) = 0
          rw [hcoord 2 (-L / 2), sineMode1D_neg_half, mul_zero]
    have hφ_supp : ∀ x : R3, x 0 ≤ R₀ → φ x = 0 := fun x hx => by
      dsimp only [φ]; rw [hψ0 (x 0) (Or.inl hx), zero_mul, zero_mul]
    have h0 := hharm φ hφ_c2 hφ_bdry hφ_supp
    have hgradφ0 : ∀ x : R3, gradVec φ x 0 =
        deriv ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2) := fun x => by
      unfold gradVec
      have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add x
      have h1 : HasDerivAt (fun t : ℝ => φ (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
          (fderiv ℝ φ x (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) 0 := by
        have hx0 : x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = x := by simp
        have hf' : HasFDerivAt φ (fderiv ℝ φ x)
            (x + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) := by
          rw [hx0]; exact (hφ_c2.differentiable (by norm_num) x).hasFDerivAt
        exact hf'.comp_hasDerivAt 0 hl
      have hfun : (fun t : ℝ => φ (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
          fun t => ψ (x 0 + t) * (sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) := by
        funext t; dsimp only [φ]
        have e0 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by simp
        have e1 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
        have e2 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
        rw [e0, e1, e2]; ring
      have h2 : HasDerivAt (fun t : ℝ => φ (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
          (deriv ψ (x 0) * sineMode1D L n₁ (x 1) * sineMode1D L n₂ (x 2)) 0 := by
        rw [hfun]
        have hsh : HasDerivAt (fun t : ℝ => x 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 0)
        have hdψ : HasDerivAt ψ (deriv ψ (x 0)) (x 0 + 0) := by
          rw [add_zero]; exact (hψ.differentiable (by norm_num) (x 0)).hasDerivAt
        refine ((hdψ.comp 0 hsh).mul_const _).congr_deriv ?_; ring
      exact h1.unique h2
    have hgradφ1 : ∀ x : R3, gradVec φ x 1 =
        ψ (x 0) * deriv (sineMode1D L n₁) (x 1) * sineMode1D L n₂ (x 2) := fun x => by
      unfold gradVec
      have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add x
      have h1 : HasDerivAt (fun t : ℝ => φ (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
          (fderiv ℝ φ x (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) 0 := by
        have hx0 : x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = x := by simp
        have hf' : HasFDerivAt φ (fderiv ℝ φ x)
            (x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
          rw [hx0]; exact (hφ_c2.differentiable (by norm_num) x).hasFDerivAt
        exact hf'.comp_hasDerivAt 0 hl
      have hfun : (fun t : ℝ => φ (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) =
          fun t => sineMode1D L n₁ (x 1 + t) * (ψ (x 0) * sineMode1D L n₂ (x 2)) := by
        funext t; dsimp only [φ]
        have e0 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 := by simp
        have e1 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + t := by simp
        have e2 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
        rw [e0, e1, e2]; ring
      have h2 : HasDerivAt (fun t : ℝ => φ (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
          (ψ (x 0) * deriv (sineMode1D L n₁) (x 1) * sineMode1D L n₂ (x 2)) 0 := by
        rw [hfun]
        have hsh : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
        have hds : HasDerivAt (sineMode1D L n₁) (deriv (sineMode1D L n₁) (x 1)) (x 1 + 0) := by
          rw [add_zero]; exact (hasDerivAt_sineMode1D L n₁ (x 1)).deriv ▸
            hasDerivAt_sineMode1D L n₁ (x 1)
        refine ((hds.comp 0 hsh).mul_const _).congr_deriv ?_; ring
      exact h1.unique h2
    have hgradφ2 : ∀ x : R3, gradVec φ x 2 =
        ψ (x 0) * sineMode1D L n₁ (x 1) * deriv (sineMode1D L n₂) (x 2) := fun x => by
      unfold gradVec
      have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add x
      have h1 : HasDerivAt (fun t : ℝ => φ (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
          (fderiv ℝ φ x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 := by
        have hx0 : x + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = x := by simp
        have hf' : HasFDerivAt φ (fderiv ℝ φ x)
            (x + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
          rw [hx0]; exact (hφ_c2.differentiable (by norm_num) x).hasFDerivAt
        exact hf'.comp_hasDerivAt 0 hl
      have hfun : (fun t : ℝ => φ (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
          fun t => sineMode1D L n₂ (x 2 + t) * (ψ (x 0) * sineMode1D L n₁ (x 1)) := by
        funext t; dsimp only [φ]
        have e0 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = x 0 := by simp
        have e1 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
        have e2 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = x 2 + t := by simp
        rw [e0, e1, e2]; ring
      have h2 : HasDerivAt (fun t : ℝ => φ (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
          (ψ (x 0) * sineMode1D L n₁ (x 1) * deriv (sineMode1D L n₂) (x 2)) 0 := by
        rw [hfun]
        have hsh : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
        have hds : HasDerivAt (sineMode1D L n₂) (deriv (sineMode1D L n₂) (x 2)) (x 2 + 0) := by
          rw [add_zero]; exact (hasDerivAt_sineMode1D L n₂ (x 2)).deriv ▸
            hasDerivAt_sineMode1D L n₂ (x 2)
        refine ((hds.comp 0 hsh).mul_const _).congr_deriv ?_; ring
      exact h1.unique h2
    have hgradφ11 : ∀ x : R3, gradVec (fun z => gradVec φ z 1) x 1 =
        -(Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 * φ x := fun x => by
      have hrew : (fun z => gradVec φ z 1) = fun z =>
          ψ (z 0) * (Real.sqrt (2 / L) * (Real.pi * ((n₁ : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((n₁ : ℝ) + 1) / L * (z 1 + L / 2))) *
            sineMode1D L n₂ (z 2) := funext fun z => by
        rw [hgradφ1 z, (hasDerivAt_sineMode1D L n₁ (z 1)).deriv]
      have hcd1 : ContDiff ℝ 1 (fun z => gradVec φ z 1) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).contDiff.comp
          ((contDiff_succ_iff_fderiv (n := 1)).mp hφ_c2).2.2
      unfold gradVec
      have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).const_add x
      have h1 : HasDerivAt (fun t : ℝ =>
            gradVec φ (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1)
          (fderiv ℝ (fun z => gradVec φ z 1) x (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) 0 := by
        have hx0 : x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) = x := by simp
        have hf' : HasFDerivAt (fun z => gradVec φ z 1) (fderiv ℝ (fun z => gradVec φ z 1) x)
            (x + (0 : ℝ) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) := by
          rw [hx0]; exact (hcd1.differentiable one_ne_zero x).hasFDerivAt
        exact hf'.comp_hasDerivAt 0 hl
      have hfun : (fun t : ℝ => gradVec φ (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1) =
          fun t => (Real.sqrt (2 / L) * (Real.pi * ((n₁ : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((n₁ : ℝ) + 1) / L * ((x 1 + t) + L / 2))) *
            (ψ (x 0) * sineMode1D L n₂ (x 2)) := by
        funext t; rw [congrFun hrew _]
        have e0 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 := by simp
        have e1 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + t := by simp
        have e2 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
        rw [e0, e1, e2]; ring
      have h2 : HasDerivAt (fun t : ℝ =>
            gradVec φ (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1)
          (-(Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 * φ x) 0 := by
        rw [hfun]
        have hsh : HasDerivAt (fun t : ℝ => x 1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 1)
        have hd2' : HasDerivAt (fun u => Real.sqrt (2 / L) * (Real.pi * ((n₁ : ℝ) + 1) / L) *
              Real.cos (Real.pi * ((n₁ : ℝ) + 1) / L * (u + L / 2)))
            (-(Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 * sineMode1D L n₁ (x 1)) (x 1 + 0) := by
          rw [add_zero]; exact hasDerivAt_deriv_sineMode1D L n₁ (x 1)
        refine ((hd2'.comp 0 hsh).mul_const _).congr_deriv ?_; dsimp only [φ]; ring
      exact h1.unique h2
    have hgradφ22 : ∀ x : R3, gradVec (fun z => gradVec φ z 2) x 2 =
        -(Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 * φ x := fun x => by
      have hrew : (fun z => gradVec φ z 2) = fun z =>
          ψ (z 0) * sineMode1D L n₁ (z 1) *
            (Real.sqrt (2 / L) * (Real.pi * ((n₂ : ℝ) + 1) / L) *
              Real.cos (Real.pi * ((n₂ : ℝ) + 1) / L * (z 2 + L / 2))) := funext fun z => by
        rw [hgradφ2 z, (hasDerivAt_sineMode1D L n₂ (z 2)).deriv]
      have hcd2 : ContDiff ℝ 1 (fun z => gradVec φ z 2) :=
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).contDiff.comp
          ((contDiff_succ_iff_fderiv (n := 1)).mp hφ_c2).2.2
      unfold gradVec
      have hl : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).const_add x
      have h1 : HasDerivAt (fun t : ℝ =>
            gradVec φ (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)
          (fderiv ℝ (fun z => gradVec φ z 2) x (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 0 := by
        have hx0 : x + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) = x := by simp
        have hf' : HasFDerivAt (fun z => gradVec φ z 2) (fderiv ℝ (fun z => gradVec φ z 2) x)
            (x + (0 : ℝ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
          rw [hx0]; exact (hcd2.differentiable one_ne_zero x).hasFDerivAt
        exact hf'.comp_hasDerivAt 0 hl
      have hfun : (fun t : ℝ => gradVec φ (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2) =
          fun t => (Real.sqrt (2 / L) * (Real.pi * ((n₂ : ℝ) + 1) / L) *
            Real.cos (Real.pi * ((n₂ : ℝ) + 1) / L * ((x 2 + t) + L / 2))) *
            (ψ (x 0) * sineMode1D L n₁ (x 1)) := by
        funext t; rw [congrFun hrew _]
        have e0 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = x 0 := by simp
        have e1 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
        have e2 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = x 2 + t := by simp
        rw [e0, e1, e2]; ring
      have h2 : HasDerivAt (fun t : ℝ =>
            gradVec φ (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2)
          (-(Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 * φ x) 0 := by
        rw [hfun]
        have hsh : HasDerivAt (fun t : ℝ => x 2 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (x 2)
        have hd2' : HasDerivAt (fun u => Real.sqrt (2 / L) * (Real.pi * ((n₂ : ℝ) + 1) / L) *
              Real.cos (Real.pi * ((n₂ : ℝ) + 1) / L * (u + L / 2)))
            (-(Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 * sineMode1D L n₂ (x 2)) (x 2 + 0) := by
          rw [add_zero]; exact hasDerivAt_deriv_sineMode1D L n₂ (x 2)
        refine ((hd2'.comp 0 hsh).mul_const _).congr_deriv ?_; dsimp only [φ]; ring
      exact h1.unique h2
    have hgrad_lp : ∀ j : Fin 3,
        MemLp (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) 2 (μBox3 L) := fun j => by
      refine ((EuclideanSpace.proj (𝕜 := ℝ) j.succ :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).compLpL 2 (μBox3 L) w.1 |> Lp.memLp).ae_eq ?_
      filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) j.succ :
          EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).coeFn_compLp w.1] with x hx
      change ((EuclideanSpace.proj (𝕜 := ℝ) j.succ).compLp w.1) x = _; rw [hx]; rfl
    have hint_j : ∀ j : Fin 3,
        IntegrableOn (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec φ x j)
          (boxSetND b3 L) volume := fun j =>
      (hgrad_lp j).integrable_mul (memLp_two_μBox3_of_continuous L
        (continuous_gradVec_coord_h1 (hφ_c2.of_le (by norm_num)) j))
    have hbilin_sum : h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ_c2.of_le (by norm_num))) =
        (∫ x in boxSetND b3 L, w1 x * gradVec φ x 0) +
        (∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) (Fin.succ 1) * gradVec φ x 1) +
        (∫ x in boxSetND b3 L,
          (w.1 x : EuclideanSpace ℝ (Fin 4)) (Fin.succ 2) * gradVec φ x 2) := by
      unfold h1AnisoBilin
      have hae : (fun x =>
          dotProduct (fun i : Fin 3 => (w.1 x : EuclideanSpace ℝ (Fin 4)) i.succ)
            ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec
              (fun j : Fin 3 => ((embH1 L hL φ (hφ_c2.of_le (by norm_num))).1 x :
                EuclideanSpace ℝ (Fin 4)) j.succ))) =ᵐ[μBox3 L]
          fun x => ∑ j : Fin 3, (w.1 x : EuclideanSpace ℝ (Fin 4)) j.succ * gradVec φ x j := by
        filter_upwards [(memLp_two_μBox3_of_continuous L
          (continuous_jet4 (hφ_c2.of_le (by norm_num)))).coeFn_toLp] with x hx
        rw [Matrix.one_mulVec]; unfold dotProduct
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1
        change ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 (hφ_c2.of_le (by norm_num)))).toLp (jet4 φ) x) j.succ = _
        rw [hx]; simp [jet4]
      rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun j _ => hint_j j,
        Fin.sum_univ_three]
      rfl
    have hcd1 : ContDiff ℝ 1 (fun z => gradVec φ z 1) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).contDiff.comp
        ((contDiff_succ_iff_fderiv.mp hφ_c2).2.2)
    have hcd2 : ContDiff ℝ 1 (fun z => gradVec φ z 2) :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).contDiff.comp
        ((contDiff_succ_iff_fderiv.mp hφ_c2).2.2)
    have hibp1 := h10_ibp_free_test hL hw hcd1 1
    have hibp2 := h10_ibp_free_test hL hw hcd2 2
    have hi1' : IntegrableOn (fun x => w0 x * gradVec (fun z => gradVec φ z 1) x 1)
        (boxSetND b3 L) volume :=
      hw0_lp.integrable_mul (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hcd1 1))
    have hi2' : IntegrableOn (fun x => w0 x * gradVec (fun z => gradVec φ z 2) x 2)
        (boxSetND b3 L) volume :=
      hw0_lp.integrable_mul (memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 hcd2 2))
    rw [integral_add (hint_j 1) hi1'] at hibp1
    rw [integral_add (hint_j 2) hi2'] at hibp2
    have hterm1 : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) (Fin.succ 1) *
          gradVec φ x 1 =
        (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 * ∫ x in boxSetND b3 L, w0 x * φ x := by
      have hrew : ∫ x in boxSetND b3 L, w0 x * gradVec (fun z => gradVec φ z 1) x 1 =
          -((Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 * ∫ x in boxSetND b3 L, w0 x * φ x) := by
        have : (fun x => w0 x * gradVec (fun z => gradVec φ z 1) x 1) =
            fun x => -((Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2) * (w0 x * φ x) :=
          funext fun x => by rw [hgradφ11 x]; ring
        rw [this, integral_const_mul]; ring
      linarith
    have hterm2 : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) (Fin.succ 2) *
          gradVec φ x 2 =
        (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 * ∫ x in boxSetND b3 L, w0 x * φ x := by
      have hrew : ∫ x in boxSetND b3 L, w0 x * gradVec (fun z => gradVec φ z 2) x 2 =
          -((Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 * ∫ x in boxSetND b3 L, w0 x * φ x) := by
        have : (fun x => w0 x * gradVec (fun z => gradVec φ z 2) x 2) =
            fun x => -((Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2) * (w0 x * φ x) :=
          funext fun x => by rw [hgradφ22 x]; ring
        rw [this, integral_const_mul]; ring
      linarith
    have hψ'_0 : ∀ t, t ≤ R₀ → deriv ψ t = 0 := fun t ht => by
      by_cases hlt : t < R₀
      · have hev : ψ =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => hψ0 s (Or.inl hs.le)
        rw [hev.deriv_eq]; simp
      · have hteq : t = R₀ := le_antisymm ht (not_lt.mp hlt)
        rw [hteq]
        have hcont_d : Continuous (deriv ψ) := hψ.continuous_deriv (by norm_num)
        let seq : ℕ → ℝ := fun n => R₀ - 1 / ((n : ℝ) + 1)
        have hseq : Tendsto seq atTop (𝓝 R₀) := by
          simpa [seq, sub_zero] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h0n : ∀ n, deriv ψ (seq n) = 0 := fun n => by
          have hlt' : seq n < R₀ := by
            dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          have hev : ψ =ᶠ[𝓝 (seq n)] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt') fun s hs => hψ0 s (Or.inl hs.le)
          rw [hev.deriv_eq]; simp
        exact tendsto_nhds_unique (hcont_d.continuousAt.tendsto.comp hseq)
          (tendsto_const_nhds.congr fun n => (h0n n).symm)
    have hterm0 : ∫ x in boxSetND b3 L, w1 x * gradVec φ x 0 =
        ∫ t in R₀..(L / 2), d t * deriv ψ t := by
      have hrew : ∫ x in boxSetND b3 L, w1 x * gradVec φ x 0 =
          ∫ x in boxSetND b3 L, w1 x * (deriv ψ (x 0) * sineMode1D L n₁ (x 1) *
            sineMode1D L n₂ (x 2)) :=
        setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x _ => by rw [hgradφ0 x]
      rw [hrew]
      exact transverseProj_fubini_pair hR₀_lo hR₀_hi hw1_lp n₁ n₂
        (hψ.continuous_deriv (by norm_num)) hψ'_0
    have hterm_c : ∫ x in boxSetND b3 L, w0 x * φ x = ∫ t in R₀..(L / 2), c t * ψ t :=
      transverseProj_fubini_pair hR₀_lo hR₀_hi hw0_lp n₁ n₂ hψ.continuous
        (fun t ht => hψ0 t (Or.inl ht))
    rw [hbilin_sum, hterm0, hterm1, hterm2, hterm_c] at h0
    have hsum_eq : (∫ t in R₀..(L / 2), d t * deriv ψ t) +
        μ ^ 2 * (∫ t in R₀..(L / 2), c t * ψ t) = 0 := by
      have hμ2 : μ ^ 2 = (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 +
          (Real.pi * ((n₂ : ℝ) + 1) / L) ^ 2 := slabModeEig_sq n₁ n₂
      rw [hμ2]; linarith
    have hd_ii : IntervalIntegrable (fun t => d t * deriv ψ t) volume R₀ (L / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀_hi.le]
      have hd_ioc := hd_int.congr_set_ae Ioo_ae_eq_Ioc.symm
      have hcd' := hψ.continuous_deriv (by norm_num)
      obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd'.continuousOn
      refine (hd_ioc.norm.const_mul (max M' 0)).mono'
        (hd_ioc.aestronglyMeasurable.mul hcd'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        ((hM' t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
    have hc_ii : IntervalIntegrable (fun t => μ ^ 2 * c t * ψ t) volume R₀ (L / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀_hi.le]
      have hc_ioc := hc_int.congr_set_ae Ioo_ae_eq_Ioc.symm
      obtain ⟨M', hM'⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuous.continuousOn
      refine (hc_ioc.norm.const_mul (μ ^ 2 * max M' 0)).mono'
        (((hc_ioc.aestronglyMeasurable.const_mul (μ ^ 2))).mul
          hψ.continuous.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg μ)]
      have hbd := (hM' t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left M' 0)
      calc μ ^ 2 * ‖c t‖ * ‖ψ t‖
          ≤ μ ^ 2 * ‖c t‖ * max M' 0 := mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = μ ^ 2 * max M' 0 * ‖c t‖ := by ring
    rw [intervalIntegral.integral_add hd_ii hc_ii]
    have hconst : ∫ t in R₀..(L / 2), μ ^ 2 * c t * ψ t =
        μ ^ 2 * ∫ t in R₀..(L / 2), c t * ψ t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ => by ring
    rw [hconst]; exact hsum_eq
  -- Combine `(A)` and `(B)` on `e^{s t} (d - s c)` for `s = ±μ`!
  have hf_int : ∀ (s : ℝ), IntegrableOn (fun t => Real.exp (s * t) * (d t - s * c t))
      (Set.Ioo R₀ (L / 2)) volume := fun s => by
    have he_c : Continuous (fun t : ℝ => Real.exp (s * t)) := by fun_prop
    obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn he_c.continuousOn
    have hcomb : IntegrableOn (fun t => d t - s * c t) (Set.Ioo R₀ (L / 2)) volume :=
      hd_int.sub (hc_int.const_mul s)
    refine (hcomb.norm.const_mul (max Me 0)).mono'
      (he_c.aestronglyMeasurable.mul hcomb.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      ((hMe t (Set.Ioo_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
  have hf_orth : ∀ (s : ℝ), s ^ 2 = μ ^ 2 →
      ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → (∀ t, t ≤ R₀ ∨ L / 2 ≤ t → φ t = 0) →
      ∫ t in R₀..(L / 2), (Real.exp (s * t) * (d t - s * c t)) * deriv φ t = 0 :=
    fun s hs2 φ hφ hφ0 => by
      let ψ : ℝ → ℝ := fun t => Real.exp (s * t) * φ t
      have hψ_cd : ContDiff ℝ 2 ψ :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hφ
      have hψ0 : ∀ t, t ≤ R₀ ∨ L / 2 ≤ t → ψ t = 0 := fun t ht => by
        dsimp only [ψ]; rw [hφ0 t ht, mul_zero]
      have hψ_deriv : ∀ t : ℝ, deriv ψ t = Real.exp (s * t) * (deriv φ t + s * φ t) := fun t => by
        have he : HasDerivAt (fun u : ℝ => Real.exp (s * u)) (Real.exp (s * t) * s) t := by
          have hl : HasDerivAt (fun u : ℝ => s * u) s t := by
            simpa [mul_one] using (hasDerivAt_id t).const_mul s
          exact hl.exp
        have hφd : HasDerivAt φ (deriv φ t) t := (hφ.differentiable (by norm_num) t).hasDerivAt
        exact ((he.mul hφd).congr_deriv (by ring)).deriv
      have hA := hIdA ψ hψ_cd (fun t ht => hψ0 t (Or.inl ht))
      have hB := hIdB ψ hψ_cd hψ0
      have hc_ioc := hc_int.congr_set_ae Ioo_ae_eq_Ioc.symm
      have hd_ioc := hd_int.congr_set_ae Ioo_ae_eq_Ioc.symm
      obtain ⟨M1, hM1⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
      have hcd' := hψ_cd.continuous_deriv (by norm_num)
      obtain ⟨M2, hM2⟩ := isCompact_Icc.exists_bound_of_continuousOn hcd'.continuousOn
      have hiA : IntervalIntegrable (fun t => d t * ψ t + c t * deriv ψ t) volume R₀ (L / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀_hi.le]
        refine ((hd_ioc.norm.const_mul (max M1 0)).mono'
          (hd_ioc.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable) ?_).add
          ((hc_ioc.norm.const_mul (max M2 0)).mono'
            (hc_ioc.aestronglyMeasurable.mul hcd'.aestronglyMeasurable) ?_)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          dsimp only [Pi.mul_apply]
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hM1 t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hM2 t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
      have hiB : IntervalIntegrable (fun t => d t * deriv ψ t + μ ^ 2 * c t * ψ t) volume
          R₀ (L / 2) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR₀_hi.le]
        refine ((hd_ioc.norm.const_mul (max M2 0)).mono'
          (hd_ioc.aestronglyMeasurable.mul hcd'.aestronglyMeasurable) ?_).add
          ((hc_ioc.norm.const_mul (μ ^ 2 * max M1 0)).mono'
            ((hc_ioc.aestronglyMeasurable.const_mul (μ ^ 2)).mul
              hψ_cd.continuous.aestronglyMeasurable) ?_)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          dsimp only [Pi.mul_apply]
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right
            ((hM2 t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) (norm_nonneg _)
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg μ)]
          have hb := (hM1 t (Set.Ioc_subset_Icc_self ht)).trans (le_max_left M1 0)
          calc μ ^ 2 * ‖c t‖ * ‖ψ t‖ ≤ μ ^ 2 * ‖c t‖ * max M1 0 :=
                mul_le_mul_of_nonneg_left hb (by positivity)
            _ = μ ^ 2 * max M1 0 * ‖c t‖ := by ring
      have hcomb : ∫ t in R₀..(L / 2),
          ((d t * deriv ψ t + μ ^ 2 * c t * ψ t) - s * (d t * ψ t + c t * deriv ψ t)) = 0 := by
        rw [intervalIntegral.integral_sub hiB (hiA.const_mul s),
          intervalIntegral.integral_const_mul, hA, hB]; ring
      have hpt : ∀ t, (d t * deriv ψ t + μ ^ 2 * c t * ψ t) -
          s * (d t * ψ t + c t * deriv ψ t) =
          Real.exp (s * t) * (d t - s * c t) * deriv φ t := fun t => by
        rw [hψ_deriv t]; dsimp only [ψ]; rw [← hs2]; ring
      simp_rw [hpt] at hcomb
      exact hcomb
  obtain ⟨α, hα_ae⟩ := ae_eq_const_of_integral_mul_deriv_eq_zero hR₀_hi (hf_int μ)
    (hf_orth μ rfl)
  obtain ⟨β, hβ_ae⟩ := ae_eq_const_of_integral_mul_deriv_eq_zero hR₀_hi
    (hf_int (-μ)) (hf_orth (-μ) (by ring))
  -- Solve for `c` and `d` a.e. on `(R₀, L/2)`.
  have hcd_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (L / 2))),
      c t = (β * Real.exp (μ * t) - α * Real.exp (-μ * t)) / (2 * μ) ∧
      d t = (β * Real.exp (μ * t) + α * Real.exp (-μ * t)) / 2 := by
    filter_upwards [hα_ae, hβ_ae] with t h1 h2
    have h1' : d t - μ * c t = α * Real.exp (-μ * t) := by
      have hm := congrArg (fun z => Real.exp (-μ * t) * z) h1
      rw [← mul_assoc, ← Real.exp_add, show -μ * t + μ * t = 0 by ring, Real.exp_zero,
        one_mul] at hm
      linarith
    have h2' : d t + μ * c t = β * Real.exp (μ * t) := by
      have hm := congrArg (fun z => Real.exp (μ * t) * z) h2
      rw [← mul_assoc, ← Real.exp_add, show μ * t + -μ * t = 0 by ring, Real.exp_zero,
        one_mul] at hm
      linarith
    constructor
    · rw [eq_div_iff (by positivity : (2 : ℝ) * μ ≠ 0)]; linarith
    · linarith
  -- Use `IdA` with `χ(R₀) = 0, χ(L/2) = 1` to kill the `cosh` boundary value `c₀(L/2) = 0`!
  let χ : ℝ → ℝ := fun t => smoothStep1D ((t - R₁) / ((L / 2 - R₀) / 4))
  have hχ_cd : ContDiff ℝ 2 χ :=
    contDiff_smoothStep1D.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ_zero : ∀ t, t ≤ R₀ → χ t = 0 := fun t ht =>
    smoothStep1D_eq_zero_of_le ((div_le_iff₀ (by positivity)).mpr (by dsimp only [R₁]; linarith))
  have hχ_one : χ (L / 2) = 1 :=
    smoothStep1D_eq_one_of_ge ((le_div_iff₀ (by positivity)).mpr (by dsimp only [R₁]; linarith))
  have hIdA_χ := hIdA χ hχ_cd hχ_zero
  let c₀ : ℝ → ℝ := fun t => (β * Real.exp (μ * t) - α * Real.exp (-μ * t)) / (2 * μ)
  let d₀ : ℝ → ℝ := fun t => (β * Real.exp (μ * t) + α * Real.exp (-μ * t)) / 2
  have hcongr_χ : ∫ t in R₀..(L / 2), (d t * χ t + c t * deriv χ t) =
      ∫ t in R₀..(L / 2), (d₀ t * χ t + c₀ t * deriv χ t) := by
    rw [intervalIntegral.integral_of_le hR₀_hi.le, intervalIntegral.integral_of_le hR₀_hi.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [hcd_ae] with t ⟨hc_t, hd_t⟩
    rw [hc_t, hd_t]
  have hftc_χ : ∫ t in R₀..(L / 2), (d₀ t * χ t + c₀ t * deriv χ t) = c₀ (L / 2) := by
    have hder : ∀ t ∈ Set.uIcc R₀ (L / 2),
        HasDerivAt (fun u => c₀ u * χ u) (d₀ t * χ t + c₀ t * deriv χ t) t := fun t _ => by
      have hc0d : HasDerivAt c₀ (d₀ t) t := by
        have he1 : HasDerivAt (fun u => β * Real.exp (μ * u)) (β * (Real.exp (μ * t) * μ)) t :=
          ((hasDerivAt_id t).const_mul μ |>.congr_deriv (by ring)).exp.const_mul β
        have he2 : HasDerivAt (fun u => α * Real.exp (-μ * u))
            (α * (Real.exp (-μ * t) * (-μ))) t :=
          ((hasDerivAt_id t).const_mul (-μ) |>.congr_deriv (by ring)).exp.const_mul α
        refine ((he1.sub he2).div_const (2 * μ)).congr_deriv ?_
        dsimp only [d₀]; field_simp [hμ.ne']; ring
      have hχd : HasDerivAt χ (deriv χ t) t := (hχ_cd.differentiable (by norm_num) t).hasDerivAt
      exact hc0d.mul hχd
    have hcont : Continuous (fun t => d₀ t * χ t + c₀ t * deriv χ t) :=
      ((by dsimp only [d₀]; fun_prop : Continuous d₀).mul hχ_cd.continuous).add
        ((by dsimp only [c₀]; fun_prop : Continuous c₀).mul
          (hχ_cd.continuous_deriv (by norm_num)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable _ _),
      hχ_one, hχ_zero R₀ le_rfl]; ring
  have hc0_zero : c₀ (L / 2) = 0 := by linarith [hIdA_χ, hcongr_χ, hftc_χ]
  have hαβ : α * Real.exp (-μ * (L / 2)) = β * Real.exp (μ * (L / 2)) := by
    dsimp only [c₀] at hc0_zero
    have := (div_eq_zero_iff.mp hc0_zero).resolve_right (by positivity)
    linarith
  let a_val : ℝ := -β * Real.exp (μ * (L / 2)) / μ
  refine ⟨a_val, ?_⟩
  filter_upwards [hcd_ae] with t ⟨hc_t, hd_t⟩
  have hβe : β * Real.exp (μ * t) = -μ * a_val * Real.exp (-μ * (L / 2 - t)) := by
    have hexp : Real.exp (μ * (L / 2)) * Real.exp (-μ * (L / 2 - t)) = Real.exp (μ * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hma : -μ * a_val = β * Real.exp (μ * (L / 2)) := by
      dsimp only [a_val]; field_simp [hμ.ne']
    rw [hma, mul_assoc, hexp]
  have hαe : α * Real.exp (-μ * t) = -μ * a_val * Real.exp (μ * (L / 2 - t)) := by
    have hα_eq : α = β * Real.exp (μ * (L / 2)) * Real.exp (μ * (L / 2)) := by
      have hm := congrArg (fun z => z * Real.exp (μ * (L / 2))) hαβ
      rw [mul_assoc, ← Real.exp_add, show -μ * (L / 2) + μ * (L / 2) = 0 by ring,
        Real.exp_zero, mul_one] at hm
      exact hm
    have hexp : Real.exp (μ * (L / 2)) * Real.exp (-μ * t) = Real.exp (μ * (L / 2 - t)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hma : -μ * a_val = β * Real.exp (μ * (L / 2)) := by
      dsimp only [a_val]; field_simp [hμ.ne']
    rw [hα_eq, mul_assoc, hexp, hma]
  constructor
  · change c t = a_val * Real.sinh (μ * (L / 2 - t))
    rw [hc_t, hβe, hαe, Real.sinh_eq]
    have hne : Real.exp (-(μ * (L / 2 - t))) = Real.exp (-μ * (L / 2 - t)) := by
      congr 1; ring
    rw [hne]; field_simp [hμ.ne']; ring
  · change d t = -μ * a_val * Real.cosh (μ * (L / 2 - t))
    rw [hd_t, hβe, hαe, Real.cosh_eq]
    have hne : Real.exp (-(μ * (L / 2 - t))) = Real.exp (-μ * (L / 2 - t)) := by
      congr 1; ring
    rw [hne]; ring

private lemma slab_mode_exp_decay {L R₀ : ℝ} (hL : 0 < L) (hR₀_lo : -L / 2 ≤ R₀)
    (hR₀_hi : R₀ < L / 2) {w : H1Box3 L} {A : ℕ → ℕ → ℝ}
    (hA_spec : ∀ n₁ n₂ : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (L / 2))),
      transverseProj L (fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) n₁ n₂ t =
        A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t))) :
    let δ : ℝ := L / 2 - R₀
    let y₀ : ℝ := (3 / 4) * (Real.pi / L) * δ
    let κ₀ : ℝ := (1 - Real.exp (-2 * y₀)) / 2
    let C_A : ℝ := (2 / L) * (L / (Real.sqrt (δ / 4) * κ₀)) * ‖h1ValLp L w‖
    0 ≤ C_A ∧ ∀ n₁ n₂ : ℕ,
      |A n₁ n₂| ≤ C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ) := by
  intro δ y₀ κ₀ C_A
  let w0 : R3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hy₀_pos : 0 < y₀ := by dsimp only [y₀]; positivity
  have hκ₀_pos : 0 < κ₀ := by
    dsimp only [κ₀]
    have : Real.exp (-2 * y₀) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have hCA_nn : 0 ≤ C_A := by dsimp only [C_A]; positivity
  have hw0_lp : MemLp w0 2 (μBox3 L) := by
    refine (Lp.memLp (h1ValLp L w)).ae_eq ?_
    filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
    change (valProjCLM.compLp w.1) x = _; rw [hx]; rfl
  have hw0_int : IntegrableOn w0 (boxSetND b3 L) volume := hw0_lp.integrable one_le_two
  have hw0_sq_int : IntegrableOn (fun x => (w0 x) ^ 2) (boxSetND b3 L) volume :=
    hw0_lp.integrable_sq
  have hw0_sq : ∫ x in boxSetND b3 L, (w0 x) ^ 2 = ‖h1ValLp L w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
    change (w0 x) ^ 2 = inner ℝ ((valProjCLM.compLp w.1) x) ((valProjCLM.compLp w.1) x)
    rw [hx]; simp [valProjCLM, w0, sq]
  let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
  have hK2_vol : (volume (K ×ˢ K)).toReal = L ^ 2 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc,
      show L / 2 - -L / 2 = L by ring, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le]
    ring
  have hslice_sq : ∀ᵐ t ∂(volume.restrict K),
      IntegrableOn (fun y : ℝ × ℝ => (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2)
        (K ×ˢ K) volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ × ℝ => (w0 (eSlab3 p)) ^ 2)
        ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
      rw [prod_restrict_eSlab3 K]
      have := (measurePreserving_eSlab3.integrableOn_comp_preimage
        eSlab3.measurableEmbedding).mpr hw0_sq_int
      rwa [preimage_eSlab3_boxSetND L] at this
    exact hcomp.prod_right_ae
  have hslice_w0 : ∀ᵐ t ∂(volume.restrict K),
      IntegrableOn (fun y : ℝ × ℝ => w0 (WithLp.toLp 2 ![t, y.1, y.2]))
        (K ×ˢ K) volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ × ℝ => w0 (eSlab3 p))
        ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
      rw [prod_restrict_eSlab3 K]
      have := (measurePreserving_eSlab3.integrableOn_comp_preimage
        eSlab3.measurableEmbedding).mpr hw0_int
      rwa [preimage_eSlab3_boxSetND L] at this
    exact hcomp.prod_right_ae
  have hint_rhs : IntegrableOn
      (fun t => (2 / L) ^ 2 * L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2)
      K volume := by
    have hcomp : Integrable (fun p : ℝ × ℝ × ℝ => (w0 (eSlab3 p)) ^ 2)
        ((volume.restrict K).prod (volume.restrict (K ×ˢ K))) := by
      rw [prod_restrict_eSlab3 K]
      have := (measurePreserving_eSlab3.integrableOn_comp_preimage
        eSlab3.measurableEmbedding).mpr hw0_sq_int
      rwa [preimage_eSlab3_boxSetND L] at this
    exact hcomp.integral_prod_left.const_mul _
  refine ⟨hCA_nn, fun n₁ n₂ => ?_⟩
  set μ := slabModeEig L n₁ n₂
  have hμ_ge : Real.pi / L ≤ μ := by
    have h1 : (Real.pi / L) ^ 2 ≤ μ ^ 2 := by
      rw [slabModeEig_sq]
      have hge1 : (1 : ℝ) ≤ (n₁ : ℝ) + 1 := by linarith
      have : (Real.pi / L) ^ 2 ≤ (Real.pi * ((n₁ : ℝ) + 1) / L) ^ 2 := by
        gcongr; nlinarith [Real.pi_pos]
      linarith [sq_nonneg (Real.pi * ((n₂ : ℝ) + 1) / L)]
    nlinarith [slabModeEig_pos hL n₁ n₂, show (0 : ℝ) < Real.pi / L by positivity]
  have hpt_sq : ∀ᵐ t ∂(volume.restrict K),
      (transverseProj L w0 n₁ n₂ t) ^ 2 ≤
        (2 / L) ^ 2 * L ^ 2 *
          ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by
    filter_upwards [hslice_sq, hslice_w0] with t hst hsw
    have hfin2 : IsFiniteMeasure (volume.restrict (K ×ˢ K)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    have hw_mem2 : MemLp (fun y : ℝ × ℝ => |w0 (WithLp.toLp 2 ![t, y.1, y.2])|) 2
        (volume.restrict (K ×ˢ K)) := by
      have hm : MemLp (fun y : ℝ × ℝ => ‖w0 (WithLp.toLp 2 ![t, y.1, y.2])‖) 2
          (volume.restrict (K ×ˢ K)) := by
        rw [memLp_two_iff_integrable_sq hsw.aestronglyMeasurable.norm]
        have hst' : Integrable (fun y : ℝ × ℝ => (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2)
            (volume.restrict (K ×ˢ K)) := hst
        simpa [Real.norm_eq_abs, sq_abs] using hst'
      simpa [Real.norm_eq_abs] using hm
    have habs_le : |transverseProj L w0 n₁ n₂ t| ≤
        (2 / L) * ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
      unfold transverseProj
      calc |∫ y in K ×ˢ K, w0 (WithLp.toLp 2 ![t, y.1, y.2]) *
              sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2|
          ≤ ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2]) *
              sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2| := abs_integral_le_integral_abs
        _ ≤ ∫ y in K ×ˢ K, (2 / L) * |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
            have hpt_y : ∀ y : ℝ × ℝ,
                |w0 (WithLp.toLp 2 ![t, y.1, y.2]) * sineMode1D L n₁ y.1 *
                  sineMode1D L n₂ y.2| ≤ (2 / L) * |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
              intro y
              rw [abs_mul, abs_mul]
              have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
                Real.mul_self_sqrt (by positivity)
              calc |w0 (WithLp.toLp 2 ![t, y.1, y.2])| * |sineMode1D L n₁ y.1| *
                    |sineMode1D L n₂ y.2|
                  ≤ |w0 (WithLp.toLp 2 ![t, y.1, y.2])| * Real.sqrt (2 / L) *
                      Real.sqrt (2 / L) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left (abs_sineMode1D_le n₁ y.1)
                      (abs_nonneg _)) (abs_sineMode1D_le n₂ y.2) (abs_nonneg _) (by positivity)
                _ = (2 / L) * |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
                    rw [mul_assoc, hsq, mul_comm]
            have hmeas_y : AEStronglyMeasurable
                (fun y : ℝ × ℝ => w0 (WithLp.toLp 2 ![t, y.1, y.2]) *
                  sineMode1D L n₁ y.1 * sineMode1D L n₂ y.2) (volume.restrict (K ×ˢ K)) :=
              (hsw.aestronglyMeasurable.mul ((contDiff_sineMode1D L n₁).continuous.comp
                continuous_fst).aestronglyMeasurable).mul
                ((contDiff_sineMode1D L n₂).continuous.comp continuous_snd).aestronglyMeasurable
            refine integral_mono_ae
              (((hw_mem2.integrable one_le_two).const_mul (2 / L)).mono' hmeas_y.norm
                (Eventually.of_forall fun y => by
                  rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
                  exact hpt_y y))
              ((hw_mem2.integrable one_le_two).const_mul (2 / L))
              (Eventually.of_forall hpt_y)
        _ = (2 / L) * ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])| :=
            integral_const_mul _ _
    -- Cauchy–Schwarz on `L²(K ×ˢ K)` via `abs_real_inner_le_norm`!
    let uLp : Lp ℝ 2 (volume.restrict (K ×ˢ K)) := hw_mem2.toLp _
    let vLp : Lp ℝ 2 (volume.restrict (K ×ˢ K)) :=
      (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (K ×ˢ K))).toLp _
    have hcs_raw : |inner ℝ uLp vLp| ≤ ‖uLp‖ * ‖vLp‖ := abs_real_inner_le_norm uLp vLp
    have hu_in : inner ℝ uLp vLp = ∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])| := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_mem2.coeFn_toLp,
        (memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (K ×ˢ K))).coeFn_toLp] with y h1 h2
      change inner ℝ (uLp y) (vLp y) = _
      rw [h1, h2]; simp
    have hu_n2 : ‖uLp‖ ^ 2 = ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hw_mem2.coeFn_toLp] with y h1
      change inner ℝ (uLp y) (uLp y) = _
      rw [h1]; simp [sq]
    have hv_n2 : ‖vLp‖ ^ 2 = L ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
      have hae : (fun y : ℝ × ℝ => inner ℝ (vLp y) (vLp y)) =ᵐ[volume.restrict (K ×ˢ K)]
          fun _ => (1 : ℝ) := by
        filter_upwards
          [(memLp_const (1 : ℝ) (p := 2) (μ := volume.restrict (K ×ˢ K))).coeFn_toLp] with y h2
        rw [h2]; simp
      rw [integral_congr_ae hae, integral_const, Measure.real, Measure.restrict_apply_univ,
        hK2_vol, smul_eq_mul, mul_one]
    have hcs_sq : (∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])|) ^ 2 ≤
        L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by
      rw [hu_in] at hcs_raw
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs_raw 2
      rw [sq_abs, mul_pow, hu_n2, hv_n2] at hsq
      linarith
    have hsq1 := pow_le_pow_left₀ (abs_nonneg _) habs_le 2
    rw [sq_abs, mul_pow] at hsq1
    calc (transverseProj L w0 n₁ n₂ t) ^ 2
        ≤ (2 / L) ^ 2 * (∫ y in K ×ˢ K, |w0 (WithLp.toLp 2 ![t, y.1, y.2])|) ^ 2 := hsq1
      _ ≤ (2 / L) ^ 2 * (L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_sq (by positivity)
      _ = (2 / L) ^ 2 * L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 := by ring
  have hsub_K : Set.Ioo R₀ (R₀ + δ / 4) ⊆ K := fun t ht =>
    ⟨lt_of_le_of_lt hR₀_lo ht.1, by dsimp only [δ] at ht; linarith [ht.2]⟩
  have hint_lhs : IntegrableOn (fun t => (transverseProj L w0 n₁ n₂ t) ^ 2)
      (Set.Ioo R₀ (R₀ + δ / 4)) volume := by
    refine (hint_rhs.mono_set hsub_K).mono'
      (((transverseProj_integrableOn hw0_lp n₁ n₂).mono_set hsub_K).aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub_K le_rfl) hpt_sq] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact ht
  have hc_L2_bd : ∫ t in Set.Ioo R₀ (R₀ + δ / 4), (transverseProj L w0 n₁ n₂ t) ^ 2 ≤
      ((2 / L) * L * ‖h1ValLp L w‖) ^ 2 := by
    calc ∫ t in Set.Ioo R₀ (R₀ + δ / 4), (transverseProj L w0 n₁ n₂ t) ^ 2
        ≤ ∫ t in Set.Ioo R₀ (R₀ + δ / 4),
            (2 / L) ^ 2 * L ^ 2 * ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 :=
          integral_mono_ae hint_lhs (hint_rhs.mono_set hsub_K)
            (ae_mono (Measure.restrict_mono hsub_K le_rfl) hpt_sq)
      _ ≤ ∫ t in K, (2 / L) ^ 2 * L ^ 2 *
            ∫ y in K ×ˢ K, (w0 (WithLp.toLp 2 ![t, y.1, y.2])) ^ 2 :=
          setIntegral_mono_set hint_rhs (Eventually.of_forall fun _ =>
            mul_nonneg (by positivity)
              (setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc)
                fun _ _ => sq_nonneg _))
            (Eventually.of_forall hsub_K)
      _ = (2 / L) ^ 2 * L ^ 2 * ∫ x in boxSetND b3 L, (w0 x) ^ 2 := by
          rw [integral_const_mul, ← integral_boxSetND_fubini_x0 hw0_sq_int]
      _ = ((2 / L) * L * ‖h1ValLp L w‖) ^ 2 := by rw [hw0_sq]; ring
  have hsub_I : Set.Ioo R₀ (R₀ + δ / 4) ⊆ Set.Ioo R₀ (L / 2) := fun t ht =>
    ⟨ht.1, by dsimp only [δ] at ht; linarith [ht.2]⟩
  have hlb_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (R₀ + δ / 4))),
      (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤ (transverseProj L w0 n₁ n₂ t) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_I le_rfl) (hA_spec n₁ n₂)] with t ht hct
    rw [hct]
    have harg_ge : (3 / 4) * μ * δ ≤ μ * (L / 2 - t) := by
      have h1 : (3 / 4) * δ ≤ L / 2 - t := by dsimp only [δ] at ht ⊢; linarith [ht.2]
      nlinarith [slabModeEig_pos hL n₁ n₂]
    have hy_ge : y₀ ≤ μ * (L / 2 - t) := by
      have : y₀ ≤ (3 / 4) * μ * δ := by dsimp only [y₀]; nlinarith [hμ_ge, hδ]
      linarith
    have hsinh_ge : κ₀ * Real.exp ((3 / 4) * μ * δ) ≤ Real.sinh (μ * (L / 2 - t)) := by
      rw [Real.sinh_eq]
      have h1 : Real.exp (-2 * (μ * (L / 2 - t))) ≤ Real.exp (-2 * y₀) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : κ₀ * Real.exp (μ * (L / 2 - t)) ≤
          (Real.exp (μ * (L / 2 - t)) - Real.exp (-(μ * (L / 2 - t)))) / 2 := by
        dsimp only [κ₀]
        have hfact : Real.exp (-(μ * (L / 2 - t))) =
            Real.exp (-2 * (μ * (L / 2 - t))) * Real.exp (μ * (L / 2 - t)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hfact]
        nlinarith [Real.exp_pos (μ * (L / 2 - t))]
      have h3 : Real.exp ((3 / 4) * μ * δ) ≤ Real.exp (μ * (L / 2 - t)) :=
        Real.exp_le_exp.mpr harg_ge
      exact (mul_le_mul_of_nonneg_left h3 hκ₀_pos.le).trans h2
    have hsq_s := pow_le_pow_left₀ (by positivity) hsinh_ge 2
    calc (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2
        = (A n₁ n₂) ^ 2 * (κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 := by ring
      _ ≤ (A n₁ n₂) ^ 2 * (Real.sinh (μ * (L / 2 - t))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_s (sq_nonneg _)
      _ = (A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t))) ^ 2 := by
          dsimp only [μ]; ring
  have hfin_sub : IsFiniteMeasure (volume.restrict (Set.Ioo R₀ (R₀ + δ / 4))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hlb_int : (δ / 4) * (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤
      ∫ t in Set.Ioo R₀ (R₀ + δ / 4), (transverseProj L w0 n₁ n₂ t) ^ 2 := by
    have hconst := integral_mono_ae (integrable_const _) hint_lhs hlb_pt
    rw [integral_const, Measure.real, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo,
      show R₀ + δ / 4 - R₀ = δ / 4 by ring, ENNReal.toReal_ofReal (by positivity)] at hconst
    exact hconst
  have hcomb := hlb_int.trans hc_L2_bd
  have hsq_A : (|A n₁ n₂| * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤ C_A ^ 2 := by
    have hpos_f : 0 < (δ / 4) * κ₀ ^ 2 := by positivity
    have hmul : ((δ / 4) * κ₀ ^ 2) * (|A n₁ n₂| * Real.exp ((3 / 4) * μ * δ)) ^ 2 ≤
        ((δ / 4) * κ₀ ^ 2) * C_A ^ 2 := by
      have hl : ((δ / 4) * κ₀ ^ 2) * (|A n₁ n₂| * Real.exp ((3 / 4) * μ * δ)) ^ 2 =
          (δ / 4) * (A n₁ n₂ * κ₀ * Real.exp ((3 / 4) * μ * δ)) ^ 2 := by
        rw [mul_pow, sq_abs]; ring
      have hr' : ((δ / 4) * κ₀ ^ 2) * C_A ^ 2 = ((2 / L) * L * ‖h1ValLp L w‖) ^ 2 := by
        dsimp only [C_A]
        have hsqd : (Real.sqrt (δ / 4)) ^ 2 = δ / 4 := Real.sq_sqrt (by positivity)
        have hne_s : Real.sqrt (δ / 4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hne_s, hκ₀_pos.ne']
        rw [hsqd]; ring
      linarith
    nlinarith
  have hlin_A : |A n₁ n₂| * Real.exp ((3 / 4) * μ * δ) ≤ C_A := by
    nlinarith [abs_nonneg (A n₁ n₂), Real.exp_pos ((3 / 4) * μ * δ)]
  calc |A n₁ n₂|
      = |A n₁ n₂| * Real.exp ((3 / 4) * μ * δ) * Real.exp (-(3 / 4) * μ * δ) := by
        rw [mul_assoc, ← Real.exp_add, show (3 / 4) * μ * δ + -(3 / 4) * μ * δ = 0 by ring,
          Real.exp_zero, mul_one]
    _ ≤ C_A * Real.exp (-(3 / 4) * μ * δ) :=
        mul_le_mul_of_nonneg_right hlin_A (Real.exp_pos _).le

/-- **Harmonic Front-Slab Series Representation (`AH65` Core Engine):**
for ANY `w ∈ H¹₀(Q_L)` weakly harmonic on the front slab `S₀ = {x ∈ Q_L | R₀ < x 0}`
(`-L/2 ≤ R₀ < L/2`), there exist coefficients `A : ℕ → ℕ → ℝ` and `C_A ≥ 0` such that:
1. Exponential decay `|A n₁ n₂| ≤ C_A exp(-(3/4) μ_{n₁,n₂} (L/2 - R₀))`;
2. Exact 1D transverse mode formulas `c_{n₁,n₂}(t) = A_{n₁,n₂} sinh(μ(L/2 - t))` and
   `d_{n₁,n₂}(t) = -μ A_{n₁,n₂} cosh(μ(L/2 - t))` a.e. on `(R₀, L/2)`;
3. Pointwise a.e. uniformly convergent 2D sine series for `w` on the inner sub-slab
   `S₁ = {x ∈ Q_L | (R₀ + L/2)/2 < x 0}`;
4. If `∀ n₁ n₂, A n₁ n₂ = 0`, then `w = 0` a.e. on the ENTIRE front slab `S₀`. -/
theorem slab_harmonic_front_series_rep {L R₀ : ℝ} (hL : 0 < L) (hR₀_lo : -L / 2 ≤ R₀)
    (hR₀_hi : R₀ < L / 2) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    let w0 : R3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 0
    let w1 : R3 → ℝ := fun x => (w.1 x : EuclideanSpace ℝ (Fin 4)) 1
    let R₁ : ℝ := (R₀ + L / 2) / 2
    let S₀ : Set R3 := boxSetND b3 L ∩ {x : R3 | R₀ < x 0}
    let S₁ : Set R3 := boxSetND b3 L ∩ {x : R3 | R₁ < x 0}
    ∃ (A : ℕ → ℕ → ℝ) (C_A : ℝ), 0 ≤ C_A ∧
      (∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤
        C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * (L / 2 - R₀))) ∧
      (∀ n₁ n₂ : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (L / 2))),
        transverseProj L w0 n₁ n₂ t = A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t)) ∧
        transverseProj L w1 n₁ n₂ t =
          -slabModeEig L n₁ n₂ * A n₁ n₂ * Real.cosh (slabModeEig L n₁ n₂ * (L / 2 - t))) ∧
      (∀ᵐ x ∂(volume.restrict S₁),
        w0 x = ∑' n₁ : ℕ, (∑' n₂ : ℕ,
            A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
              sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1)) ∧
      ((∀ n₁ n₂ : ℕ, A n₁ n₂ = 0) → ∀ᵐ x ∂(volume.restrict S₀), w0 x = 0) := by
  intro w0 w1 R₁ S₀ S₁
  have hδ : 0 < L / 2 - R₀ := by linarith
  have hw0_lp : MemLp w0 2 (μBox3 L) := by
    refine (Lp.memLp (h1ValLp L w)).ae_eq ?_
    filter_upwards [valProjCLM.coeFn_compLp w.1] with x hx
    change (valProjCLM.compLp w.1) x = _; rw [hx]; rfl
  have hmode : ∀ n₁ n₂ : ℕ, ∃ a_val : ℝ,
      ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (L / 2))),
        transverseProj L w0 n₁ n₂ t = a_val * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t)) ∧
        transverseProj L w1 n₁ n₂ t =
          -slabModeEig L n₁ n₂ * a_val * Real.cosh (slabModeEig L n₁ n₂ * (L / 2 - t)) :=
    fun n₁ n₂ => slab_mode_ode_rep hL hR₀_lo hR₀_hi hw hharm n₁ n₂
  let A : ℕ → ℕ → ℝ := fun n₁ n₂ => (hmode n₁ n₂).choose
  have hA_spec : ∀ n₁ n₂ : ℕ, ∀ᵐ t ∂(volume.restrict (Set.Ioo R₀ (L / 2))),
      transverseProj L w0 n₁ n₂ t = A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t)) ∧
      transverseProj L w1 n₁ n₂ t =
        -slabModeEig L n₁ n₂ * A n₁ n₂ * Real.cosh (slabModeEig L n₁ n₂ * (L / 2 - t)) :=
    fun n₁ n₂ => (hmode n₁ n₂).choose_spec
  let δ : ℝ := L / 2 - R₀
  let y₀ : ℝ := (3 / 4) * (Real.pi / L) * δ
  let κ₀ : ℝ := (1 - Real.exp (-2 * y₀)) / 2
  let C_A : ℝ := (2 / L) * (L / (Real.sqrt (δ / 4) * κ₀)) * ‖h1ValLp L w‖
  obtain ⟨hCA_nn, hA_decay⟩ := slab_mode_exp_decay hL hR₀_lo hR₀_hi
    (fun n₁ n₂ => (hA_spec n₁ n₂).mono fun _ ht => ht.1)
  -- Step 3: On `S₁`, the 2D sine series `ser0` converges uniformly and matches `w0`.
  let ser0 : R3 → ℝ := fun x =>
    ∑' n₁ : ℕ, (∑' n₂ : ℕ, A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
      sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1)
  have hS₁_meas : MeasurableSet S₁ :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  have hS₀_meas : MeasurableSet S₀ :=
    (measurableSet_boxSetND b3 L).inter
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
  let α_s : ℝ := (1 / 4) * δ * Real.pi / (L * Real.sqrt 2)
  have hαs_pos : 0 < α_s := by dsimp only [α_s]; positivity
  have hser_bound : ∀ n₁ n₂ : ℕ,
      Real.exp (-(1 / 4) * slabModeEig L n₁ n₂ * δ) ≤
        Real.exp (-α_s * ((n₁ : ℝ) + 1)) * Real.exp (-α_s * ((n₂ : ℝ) + 1)) := fun n₁ n₂ => by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hge := slabModeEig_ge_sum hL n₁ n₂
    have hmul : (1 / 4) * ((Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) /
        Real.sqrt 2) * δ ≤ (1 / 4) * slabModeEig L n₁ n₂ * δ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 1 / 4)) hδ.le
    have hid : (1 / 4) * ((Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) /
        Real.sqrt 2) * δ = α_s * ((n₁ : ℝ) + 1) + α_s * ((n₂ : ℝ) + 1) := by
      dsimp only [α_s]; ring
    linarith
  have hterm_bd_S1 : ∀ (n₁ n₂ : ℕ) {t : ℝ}, R₁ ≤ t → t ≤ L / 2 →
      |A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t))| ≤
        C_A * Real.exp (-(1 / 4) * slabModeEig L n₁ n₂ * δ) := fun n₁ n₂ t ht1 ht2 => by
    set μ := slabModeEig L n₁ n₂
    have hdt : 0 ≤ L / 2 - t ∧ L / 2 - t ≤ δ / 2 :=
      ⟨by linarith, by dsimp only [R₁, δ] at ht1 ⊢; linarith⟩
    have hsinh_le : |Real.sinh (μ * (L / 2 - t))| ≤ Real.exp ((1 / 2) * μ * δ) := by
      rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr
        (mul_nonneg (slabModeEig_pos hL n₁ n₂).le hdt.1)), Real.sinh_eq]
      have h1 : Real.exp (μ * (L / 2 - t)) ≤ Real.exp ((1 / 2) * μ * δ) :=
        Real.exp_le_exp.mpr (by nlinarith [slabModeEig_pos hL n₁ n₂])
      linarith [Real.exp_pos (-(μ * (L / 2 - t))), Real.exp_pos ((1 / 2) * μ * δ)]
    have hexp_comb : Real.exp (-(3 / 4) * μ * δ) * Real.exp ((1 / 2) * μ * δ) =
        Real.exp (-(1 / 4) * μ * δ) := by rw [← Real.exp_add]; congr 1; ring
    rw [abs_mul]
    calc |A n₁ n₂| * |Real.sinh (μ * (L / 2 - t))|
        ≤ (C_A * Real.exp (-(3 / 4) * μ * δ)) * Real.exp ((1 / 2) * μ * δ) :=
          mul_le_mul (hA_decay n₁ n₂) hsinh_le (abs_nonneg _) (by positivity)
      _ = C_A * Real.exp (-(1 / 4) * μ * δ) := by rw [mul_assoc, hexp_comb]
  have hsum_0 : Summable (fun p : ℕ × ℕ =>
      (C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
        Real.exp (-α_s * ((p.2 : ℝ) + 1)))) :=
    ((summable_exp_neg_nat_succ hαs_pos).mul_of_nonneg (summable_exp_neg_nat_succ hαs_pos)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
  let term0_S1 : ℕ × ℕ → R3 → ℝ := fun p x =>
    S₁.indicator (fun y => A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - y 0)) *
      sineMode1D L p.1 (y 1) * sineMode1D L p.2 (y 2)) x
  have hx0_of_S1 : ∀ {x : R3}, x ∈ S₁ → R₁ ≤ x 0 ∧ x 0 ≤ L / 2 := fun {x} hx => by
    have h0 := hx.1 0
    rw [show ⟪b3 0, x⟫ = x 0 by simp [b3, EuclideanSpace.inner_single_left]] at h0
    exact ⟨hx.2.le, h0.2⟩
  have hterm0_bd : ∀ p x, ‖term0_S1 p x‖ ≤
      (C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
        Real.exp (-α_s * ((p.2 : ℝ) + 1))) := fun p x => by
    dsimp only [term0_S1]
    by_cases hx : x ∈ S₁
    · rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_mul, abs_mul]
      have hx0 := hx0_of_S1 hx
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (by positivity)
      calc |A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| *
            |sineMode1D L p.1 (x 1)| * |sineMode1D L p.2 (x 2)|
          ≤ (C_A * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ)) *
              Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul (hterm_bd_S1 p.1 p.2 hx0.1 hx0.2)
              (abs_sineMode1D_le p.1 (x 1)) (abs_nonneg _) (by positivity))
              (abs_sineMode1D_le p.2 (x 2)) (abs_nonneg _) (by positivity)
        _ = C_A * (2 / L) * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) := by
            rw [mul_assoc, mul_assoc, hsq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hser_bound p.1 p.2) (by positivity)
    · rw [Set.indicator_of_notMem hx, norm_zero]; positivity
  have hser0_ind : S₁.indicator ser0 = fun x => ∑' p : ℕ × ℕ, term0_S1 p x := by
    funext x
    by_cases hx : x ∈ S₁
    · rw [Set.indicator_of_mem hx]
      have hsumm : Summable (fun p : ℕ × ℕ => term0_S1 p x) :=
        Summable.of_norm_bounded hsum_0 fun p => hterm0_bd p x
      rw [hsumm.tsum_prod]
      dsimp only [ser0]
      refine tsum_congr fun n₁ => ?_
      rw [← tsum_mul_right]
      refine tsum_congr fun n₂ => ?_
      dsimp only [term0_S1]; rw [Set.indicator_of_mem hx]; ring
    · rw [Set.indicator_of_notMem hx]
      symm
      rw [show (fun p : ℕ × ℕ => term0_S1 p x) = fun _ => (0 : ℝ) from
        funext fun p => Set.indicator_of_notMem hx _, tsum_zero]
  have hser0_mem : MemLp (S₁.indicator ser0) 2 (μBox3 L) := by
    rw [hser0_ind]
    have hmeas : Measurable (fun x => ∑' p : ℕ × ℕ, term0_S1 p x) :=
      Measurable.tsum fun p =>
        (((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul
          (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)))).mul
          ((contDiff_sineMode1D L p.1).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
          ((contDiff_sineMode1D L p.2).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).measurable.indicator hS₁_meas
    refine MemLp.of_bound hmeas.aestronglyMeasurable
      (∑' p : ℕ × ℕ, (C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
        Real.exp (-α_s * ((p.2 : ℝ) + 1)))) (Eventually.of_forall fun x => ?_)
    have hsm := Summable.of_norm_bounded hsum_0 fun p => hterm0_bd p x
    exact (norm_tsum_le_tsum_norm hsm.norm).trans
      (Summable.tsum_le_tsum (fun p => hterm0_bd p x) hsm.norm hsum_0)
  have hint_S1_mode : ∀ (u : R3 → ℝ), MemLp u 2 (μBox3 L) → ∀ m : Fin 3 → ℕ,
      ∫ x in S₁, u x * sineMode3D L m x =
        ∫ t in Set.Ioo R₁ (L / 2), transverseProj L u (m 1) (m 2) t * sineMode1D L (m 0) t := by
    intro u hu m
    have hmem_ind : IntegrableOn (S₁.indicator (fun x => u x * sineMode3D L m x))
        (boxSetND b3 L) volume :=
      (hu.integrable_mul (memLp_two_μBox3_of_continuous L
        (contDiff_sineMode3D L m).continuous)).indicator hS₁_meas
    have hrew : ∫ x in S₁, u x * sineMode3D L m x =
        ∫ x in boxSetND b3 L, S₁.indicator (fun y => u y * sineMode3D L m y) x := by
      rw [integral_indicator hS₁_meas, Measure.restrict_restrict hS₁_meas,
        Set.inter_eq_left.mpr Set.inter_subset_left]
    rw [hrew, integral_boxSetND_fubini_x0 hmem_ind]
    have hinner : ∀ t ∈ Set.Ioc (-L / 2) (L / 2),
        ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
          S₁.indicator (fun z => u z * sineMode3D L m z) (WithLp.toLp 2 ![t, y.1, y.2]) =
        (Set.Ioc R₁ (L / 2)).indicator
          (fun s => transverseProj L u (m 1) (m 2) s * sineMode1D L (m 0) s) t := by
      intro t ht
      by_cases ht1 : R₁ < t
      · rw [Set.indicator_of_mem (⟨ht1, ht.2⟩ : t ∈ Set.Ioc R₁ (L / 2))]
        have hcongr : ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
            S₁.indicator (fun z => u z * sineMode3D L m z) (WithLp.toLp 2 ![t, y.1, y.2]) =
            ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
              (u (WithLp.toLp 2 ![t, y.1, y.2]) * sineMode1D L (m 1) y.1 *
                sineMode1D L (m 2) y.2) * sineMode1D L (m 0) t := by
          refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun y hy => ?_
          have hpt_in : WithLp.toLp 2 ![t, y.1, y.2] ∈ S₁ := by
            refine ⟨fun j => ?_, ht1⟩
            rw [show ⟪b3 j, WithLp.toLp 2 ![t, y.1, y.2]⟫ =
              (WithLp.toLp 2 ![t, y.1, y.2] : R3) j by simp [b3, EuclideanSpace.inner_single_left]]
            fin_cases j
            · exact ht
            · exact hy.1
            · exact hy.2
          rw [Set.indicator_of_mem hpt_in]
          unfold sineMode3D; rw [Fin.prod_univ_three]
          change u (WithLp.toLp 2 ![t, y.1, y.2]) *
              (sineMode1D L (m 0) t * sineMode1D L (m 1) y.1 * sineMode1D L (m 2) y.2) = _
          ring
        rw [hcongr, integral_mul_const]; rfl
      · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc R₁ (L / 2) => ht1 h.1)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y _ =>
          Set.indicator_of_notMem (fun h : WithLp.toLp 2 ![t, y.1, y.2] ∈ S₁ => ht1 h.2) _
    rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (by dsimp only [R₁]; linarith)),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hser0_mode : ∀ m : Fin 3 → ℕ,
      ∫ x in S₁, S₁.indicator ser0 x * sineMode3D L m x =
        ∫ t in Set.Ioo R₁ (L / 2),
          (A (m 1) (m 2) * Real.sinh (slabModeEig L (m 1) (m 2) * (L / 2 - t))) *
            sineMode1D L (m 0) t := fun m => by
    have hfinS1 : IsFiniteMeasure (volume.restrict S₁) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
            (by simpa [μBox3] using measure_lt_top (μBox3 L) Set.univ)⟩
    have hsm3_bd : ∀ x : R3, ‖sineMode3D L m x‖ ≤ (Real.sqrt (2 / L)) ^ 3 := fun x => by
      rw [Real.norm_eq_abs]; unfold sineMode3D
      rw [Fin.prod_univ_three, abs_mul, abs_mul,
        show (Real.sqrt (2 / L)) ^ 3 = Real.sqrt (2 / L) * Real.sqrt (2 / L) * Real.sqrt (2 / L) by
          ring]
      exact mul_le_mul (mul_le_mul (abs_sineMode1D_le _ _) (abs_sineMode1D_le _ _)
        (abs_nonneg _) (by positivity)) (abs_sineMode1D_le _ _) (abs_nonneg _) (by positivity)
    have hterm_int : ∀ p : ℕ × ℕ, Integrable (fun x => term0_S1 p x * sineMode3D L m x)
        (volume.restrict S₁) := fun p => by
      refine (integrable_const ((C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
          Real.exp (-α_s * ((p.2 : ℝ) + 1))) * (Real.sqrt (2 / L)) ^ 3)).mono' ?_
        (Eventually.of_forall fun x => ?_)
      · have hm1 : Measurable (term0_S1 p) :=
          (((continuous_const.mul (Real.continuous_sinh.comp (continuous_const.mul
            (continuous_const.sub (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous)))).mul
            ((contDiff_sineMode1D L p.1).continuous.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
            ((contDiff_sineMode1D L p.2).continuous.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)).measurable.indicator hS₁_meas
        exact (hm1.mul (contDiff_sineMode3D L m).continuous.measurable).aestronglyMeasurable
      · rw [norm_mul]
        exact mul_le_mul (hterm0_bd p x) (hsm3_bd x) (norm_nonneg _) (by positivity)
    have hsum_int : Summable (fun p : ℕ × ℕ =>
        ∫ x in S₁, ‖term0_S1 p x * sineMode3D L m x‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun p => ?_) (hsum_0.mul_right ((Real.sqrt (2 / L)) ^ 3 * (volume S₁).toReal))
      have hle := integral_mono (hterm_int p).norm (integrable_const _) (fun x => by
        rw [norm_mul]
        exact mul_le_mul (hterm0_bd p x) (hsm3_bd x) (norm_nonneg _) (by positivity))
      rw [integral_const, Measure.real, smul_eq_mul, Measure.restrict_apply_univ] at hle
      linarith
    have hswap := integral_tsum_of_summable_integral_norm hterm_int hsum_int
    have hcongr_lhs : ∫ x in S₁, S₁.indicator ser0 x * sineMode3D L m x =
        ∫ x in S₁, ∑' p : ℕ × ℕ, term0_S1 p x * sineMode3D L m x := by
      refine setIntegral_congr_fun hS₁_meas fun x _ => ?_
      rw [hser0_ind, tsum_mul_right]
    rw [hcongr_lhs, ← hswap]
    have heval : ∀ p : ℕ × ℕ, ∫ x in S₁, term0_S1 p x * sineMode3D L m x =
        if p = (m 1, m 2) then
          ∫ t in Set.Ioo R₁ (L / 2),
            (A (m 1) (m 2) * Real.sinh (slabModeEig L (m 1) (m 2) * (L / 2 - t))) *
              sineMode1D L (m 0) t
        else 0 := fun p => by
      have hmem_p : MemLp (fun x : R3 =>
          A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0)) *
            sineMode1D L p.1 (x 1) * sineMode1D L p.2 (x 2)) 2 (μBox3 L) :=
        memLp_two_μBox3_of_continuous L (by
          have c0 : Continuous (fun x : R3 => A p.1 p.2 *
              Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))) := by fun_prop
          have c1 : Continuous (fun x : R3 => sineMode1D L p.1 (x 1)) :=
            (contDiff_sineMode1D L p.1).continuous.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
          have c2 : Continuous (fun x : R3 => sineMode1D L p.2 (x 2)) :=
            (contDiff_sineMode1D L p.2).continuous.comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
          exact (c0.mul c1).mul c2)
      have hcongr_p : ∫ x in S₁, term0_S1 p x * sineMode3D L m x =
          ∫ x in S₁, (A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0)) *
            sineMode1D L p.1 (x 1) * sineMode1D L p.2 (x 2)) * sineMode3D L m x :=
        setIntegral_congr_fun hS₁_meas fun x hx => by
          dsimp only [term0_S1]; rw [Set.indicator_of_mem hx]
      rw [hcongr_p, hint_S1_mode _ hmem_p m]
      have hproj_p : ∀ t : ℝ,
          transverseProj L (fun x : R3 =>
            A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0)) *
              sineMode1D L p.1 (x 1) * sineMode1D L p.2 (x 2)) (m 1) (m 2) t =
          (A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - t))) *
            (if p.1 = m 1 then 1 else 0) * (if p.2 = m 2 then 1 else 0) := fun t => by
        unfold transverseProj
        have hrew : (fun y : ℝ × ℝ =>
            A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - t)) *
              sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 *
              sineMode1D L (m 1) y.1 * sineMode1D L (m 2) y.2) =
            fun y => (A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - t))) *
              ((sineMode1D L p.1 y.1 * sineMode1D L (m 1) y.1) *
                (sineMode1D L p.2 y.2 * sineMode1D L (m 2) y.2)) := funext fun y => by ring
        change ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
            A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - t)) *
              sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 *
              sineMode1D L (m 1) y.1 * sineMode1D L (m 2) y.2 = _
        rw [hrew, integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
          integral_prod_mul
            (f := fun u : ℝ => sineMode1D L p.1 u * sineMode1D L (m 1) u)
            (g := fun v : ℝ => sineMode1D L p.2 v * sineMode1D L (m 2) v),
          ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2),
          ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2),
          integral_sineMode1D_mul hL p.1 (m 1), integral_sineMode1D_mul hL p.2 (m 2)]
        ring
      simp_rw [hproj_p]
      by_cases hp : p = (m 1, m 2)
      · subst hp; simp
      · have hne : p.1 ≠ m 1 ∨ p.2 ≠ m 2 := by
          by_contra hall; push Not at hall; exact hp (Prod.ext hall.1 hall.2)
        simp only [hp, ↓reduceIte]
        rcases hne with h1 | h2
        · simp [h1]
        · simp [h2]
    simp_rw [heval]
    rw [tsum_ite_eq]
  have hsub_R1 : Set.Ioo R₁ (L / 2) ⊆ Set.Ioo R₀ (L / 2) := fun t ht =>
    ⟨by dsimp only [R₁] at ht; linarith [ht.1], ht.2⟩
  have hS1_eq : ∀ᵐ x ∂(volume.restrict S₁), w0 x = ser0 x := by
    have hae0 := ae_eq_zero_on_subset_of_sineMode3D_orth hL hS₁_meas Set.inter_subset_left
      (hw0_lp.sub hser0_mem) fun m => by
        have hi1 : IntegrableOn (fun x => w0 x * sineMode3D L m x) S₁ volume :=
          IntegrableOn.mono_set (hw0_lp.integrable_mul (memLp_two_μBox3_of_continuous L
            (contDiff_sineMode3D L m).continuous)) Set.inter_subset_left
        have hi2 : IntegrableOn (fun x => S₁.indicator ser0 x * sineMode3D L m x) S₁ volume :=
          IntegrableOn.mono_set (hser0_mem.integrable_mul (memLp_two_μBox3_of_continuous L
            (contDiff_sineMode3D L m).continuous)) Set.inter_subset_left
        have hsp : (fun x => (w0 - S₁.indicator ser0) x * sineMode3D L m x) =
            fun x => w0 x * sineMode3D L m x - S₁.indicator ser0 x * sineMode3D L m x :=
          funext fun x => by simp only [Pi.sub_apply]; ring
        rw [hsp, integral_sub hi1 hi2, hint_S1_mode w0 hw0_lp m, hser0_mode m]
        have hcongr : ∫ t in Set.Ioo R₁ (L / 2),
              transverseProj L w0 (m 1) (m 2) t * sineMode1D L (m 0) t =
            ∫ t in Set.Ioo R₁ (L / 2),
              (A (m 1) (m 2) * Real.sinh (slabModeEig L (m 1) (m 2) * (L / 2 - t))) *
                sineMode1D L (m 0) t := by
          refine integral_congr_ae ?_
          filter_upwards [ae_mono (Measure.restrict_mono hsub_R1 le_rfl)
            (hA_spec (m 1) (m 2))] with t ht
          rw [ht.1]
        rw [hcongr, sub_self]
    filter_upwards [ae_restrict_mem hS₁_meas, hae0] with x hx h0
    simp only [Pi.sub_apply, Set.indicator_of_mem hx] at h0
    exact sub_eq_zero.mp h0
  refine ⟨A, C_A, hCA_nn, hA_decay, hA_spec, hS1_eq, fun hA0 => ?_⟩
  refine ae_eq_zero_on_subset_of_sineMode3D_orth hL hS₀_meas Set.inter_subset_left hw0_lp
    fun m => ?_
  have hmem_ind : IntegrableOn (S₀.indicator (fun x => w0 x * sineMode3D L m x))
      (boxSetND b3 L) volume :=
    (hw0_lp.integrable_mul (memLp_two_μBox3_of_continuous L
      (contDiff_sineMode3D L m).continuous)).indicator hS₀_meas
  have hrew : ∫ x in S₀, w0 x * sineMode3D L m x =
      ∫ x in boxSetND b3 L, S₀.indicator (fun y => w0 y * sineMode3D L m y) x := by
    rw [integral_indicator hS₀_meas, Measure.restrict_restrict hS₀_meas,
      Set.inter_eq_left.mpr Set.inter_subset_left]
  rw [hrew, integral_boxSetND_fubini_x0 hmem_ind]
  have hinner : ∀ t ∈ Set.Ioc (-L / 2) (L / 2),
      ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
        S₀.indicator (fun z => w0 z * sineMode3D L m z) (WithLp.toLp 2 ![t, y.1, y.2]) =
      (Set.Ioc R₀ (L / 2)).indicator
        (fun s => transverseProj L w0 (m 1) (m 2) s * sineMode1D L (m 0) s) t := by
    intro t ht
    by_cases ht0 : R₀ < t
    · rw [Set.indicator_of_mem (⟨ht0, ht.2⟩ : t ∈ Set.Ioc R₀ (L / 2))]
      have hcongr : ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
          S₀.indicator (fun z => w0 z * sineMode3D L m z) (WithLp.toLp 2 ![t, y.1, y.2]) =
          ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
            (w0 (WithLp.toLp 2 ![t, y.1, y.2]) * sineMode1D L (m 1) y.1 *
              sineMode1D L (m 2) y.2) * sineMode1D L (m 0) t := by
        refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun y hy => ?_
        have hpt_in : WithLp.toLp 2 ![t, y.1, y.2] ∈ S₀ := by
          refine ⟨fun j => ?_, ht0⟩
          rw [show ⟪b3 j, WithLp.toLp 2 ![t, y.1, y.2]⟫ =
            (WithLp.toLp 2 ![t, y.1, y.2] : R3) j by simp [b3, EuclideanSpace.inner_single_left]]
          fin_cases j
          · exact ht
          · exact hy.1
          · exact hy.2
        rw [Set.indicator_of_mem hpt_in]
        unfold sineMode3D; rw [Fin.prod_univ_three]
        change w0 (WithLp.toLp 2 ![t, y.1, y.2]) *
            (sineMode1D L (m 0) t * sineMode1D L (m 1) y.1 * sineMode1D L (m 2) y.2) = _
        ring
      rw [hcongr, integral_mul_const]; rfl
    · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc R₀ (L / 2) => ht0 h.1)]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ =>
        Set.indicator_of_notMem (fun h : WithLp.toLp 2 ![t, y.1, y.2] ∈ S₀ => ht0 h.2) _
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left hR₀_lo),
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hA_spec (m 1) (m 2)] with t ht
  simp only [Pi.zero_apply]
  rw [ht.1, hA0 (m 1) (m 2), zero_mul, zero_mul]

/-- If an exponentially decaying 2D sine series `h_norm` pairs to `0` against every separable
`C²` test `η₁(y₁) η₂(y₂)` supported in `(a₁, b₁) × (a₂, b₂) ⊆ (-L/2, L/2)²`, then every
coefficient `B n₁ n₂ = 0`. -/
theorem sine_series_2D_vanish_of_rect_pair {L r_h C_B a₁ b₁ a₂ b₂ : ℝ}
    (hL : 0 < L) (hrh_pos : 0 < r_h) (hCB_nn : 0 ≤ C_B)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {B : ℕ → ℕ → ℝ}
    (hB_decay : ∀ n₁ n₂ : ℕ, |B n₁ n₂| ≤
      C_B * Real.exp (-2 * r_h * (Real.pi * ((n₁ : ℝ) + 1) / L +
        Real.pi * ((n₂ : ℝ) + 1) / L)))
    (hpair_zero : ∀ (η₁ η₂ : ℝ → ℝ), ContDiff ℝ 2 η₁ → ContDiff ℝ 2 η₂ →
      (∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) → (∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) →
      ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
        (∑' n₁ : ℕ, (∑' n₂ : ℕ, B n₁ n₂ * sineMode1D L n₂ y.2) * sineMode1D L n₁ y.1) *
          η₁ y.1 * η₂ y.2 = 0) :
    ∀ n₁ n₂ : ℕ, B n₁ n₂ = 0 := by
  let h_norm : ℝ → ℝ → ℝ := fun y₁ y₂ =>
    ∑' n₁ : ℕ, (∑' n₂ : ℕ, B n₁ n₂ * sineMode1D L n₂ y₂) * sineMode1D L n₁ y₁
  have hh_cont : Continuous (fun y : ℝ × ℝ => h_norm y.1 y.2) := by
    let α_B : ℝ := 2 * r_h * Real.pi / L
    have hαB_pos : 0 < α_B := by dsimp only [α_B]; positivity
    have hsum_B : Summable (fun p : ℕ × ℕ =>
        (C_B * (2 / L)) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
          Real.exp (-α_B * ((p.2 : ℝ) + 1)))) :=
      ((summable_exp_neg_nat_succ hαB_pos).mul_of_nonneg (summable_exp_neg_nat_succ hαB_pos)
        (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
    have hterm_bd_B : ∀ (p : ℕ × ℕ) (y : ℝ × ℝ),
        ‖B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2‖ ≤
          C_B * (2 / L) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
            Real.exp (-α_B * ((p.2 : ℝ) + 1))) := fun p y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (by positivity)
      calc |B p.1 p.2| * |sineMode1D L p.1 y.1| * |sineMode1D L p.2 y.2|
          ≤ (C_B * Real.exp (-2 * r_h * (Real.pi * ((p.1 : ℝ) + 1) / L +
              Real.pi * ((p.2 : ℝ) + 1) / L))) *
              Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul (hB_decay p.1 p.2) (abs_sineMode1D_le p.1 y.1) (abs_nonneg _)
              (by positivity)) (abs_sineMode1D_le p.2 y.2) (abs_nonneg _) (by positivity)
        _ = C_B * (2 / L) * Real.exp (-2 * r_h * (Real.pi * ((p.1 : ℝ) + 1) / L +
              Real.pi * ((p.2 : ℝ) + 1) / L)) := by
            rw [mul_assoc, mul_assoc, hsq]; ring
        _ = C_B * (2 / L) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
              Real.exp (-α_B * ((p.2 : ℝ) + 1))) := by
            congr 1; rw [← Real.exp_add]; congr 1; dsimp only [α_B]; ring
    have hrew : (fun y : ℝ × ℝ => h_norm y.1 y.2) = fun y =>
        ∑' p : ℕ × ℕ, B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 := funext fun y => by
      have hsm : Summable (fun p : ℕ × ℕ =>
          B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2) :=
        Summable.of_norm_bounded hsum_B fun p => hterm_bd_B p y
      dsimp only [h_norm]; rw [hsm.tsum_prod]
      refine tsum_congr fun n₁ => ?_
      rw [← tsum_mul_right]; exact tsum_congr fun n₂ => by ring
    rw [hrew]
    refine continuous_tsum (fun p =>
      (continuous_const.mul ((contDiff_sineMode1D L p.1).continuous.comp continuous_fst)).mul
        ((contDiff_sineMode1D L p.2).continuous.comp continuous_snd)) hsum_B hterm_bd_B
  have hh_van : ∀ y₁ ∈ Set.Ioo a₁ b₁, ∀ y₂ ∈ Set.Ioo a₂ b₂, h_norm y₁ y₂ = 0 := by
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    let sgn : ℝ := if 0 < h_norm y₁ y₂ then 1 else -1
    have hpos_val : 0 < sgn * h_norm y₁ y₂ := by
      dsimp only [sgn]; split_ifs with h
      · linarith
      · have hlt : h_norm y₁ y₂ < 0 := lt_of_le_of_ne (not_lt.mp h) hne
        linarith
    have hcont_s : Continuous (fun y : ℝ × ℝ => sgn * h_norm y.1 y.2) :=
      continuous_const.mul hh_cont
    have hopen : IsOpen {y : ℝ × ℝ | sgn * h_norm y₁ y₂ / 2 < sgn * h_norm y.1 y.2} :=
      isOpen_lt continuous_const hcont_s
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hopen (y₁, y₂)
      (show sgn * h_norm y₁ y₂ / 2 < sgn * h_norm y₁ y₂ by linarith)
    let r : ℝ := min (ρ / 2) (min (min (y₁ - a₁) (b₁ - y₁)) (min (y₂ - a₂) (b₂ - y₂)) / 2)
    have hr_pos : 0 < r := lt_min (by positivity)
      (by have : 0 < min (min (y₁ - a₁) (b₁ - y₁)) (min (y₂ - a₂) (b₂ - y₂)) :=
            lt_min (lt_min (by linarith [hy₁.1]) (by linarith [hy₁.2]))
              (lt_min (by linarith [hy₂.1]) (by linarith [hy₂.2]))
          positivity)
    let B₁ : ContDiffBump y₁ := ⟨r / 2, r, by positivity, by linarith⟩
    let B₂ : ContDiffBump y₂ := ⟨r / 2, r, by positivity, by linarith⟩
    have hB₁_supp : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → B₁ t = 0 := fun t ht => by
      refine B₁.zero_of_le_dist ?_
      have hr1 : r ≤ min (y₁ - a₁) (b₁ - y₁) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      rw [Real.dist_eq]
      rcases ht with hta | hbt
      · rw [abs_of_nonpos (by linarith [hy₁.1])]
        change r ≤ -(t - y₁)
        linarith [hr1.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))]
      · rw [abs_of_nonneg (by linarith [hy₁.2])]
        change r ≤ t - y₁
        linarith [hr1.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))]
    have hB₂_supp : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → B₂ t = 0 := fun t ht => by
      refine B₂.zero_of_le_dist ?_
      have hr2 : r ≤ min (y₂ - a₂) (b₂ - y₂) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      rw [Real.dist_eq]
      rcases ht with hta | hbt
      · rw [abs_of_nonpos (by linarith [hy₂.1])]
        change r ≤ -(t - y₂)
        linarith [hr2.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))]
      · rw [abs_of_nonneg (by linarith [hy₂.2])]
        change r ≤ t - y₂
        linarith [hr2.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))]
    have h0 := hpair_zero B₁ B₂ (B₁.contDiff (n := 2)) (B₂.contDiff (n := 2))
      hB₁_supp hB₂_supp
    have h0' : ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
        (sgn * h_norm y.1 y.2) * B₁ y.1 * B₂ y.2 = 0 := by
      have hrew : (fun y : ℝ × ℝ => (sgn * h_norm y.1 y.2) * B₁ y.1 * B₂ y.2) =
          fun y => sgn * (h_norm y.1 y.2 * B₁ y.1 * B₂ y.2) := funext fun y => by ring
      rw [hrew, integral_const_mul, h0, mul_zero]
    let Q : Set (ℝ × ℝ) := Set.Ioc (y₁ - r / 2) (y₁ + r / 2) ×ˢ Set.Ioc (y₂ - r / 2) (y₂ + r / 2)
    have hQ_sub : Q ⊆ Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2) := by
      have hr1 : r ≤ min (y₁ - a₁) (b₁ - y₁) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))
      have hr2 : r ≤ min (y₂ - a₂) (b₂ - y₂) / 2 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))
      intro y hy
      refine ⟨⟨by
        linarith [hy.1.1, hr1.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))],
        by
        linarith [hy.1.2, hr1.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))]⟩,
        ⟨by
        linarith [hy.2.1, hr2.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))],
        by
        linarith [hy.2.2, hr2.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num))]⟩⟩
    have hnn_all : ∀ y : ℝ × ℝ, 0 ≤ (sgn * h_norm y.1 y.2) * B₁ y.1 * B₂ y.2 := fun y => by
      by_cases hd : dist y (y₁, y₂) < ρ
      · have hpos := hρ_sub (Metric.mem_ball.mpr hd)
        simp only [Set.mem_ofPred_eq] at hpos
        have : 0 ≤ sgn * h_norm y.1 y.2 := by linarith
        exact mul_nonneg (mul_nonneg this B₁.nonneg) B₂.nonneg
      · have hor : r ≤ |y.1 - y₁| ∨ r ≤ |y.2 - y₂| := by
          have hd' : ρ ≤ max |y.1 - y₁| |y.2 - y₂| := by
            simpa [Prod.dist_eq, Real.dist_eq] using not_lt.mp hd
          have hrρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
          rcases max_cases |y.1 - y₁| |y.2 - y₂| with ⟨hm, _⟩ | ⟨hm, _⟩
          · left; linarith
          · right; linarith
        rcases hor with h1' | h2'
        · rw [B₁.zero_of_le_dist (by rwa [Real.dist_eq]), mul_zero, zero_mul]
        · rw [B₂.zero_of_le_dist (by rwa [Real.dist_eq]), mul_zero]
    have hQ_lb : (sgn * h_norm y₁ y₂ / 2) * r ^ 2 ≤
        ∫ y in Q, (sgn * h_norm y.1 y.2) * B₁ y.1 * B₂ y.2 := by
      have hintQ : IntegrableOn (fun y : ℝ × ℝ => (sgn * h_norm y.1 y.2) * B₁ y.1 * B₂ y.2)
          Q volume :=
        ((hcont_s.mul (B₁.continuous.comp continuous_fst)).mul
          (B₂.continuous.comp continuous_snd)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc) |>.mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      have hfinQ : IsFiniteMeasure (volume.restrict Q) :=
        ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
            Real.volume_Ioc, Real.volume_Ioc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
      have hle := integral_mono_ae (integrable_const (sgn * h_norm y₁ y₂ / 2)) hintQ
        ((ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun y hy => by
          have hb1 : B₁ y.1 = 1 := B₁.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            change -(r / 2) ≤ y.1 - y₁ ∧ y.1 - y₁ ≤ r / 2
            exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩)
          have hb2 : B₂ y.2 = 1 := B₂.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
            change -(r / 2) ≤ y.2 - y₂ ∧ y.2 - y₂ ≤ r / 2
            exact ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩)
          have hdist : y ∈ Metric.ball (y₁, y₂) ρ := by
            rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
            have ha1 : |y.1 - y₁| ≤ r / 2 := abs_le.mpr ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩
            have ha2 : |y.2 - y₂| ≤ r / 2 := abs_le.mpr ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩
            have hr_le : r ≤ ρ / 2 := min_le_left _ _
            exact lt_of_le_of_lt (max_le ha1 ha2) (by linarith)
          dsimp only
          rw [hb1, hb2, mul_one, mul_one]
          have hpos := hρ_sub hdist
          simp only [Set.mem_ofPred_eq] at hpos
          exact le_of_lt hpos)
      rw [integral_const, Measure.real, smul_eq_mul, Measure.restrict_apply_univ] at hle
      have hvolQ : (volume Q).toReal = r ^ 2 := by
        dsimp only [Q]
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc,
          show y₁ + r / 2 - (y₁ - r / 2) = r by ring,
          show y₂ + r / 2 - (y₂ - r / 2) = r by ring,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal hr_pos.le]
        ring
      rw [hvolQ] at hle
      linarith
    have hint_all : IntegrableOn (fun y : ℝ × ℝ => (sgn * h_norm y.1 y.2) * B₁ y.1 * B₂ y.2)
        (Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2)) volume :=
      ((hcont_s.mul (B₁.continuous.comp continuous_fst)).mul
        (B₂.continuous.comp continuous_snd)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hmono := setIntegral_mono_set hint_all (Eventually.of_forall hnn_all)
      (Eventually.of_forall hQ_sub)
    have hpos_prod : 0 < (sgn * h_norm y₁ y₂ / 2) * r ^ 2 := by positivity
    linarith
  exact sine_series_2D_vanish_of_rect hL hrh_pos hCB_nn h1 h2 hB_decay hh_van

/-- **Front-Slab Vanishing from Arbitrary Small Open Patch Normal Derivative (`AH65` Key Lemma):**
if `w ∈ H¹₀(Q_L)` is weakly harmonic on the front slab `S₀ = {x ∈ Q_L | R₀ < x 0}` AND has zero
weak normal derivative against every separable patch test `φ(x) = χ(x 0) η₁(x 1) η₂(x 2)`
supported in `(R₁, L/2] × (a₁, b₁) × (a₂, b₂)` (`-L/2 ≤ a₁ < b₁ ≤ L/2`, `-L/2 ≤ a₂ < b₂ ≤ L/2`),
then `w = 0` a.e. on the ENTIRE front slab `S₀`! -/
theorem front_slab_vanish_of_patch_normal_zero {L R₀ a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    (hpatch : ∀ (χ η₁ η₂ : ℝ → ℝ)
      (hχ : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂),
      (∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) →
      (∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) →
      (∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL
        (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2))
        ((((hχ.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
          (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
          (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).of_le
            (by norm_num))) = 0) :
    ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R₀ < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  let R₁ : ℝ := (R₀ + L / 2) / 2
  let δ : ℝ := L / 2 - R₀
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
  obtain ⟨A, C_A, hCA_nn, hA_decay, _, hS1_rep, hvan_all⟩ :=
    slab_harmonic_front_series_rep hL hR₀_lo hR₀_hi hw hharm
  refine hvan_all ?_
  -- Boundary normal-derivative 2D sine series `h(y₁, y₂) = ∑ (-μ A) s_{n₁}(y₁) s_{n₂}(y₂)`.
  let B : ℕ → ℕ → ℝ := fun n₁ n₂ => -slabModeEig L n₁ n₂ * A n₁ n₂
  let r_h : ℝ := (1 / 4) * δ / Real.sqrt 2
  have hrh_pos : 0 < r_h := by dsimp only [r_h]; positivity
  -- Exponential decay of `B n₁ n₂` with margin `2 * r_h` (using `μ ≤ C_μ * exp(μ δ / 4)`):
  let C_B : ℝ := C_A * (4 / δ)
  have hCB_nn : 0 ≤ C_B := by dsimp only [C_B]; positivity
  have hB_decay : ∀ n₁ n₂ : ℕ, |B n₁ n₂| ≤
      C_B * Real.exp (-2 * r_h * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L)) :=
    fun n₁ n₂ => by
      set μ := slabModeEig L n₁ n₂
      have hμ_pos : 0 < μ := slabModeEig_pos hL n₁ n₂
      have hμ_exp : μ ≤ (4 / δ) * Real.exp ((1 / 4) * μ * δ) := by
        have hlin : (1 / 4) * μ * δ ≤ Real.exp ((1 / 4) * μ * δ) := by
          linarith [Real.add_one_le_exp ((1 / 4) * μ * δ)]
        have hmul : (1 / 4) * δ * ((4 / δ) * Real.exp ((1 / 4) * μ * δ)) =
            Real.exp ((1 / 4) * μ * δ) := by field_simp [hδ.ne']
        nlinarith
      have hexp_ge : (1 / 2) * μ * δ ≥
          2 * r_h * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) := by
        have hge := slabModeEig_ge_sum hL n₁ n₂
        have hid : 2 * r_h * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) =
            (1 / 2) * ((Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) /
              Real.sqrt 2) * δ := by dsimp only [r_h]; ring
        rw [hid]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 1 / 2)) hδ.le
      dsimp only [B, C_B]
      rw [abs_mul, abs_neg, abs_of_pos hμ_pos]
      calc μ * |A n₁ n₂|
          ≤ ((4 / δ) * Real.exp ((1 / 4) * μ * δ)) *
              (C_A * Real.exp (-(3 / 4) * μ * δ)) :=
            mul_le_mul hμ_exp (hA_decay n₁ n₂) (abs_nonneg _) (by positivity)
        _ = C_A * (4 / δ) * Real.exp (-(1 / 2) * μ * δ) := by
            have : Real.exp ((1 / 4) * μ * δ) * Real.exp (-(3 / 4) * μ * δ) =
                Real.exp (-(1 / 2) * μ * δ) := by rw [← Real.exp_add]; congr 1; ring
            calc ((4 / δ) * Real.exp ((1 / 4) * μ * δ)) * (C_A * Real.exp (-(3 / 4) * μ * δ))
                = C_A * (4 / δ) * (Real.exp ((1 / 4) * μ * δ) * Real.exp (-(3 / 4) * μ * δ)) := by
                  ring
              _ = _ := by rw [this]
        _ ≤ C_A * (4 / δ) *
              Real.exp (-2 * r_h * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
  let h_norm : ℝ → ℝ → ℝ := fun y₁ y₂ =>
    ∑' n₁ : ℕ, (∑' n₂ : ℕ, B n₁ n₂ * sineMode1D L n₂ y₂) * sineMode1D L n₁ y₁
  -- Step 1: Fix a smooth cutoff `χ` with `χ(t) = 0` for `t ≤ R₁` and `χ(L/2) = 1`.
  let χ : ℝ → ℝ := fun t => smoothStep1D ((t - (R₁ + L / 2) / 2) / (δ / 8))
  have hχ_cd : ContDiff ℝ 2 χ :=
    contDiff_smoothStep1D.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχ_zero : ∀ t, t ≤ R₁ → χ t = 0 := fun t ht =>
    smoothStep1D_eq_zero_of_le ((div_le_iff₀ (by positivity)).mpr
      (by dsimp only [R₁, δ] at ht ⊢; linarith))
  have hχ_one : χ (L / 2) = 1 :=
    smoothStep1D_eq_one_of_ge ((le_div_iff₀ (by positivity)).mpr
      (by dsimp only [R₁, δ]; linarith))
  -- Step 2: Show `∫ h_norm * η₁ * η₂ = 0` for all `η₁ ∈ C²_c(a₁, b₁)`, `η₂ ∈ C²_c(a₂, b₂)`.
  have hpair_zero : ∀ (η₁ η₂ : ℝ → ℝ), ContDiff ℝ 2 η₁ → ContDiff ℝ 2 η₂ →
      (∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) → (∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) →
      ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
        h_norm y.1 y.2 * η₁ y.1 * η₂ y.2 = 0 := by
    intro η₁ η₂ hη₁ hη₂ hη₁_0 hη₂_0
    let φ : R3 → ℝ := fun x => χ (x 0) * η₁ (x 1) * η₂ (x 2)
    have hφ_c2 : ContDiff ℝ 2 φ :=
      ((hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
        (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
        (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
    have h0 : h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ_c2.of_le (by norm_num))) = 0 :=
      hpatch χ η₁ η₂ hχ_cd hη₁ hη₂ hχ_zero hη₁_0 hη₂_0
    rw [h10_green_laplacian_free_test hL hw hφ_c2] at h0
    have hneg0 : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
        ∑ j : Fin 3, gradVec (fun z => gradVec φ z j) x j = 0 := by linarith
    -- Compute the 3 second partial derivatives of separable `φ(x) = χ(x 0) η₁(x 1) η₂(x 2)`.
    have hsep_d2 : ∀ (f₀ f₁ f₂ : ℝ → ℝ), ContDiff ℝ 2 f₀ → ContDiff ℝ 2 f₁ → ContDiff ℝ 2 f₂ →
        ∀ x : R3,
        let F : R3 → ℝ := fun z => f₀ (z 0) * f₁ (z 1) * f₂ (z 2)
        gradVec (fun z => gradVec F z 0) x 0 = deriv (deriv f₀) (x 0) * f₁ (x 1) * f₂ (x 2) ∧
        gradVec (fun z => gradVec F z 1) x 1 = f₀ (x 0) * deriv (deriv f₁) (x 1) * f₂ (x 2) ∧
        gradVec (fun z => gradVec F z 2) x 2 = f₀ (x 0) * f₁ (x 1) * deriv (deriv f₂) (x 2) := by
      intro f₀ f₁ f₂ hf₀ hf₁ hf₂ x F
      have hF_c2 : ContDiff ℝ 2 F :=
        ((hf₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
          (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
          (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
      have h1d : ∀ (j : Fin 3) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (c : ℝ) (z : R3) (G : R3 → ℝ),
          ContDiff ℝ 1 G →
          (∀ t : ℝ, G (z + t • EuclideanSpace.single j (1 : ℝ)) = g (z j + t) * c) →
          gradVec G z j = deriv g (z j) * c := fun j g hg c z G hG hline => by
        unfold gradVec
        have hl : HasDerivAt (fun t : ℝ => z + t • EuclideanSpace.single j (1 : ℝ))
            (EuclideanSpace.single j (1 : ℝ)) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
            (EuclideanSpace.single j (1 : ℝ))).const_add z
        have hd1 : HasDerivAt (fun t : ℝ => G (z + t • EuclideanSpace.single j (1 : ℝ)))
            (fderiv ℝ G z (EuclideanSpace.single j (1 : ℝ))) 0 := by
          have hz0 : z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ) = z := by simp
          have hf' : HasFDerivAt G (fderiv ℝ G z)
              (z + (0 : ℝ) • EuclideanSpace.single j (1 : ℝ)) := by
            rw [hz0]; exact (hG.differentiable one_ne_zero z).hasFDerivAt
          exact hf'.comp_hasDerivAt 0 hl
        have hd2 : HasDerivAt (fun t : ℝ => G (z + t • EuclideanSpace.single j (1 : ℝ)))
            (deriv g (z j) * c) 0 := by
          rw [show (fun t : ℝ => G (z + t • EuclideanSpace.single j (1 : ℝ))) =
            fun t => g (z j + t) * c from funext hline]
          have hsh : HasDerivAt (fun t : ℝ => z j + t) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add (z j)
          have hdg : HasDerivAt g (deriv g (z j)) (z j + 0) := by
            rw [add_zero]; exact (hg.differentiable one_ne_zero (z j)).hasDerivAt
          simpa using (hdg.comp 0 hsh).mul_const c
        exact hd1.unique hd2
      have hg0 : ∀ z, gradVec F z 0 = deriv f₀ (z 0) * f₁ (z 1) * f₂ (z 2) := fun z => by
        have h := h1d 0 f₀ (hf₀.of_le (by norm_num)) (f₁ (z 1) * f₂ (z 2)) z F
          (hF_c2.of_le (by norm_num)) fun t => by
            dsimp only [F]
            have e0 : (z + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = z 0 + t := by simp
            have e1 : (z + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = z 1 := by simp
            have e2 : (z + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = z 2 := by simp
            rw [e0, e1, e2]; ring
        linarith
      have hg1 : ∀ z, gradVec F z 1 = f₀ (z 0) * deriv f₁ (z 1) * f₂ (z 2) := fun z => by
        have h := h1d 1 f₁ (hf₁.of_le (by norm_num)) (f₀ (z 0) * f₂ (z 2)) z F
          (hF_c2.of_le (by norm_num)) fun t => by
            dsimp only [F]
            have e0 : (z + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = z 0 := by simp
            have e1 : (z + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = z 1 + t := by simp
            have e2 : (z + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = z 2 := by simp
            rw [e0, e1, e2]; ring
        linarith
      have hg2 : ∀ z, gradVec F z 2 = f₀ (z 0) * f₁ (z 1) * deriv f₂ (z 2) := fun z => by
        have h := h1d 2 f₂ (hf₂.of_le (by norm_num)) (f₀ (z 0) * f₁ (z 1)) z F
          (hF_c2.of_le (by norm_num)) fun t => by
            dsimp only [F]
            have e0 : (z + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = z 0 := by simp
            have e1 : (z + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = z 1 := by simp
            have e2 : (z + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = z 2 + t := by simp
            rw [e0, e1, e2]; ring
        linarith
      refine ⟨?_, ?_, ?_⟩
      · have hc :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).contDiff.comp
          ((contDiff_succ_iff_fderiv (n := 1)).mp hF_c2).2.2
        have h := h1d 0 (deriv f₀) ((contDiff_succ_iff_deriv (n := 1)).mp hf₀).2.2
          (f₁ (x 1) * f₂ (x 2)) x (fun z => gradVec F z 0) hc fun t => by
            rw [hg0]
            have e0 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = x 0 + t := by simp
            have e1 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
            have e2 : (x + t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
            rw [e0, e1, e2]; ring
        linarith
      · have hc :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).contDiff.comp
          ((contDiff_succ_iff_fderiv (n := 1)).mp hF_c2).2.2
        have h := h1d 1 (deriv f₁) ((contDiff_succ_iff_deriv (n := 1)).mp hf₁).2.2
          (f₀ (x 0) * f₂ (x 2)) x (fun z => gradVec F z 1) hc fun t => by
            rw [hg1]
            have e0 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 0 = x 0 := by simp
            have e1 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 1 = x 1 + t := by simp
            have e2 : (x + t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = x 2 := by simp
            rw [e0, e1, e2]; ring
        linarith
      · have hc :=
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).contDiff.comp
          ((contDiff_succ_iff_fderiv (n := 1)).mp hF_c2).2.2
        have h := h1d 2 (deriv f₂) ((contDiff_succ_iff_deriv (n := 1)).mp hf₂).2.2
          (f₀ (x 0) * f₁ (x 1)) x (fun z => gradVec F z 2) hc fun t => by
            rw [hg2]
            have e0 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 0 = x 0 := by simp
            have e1 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 1 = x 1 := by simp
            have e2 : (x + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) 2 = x 2 + t := by simp
            rw [e0, e1, e2]; ring
        linarith
    -- Since `χ = 0` on `(-∞, R₁]`, `χ'' = 0` on `(-∞, R₁]` too, so `Δφ = 0` outside `S₁`!
    have hχ'_zero : ∀ t, t ≤ R₁ → deriv χ t = 0 := fun t ht => by
      by_cases hlt : t < R₁
      · have hev : χ =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => hχ_zero s hs.le
        rw [hev.deriv_eq]; simp
      · have hteq : t = R₁ := le_antisymm ht (not_lt.mp hlt)
        rw [hteq]
        have hc := hχ_cd.continuous_deriv (by norm_num)
        let seq : ℕ → ℝ := fun n => R₁ - 1 / ((n : ℝ) + 1)
        have hseq : Tendsto seq atTop (𝓝 R₁) := by
          simpa [seq, sub_zero] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h0n : ∀ n, deriv χ (seq n) = 0 := fun n => by
          have hlt' : seq n < R₁ := by
            dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          have hev : χ =ᶠ[𝓝 (seq n)] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt') fun s hs => hχ_zero s hs.le
          rw [hev.deriv_eq]; simp
        exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hseq)
          (tendsto_const_nhds.congr fun n => (h0n n).symm)
    have hχ''_zero : ∀ t, t ≤ R₁ → deriv (deriv χ) t = 0 := fun t ht => by
      by_cases hlt : t < R₁
      · have hev : deriv χ =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => hχ'_zero s hs.le
        rw [hev.deriv_eq]; simp
      · have hteq : t = R₁ := le_antisymm ht (not_lt.mp hlt)
        rw [hteq]
        have hc := ((contDiff_succ_iff_deriv (n := 1)).mp hχ_cd).2.2.continuous_deriv (by norm_num)
        let seq : ℕ → ℝ := fun n => R₁ - 1 / ((n : ℝ) + 1)
        have hseq : Tendsto seq atTop (𝓝 R₁) := by
          simpa [seq, sub_zero] using
            tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have h0n : ∀ n, deriv (deriv χ) (seq n) = 0 := fun n => by
          have hlt' : seq n < R₁ := by
            dsimp only [seq]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          have hev : deriv χ =ᶠ[𝓝 (seq n)] 0 :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt') fun s hs => hχ'_zero s hs.le
          rw [hev.deriv_eq]; simp
        exact tendsto_nhds_unique (hc.continuousAt.tendsto.comp hseq)
          (tendsto_const_nhds.congr fun n => (h0n n).symm)
    let S₁ : Set R3 := boxSetND b3 L ∩ {x : R3 | R₁ < x 0}
    have hS₁_meas : MeasurableSet S₁ :=
      (measurableSet_boxSetND b3 L).inter
        (isOpen_lt continuous_const
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
    let Δφ : R3 → ℝ := fun x =>
      deriv (deriv χ) (x 0) * η₁ (x 1) * η₂ (x 2) +
      χ (x 0) * deriv (deriv η₁) (x 1) * η₂ (x 2) +
      χ (x 0) * η₁ (x 1) * deriv (deriv η₂) (x 2)
    have hΔφ_eq : ∀ x : R3, ∑ j : Fin 3, gradVec (fun z => gradVec φ z j) x j = Δφ x := fun x => by
      rw [Fin.sum_univ_three]
      obtain ⟨d0, d1, d2⟩ := hsep_d2 χ η₁ η₂ hχ_cd hη₁ hη₂ x
      rw [d0, d1, d2]
    have hΔφ_zero_out : ∀ x : R3, x 0 ≤ R₁ → Δφ x = 0 := fun x hx => by
      dsimp only [Δφ]; rw [hχ_zero (x 0) hx, hχ''_zero (x 0) hx]; ring
    have hΔφ_cont : Continuous Δφ := by
      have cχ0 := hχ_cd.continuous
      have cχ2 := ((contDiff_succ_iff_deriv (n := 1)).mp hχ_cd).2.2.continuous_deriv (by norm_num)
      have cη10 := hη₁.continuous
      have cη12 := ((contDiff_succ_iff_deriv (n := 1)).mp hη₁).2.2.continuous_deriv (by norm_num)
      have cη20 := hη₂.continuous
      have cη22 := ((contDiff_succ_iff_deriv (n := 1)).mp hη₂).2.2.continuous_deriv (by norm_num)
      dsimp only [Δφ]
      fun_prop
    -- Restrict `hneg0` from `boxSetND b3 L` to `S₁`, substitute `hS1_rep`, integrate termwise.
    have hint_S1_zero : ∫ x in S₁, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * Δφ x = 0 := by
      have hcongr : ∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
            ∑ j : Fin 3, gradVec (fun z => gradVec φ z j) x j =
          ∫ x in boxSetND b3 L,
            S₁.indicator (fun y => (w.1 y : EuclideanSpace ℝ (Fin 4)) 0 * Δφ y) x := by
        refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
        rw [hΔφ_eq x]
        by_cases hx1 : R₁ < x 0
        · rw [Set.indicator_of_mem (⟨hx, hx1⟩ : x ∈ S₁)]
        · rw [Set.indicator_of_notMem (fun h : x ∈ S₁ => hx1 h.2),
            hΔφ_zero_out x (not_lt.mp hx1), mul_zero]
      rw [hcongr, integral_indicator hS₁_meas, Measure.restrict_restrict hS₁_meas,
        Set.inter_eq_left.mpr Set.inter_subset_left] at hneg0
      exact hneg0
    -- Termwise integral on `S₁` via dominated convergence + 1D IBP in `y₁, y₂` + 1D FTC in `t`!
    let α_s : ℝ := (1 / 4) * δ * Real.pi / (L * Real.sqrt 2)
    have hαs_pos : 0 < α_s := by dsimp only [α_s]; positivity
    have hsum_exp := summable_exp_neg_nat_succ hαs_pos
    have hsum_0 : Summable (fun p : ℕ × ℕ =>
        (C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
          Real.exp (-α_s * ((p.2 : ℝ) + 1)))) :=
      (hsum_exp.mul_of_nonneg hsum_exp (fun _ => (Real.exp_pos _).le)
        (fun _ => (Real.exp_pos _).le)).mul_left _
    obtain ⟨MΔ, hMΔ⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hΔφ_cont.continuousOn
    let MΔ' : ℝ := max MΔ 0
    have hMΔ'_nn : 0 ≤ MΔ' := le_max_right _ _
    have hΔφ_bd : ∀ x ∈ S₁, ‖Δφ x‖ ≤ MΔ' := fun x hx =>
      (hMΔ x (boxSetND_subset_closedBox3 L hx.1)).trans (le_max_left _ _)
    let term_p : ℕ × ℕ → R3 → ℝ := fun p x =>
      A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0)) *
        sineMode1D L p.1 (x 1) * sineMode1D L p.2 (x 2) * Δφ x
    have hterm_bd : ∀ p x, x ∈ S₁ → ‖term_p p x‖ ≤
        MΔ' * ((C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
          Real.exp (-α_s * ((p.2 : ℝ) + 1)))) := fun p x hx => by
      have hx0 : R₁ ≤ x 0 ∧ x 0 ≤ L / 2 := by
        have h0 := hx.1 0
        rw [show ⟪b3 0, x⟫ = x 0 by simp [b3, EuclideanSpace.inner_single_left]] at h0
        exact ⟨hx.2.le, h0.2⟩
      have hdt : 0 ≤ L / 2 - x 0 ∧ L / 2 - x 0 ≤ δ / 2 :=
        ⟨by linarith, by dsimp only [R₁, δ] at hx0 ⊢; linarith⟩
      have hsinh_le : |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| ≤
          Real.exp ((1 / 2) * slabModeEig L p.1 p.2 * δ) := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr
          (mul_nonneg (slabModeEig_pos hL p.1 p.2).le hdt.1)), Real.sinh_eq]
        have h1 := Real.exp_le_exp.mpr (show slabModeEig L p.1 p.2 * (L / 2 - x 0) ≤
          (1 / 2) * slabModeEig L p.1 p.2 * δ by nlinarith [slabModeEig_pos hL p.1 p.2])
        linarith [Real.exp_pos (-(slabModeEig L p.1 p.2 * (L / 2 - x 0))),
          Real.exp_pos ((1 / 2) * slabModeEig L p.1 p.2 * δ)]
      have hser_bd : Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) ≤
          Real.exp (-α_s * ((p.1 : ℝ) + 1)) * Real.exp (-α_s * ((p.2 : ℝ) + 1)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hge := slabModeEig_ge_sum hL p.1 p.2
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 1 / 4)) hδ.le
        have hid : (1 / 4) * ((Real.pi * ((p.1 : ℝ) + 1) / L + Real.pi * ((p.2 : ℝ) + 1) / L) /
            Real.sqrt 2) * δ = α_s * ((p.1 : ℝ) + 1) + α_s * ((p.2 : ℝ) + 1) := by
          dsimp only [α_s]; ring
        linarith
      dsimp only [term_p]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (by positivity)
      have hA_sinh : |A p.1 p.2| * |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| ≤
          C_A * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) := by
        calc |A p.1 p.2| * |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))|
            ≤ (C_A * Real.exp (-(3 / 4) * slabModeEig L p.1 p.2 * δ)) *
                Real.exp ((1 / 2) * slabModeEig L p.1 p.2 * δ) :=
              mul_le_mul (hA_decay p.1 p.2) hsinh_le (abs_nonneg _) (by positivity)
          _ = C_A * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have hprod : |A p.1 p.2| * |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| *
            |sineMode1D L p.1 (x 1)| * |sineMode1D L p.2 (x 2)| ≤
          (C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
            Real.exp (-α_s * ((p.2 : ℝ) + 1))) := by
        calc |A p.1 p.2| * |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| *
              |sineMode1D L p.1 (x 1)| * |sineMode1D L p.2 (x 2)|
            ≤ (C_A * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ)) *
                Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
              mul_le_mul (mul_le_mul hA_sinh (abs_sineMode1D_le p.1 (x 1)) (abs_nonneg _)
                (by positivity)) (abs_sineMode1D_le p.2 (x 2)) (abs_nonneg _) (by positivity)
          _ = C_A * (2 / L) * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) := by
              rw [mul_assoc, mul_assoc, hsq]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hser_bd (by positivity)
      calc _ ≤ ((C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
              Real.exp (-α_s * ((p.2 : ℝ) + 1)))) * MΔ' :=
            mul_le_mul hprod (hΔφ_bd x hx) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hfinS1 : IsFiniteMeasure (volume.restrict S₁) :=
      ⟨by rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono Set.inter_subset_left)
            (by simpa [μBox3] using measure_lt_top (μBox3 L) Set.univ)⟩
    have hterm_int : ∀ p : ℕ × ℕ, Integrable (term_p p) (volume.restrict S₁) := fun p => by
      have hc : Continuous (term_p p) := by
        dsimp only [term_p]
        have c0 : Continuous (fun x : R3 => A p.1 p.2 *
            Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))) := by fun_prop
        have c1 : Continuous (fun x : R3 => sineMode1D L p.1 (x 1)) :=
          (contDiff_sineMode1D L p.1).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
        have c2 : Continuous (fun x : R3 => sineMode1D L p.2 (x 2)) :=
          (contDiff_sineMode1D L p.2).continuous.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
        exact ((c0.mul c1).mul c2).mul hΔφ_cont
      exact IntegrableOn.mono_set
        (show IntegrableOn (term_p p) (boxSetND b3 L) volume from
          (memLp_two_μBox3_of_continuous L hc).integrable one_le_two)
        Set.inter_subset_left
    have hsum_int : Summable (fun p : ℕ × ℕ => ∫ x in S₁, ‖term_p p x‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun p => ?_) ((hsum_0.mul_left MΔ').mul_right (volume S₁).toReal)
      have hle := integral_mono_ae (hterm_int p).norm (integrable_const _)
        ((ae_restrict_mem hS₁_meas).mono fun x hx => hterm_bd p x hx)
      rw [integral_const, Measure.real, smul_eq_mul, Measure.restrict_apply_univ] at hle
      linarith
    have hswap := integral_tsum_of_summable_integral_norm hterm_int hsum_int
    have hae_wΔ : ∀ᵐ x ∂(volume.restrict S₁),
        (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * Δφ x = ∑' p : ℕ × ℕ, term_p p x := by
      filter_upwards [ae_restrict_mem hS₁_meas, hS1_rep] with x hx hrep
      rw [hrep]
      have hsumm : Summable (fun p : ℕ × ℕ => term_p p x) :=
        Summable.of_norm_bounded (hsum_0.mul_left MΔ') fun p => hterm_bd p x hx
      rw [hsumm.tsum_prod]
      dsimp only [term_p]
      rw [← tsum_mul_right]
      refine tsum_congr fun n₁ => ?_
      rw [← tsum_mul_right, ← tsum_mul_right]
      exact tsum_congr fun n₂ => by ring
    rw [integral_congr_ae hae_wΔ, ← hswap] at hint_S1_zero
    -- Evaluate each term `∫_{S₁} term_p (n₁, n₂) = -B n₁ n₂ * (∫ η₁ s_{n₁}) * (∫ η₂ s_{n₂})`!
    have hterm_eval : ∀ p : ℕ × ℕ, ∫ x in S₁, term_p p x =
        -B p.1 p.2 *
          (∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
            sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 * η₁ y.1 * η₂ y.2) := fun p => by
      set μ := slabModeEig L p.1 p.2
      have hμ_pos : 0 < μ := slabModeEig_pos hL p.1 p.2
      -- 1D IBP on `[-L/2, L/2]` for `η₁, η₂` (vanishing with derivatives at `±L/2`):
      have hibp_1d : ∀ (η : ℝ → ℝ) (hη : ContDiff ℝ 2 η) (a b : ℝ),
          -L / 2 ≤ a → a < b → b ≤ L / 2 → (∀ t, t ≤ a ∨ b ≤ t → η t = 0) →
          ∀ k : ℕ, ∫ t in (-L / 2)..(L / 2), sineMode1D L k t * deriv (deriv η) t =
            -(Real.pi * ((k : ℝ) + 1) / L) ^ 2 *
              ∫ t in (-L / 2)..(L / 2), sineMode1D L k t * η t := by
        intro η hη a b ha hab hb hη0 k
        have hη_b : η (-L / 2) = 0 ∧ η (L / 2) = 0 := ⟨hη0 _ (Or.inl ha), hη0 _ (Or.inr hb)⟩
        have hder1 : ∀ t ∈ Set.uIcc (-L / 2) (L / 2),
            HasDerivAt (fun u => sineMode1D L k u * deriv η u - deriv (sineMode1D L k) u * η u)
              (sineMode1D L k t * deriv (deriv η) t +
                (Real.pi * ((k : ℝ) + 1) / L) ^ 2 * (sineMode1D L k t * η t)) t := fun t _ => by
          have hs1 : HasDerivAt (sineMode1D L k) (deriv (sineMode1D L k) t) t :=
            (hasDerivAt_sineMode1D L k t).deriv ▸ hasDerivAt_sineMode1D L k t
          have hs2 : HasDerivAt (deriv (sineMode1D L k))
              (-(Real.pi * ((k : ℝ) + 1) / L) ^ 2 * sineMode1D L k t) t := by
            have heq : deriv (sineMode1D L k) = fun u =>
                Real.sqrt (2 / L) * (Real.pi * ((k : ℝ) + 1) / L) *
                  Real.cos (Real.pi * ((k : ℝ) + 1) / L * (u + L / 2)) :=
              funext fun u => (hasDerivAt_sineMode1D L k u).deriv
            rw [heq]; exact hasDerivAt_deriv_sineMode1D L k t
          have hη1 : HasDerivAt η (deriv η t) t := (hη.differentiable (by norm_num) t).hasDerivAt
          have hη2 : HasDerivAt (deriv η) (deriv (deriv η) t) t :=
            (((contDiff_succ_iff_deriv (n := 1)).mp hη).2.2.differentiable one_ne_zero t).hasDerivAt
          exact ((hs1.mul hη2).sub (hs2.mul hη1)).congr_deriv (by ring)
        have hc_η2 : Continuous (deriv (deriv η)) :=
          ((contDiff_succ_iff_deriv (n := 1)).mp hη).2.2.continuous_deriv (by norm_num)
        have hc_int : Continuous (fun t => sineMode1D L k t * deriv (deriv η) t +
            (Real.pi * ((k : ℝ) + 1) / L) ^ 2 * (sineMode1D L k t * η t)) :=
          ((contDiff_sineMode1D L k).continuous.mul hc_η2).add
            (continuous_const.mul ((contDiff_sineMode1D L k).continuous.mul hη.continuous))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder1
          (hc_int.intervalIntegrable _ _)
        rw [sineMode1D_pos_half hL, sineMode1D_neg_half, hη_b.1, hη_b.2] at hftc
        simp only [zero_mul, mul_zero, sub_self] at hftc
        have hi1 : IntervalIntegrable (fun t => sineMode1D L k t * deriv (deriv η) t)
            volume (-L / 2) (L / 2) :=
          ((contDiff_sineMode1D L k).continuous.mul hc_η2).intervalIntegrable _ _
        have hi2 : IntervalIntegrable (fun t => sineMode1D L k t * η t) volume (-L / 2) (L / 2) :=
          ((contDiff_sineMode1D L k).continuous.mul hη.continuous).intervalIntegrable _ _
        rw [intervalIntegral.integral_add hi1 (hi2.const_mul _),
          intervalIntegral.integral_const_mul] at hftc
        linarith
      -- 1D FTC in `t ∈ [R₁, L/2]`:
      have hftc_t : ∫ t in R₁..(L / 2),
          Real.sinh (μ * (L / 2 - t)) * (deriv (deriv χ) t - μ ^ 2 * χ t) = μ := by
        have hder : ∀ t ∈ Set.uIcc R₁ (L / 2),
            HasDerivAt (fun u => Real.sinh (μ * (L / 2 - u)) * deriv χ u +
                μ * Real.cosh (μ * (L / 2 - u)) * χ u)
              (Real.sinh (μ * (L / 2 - t)) * (deriv (deriv χ) t - μ ^ 2 * χ t)) t := fun t _ => by
          have hlin : HasDerivAt (fun u => μ * (L / 2 - u)) (-μ) t := by
            have := ((hasDerivAt_id t).const_sub (L / 2)).const_mul μ
            exact this.congr_deriv (by ring)
          have hsh : HasDerivAt (fun u => Real.sinh (μ * (L / 2 - u)))
              (Real.cosh (μ * (L / 2 - t)) * (-μ)) t := hlin.sinh
          have hch : HasDerivAt (fun u => Real.cosh (μ * (L / 2 - u)))
              (Real.sinh (μ * (L / 2 - t)) * (-μ)) t := hlin.cosh
          have hχ1 : HasDerivAt χ (deriv χ t) t := (hχ_cd.differentiable (by norm_num) t).hasDerivAt
          have hχ2 : HasDerivAt (deriv χ) (deriv (deriv χ) t) t :=
            (((contDiff_succ_iff_deriv (n := 1)).mp hχ_cd).2.2.differentiable
              one_ne_zero t).hasDerivAt
          exact ((hsh.mul hχ2).add ((hch.const_mul μ).mul hχ1)).congr_deriv (by ring)
        have hc : Continuous (fun t =>
            Real.sinh (μ * (L / 2 - t)) * (deriv (deriv χ) t - μ ^ 2 * χ t)) :=
          (Real.continuous_sinh.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).mul
            ((((contDiff_succ_iff_deriv (n := 1)).mp hχ_cd).2.2.continuous_deriv (by norm_num)).sub
              (continuous_const.mul hχ_cd.continuous))
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _),
          sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, hχ_one, hχ_zero R₁ le_rfl,
          hχ'_zero R₁ le_rfl]
        ring
      -- Now evaluate `∫_{S₁} term_p p` via Fubini into 3 separable terms!
      have hsep_S1 : ∀ (f₀ f₁ f₂ : ℝ → ℝ), Continuous f₀ → Continuous f₁ → Continuous f₂ →
          ∫ x in S₁, f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
            (∫ t in R₁..(L / 2), f₀ t) * (∫ t in (-L / 2)..(L / 2), f₁ t) *
              (∫ t in (-L / 2)..(L / 2), f₂ t) := fun f₀ f₁ f₂ hf₀ hf₁ hf₂ => by
        have hint : IntegrableOn (S₁.indicator (fun x : R3 => f₀ (x 0) * f₁ (x 1) * f₂ (x 2)))
            (boxSetND b3 L) volume :=
          ((memLp_two_μBox3_of_continuous L
            (((hf₀.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
              (hf₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous)).mul
              (hf₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous))).integrable
            one_le_two).indicator hS₁_meas
        have hrew : ∫ x in S₁, f₀ (x 0) * f₁ (x 1) * f₂ (x 2) =
            ∫ x in boxSetND b3 L,
              S₁.indicator (fun z : R3 => f₀ (z 0) * f₁ (z 1) * f₂ (z 2)) x := by
          rw [integral_indicator hS₁_meas, Measure.restrict_restrict hS₁_meas,
            Set.inter_eq_left.mpr Set.inter_subset_left]
        rw [hrew, integral_boxSetND_fubini_x0 hint]
        have hinner : ∀ t ∈ Set.Ioc (-L / 2) (L / 2),
            ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
              S₁.indicator (fun z : R3 => f₀ (z 0) * f₁ (z 1) * f₂ (z 2))
                (WithLp.toLp 2 ![t, y.1, y.2]) =
            (Set.Ioc R₁ (L / 2)).indicator
              (fun s => f₀ s * ((∫ u in (-L / 2)..(L / 2), f₁ u) *
                (∫ u in (-L / 2)..(L / 2), f₂ u))) t := fun t ht => by
          by_cases ht1 : R₁ < t
          · rw [Set.indicator_of_mem (⟨ht1, ht.2⟩ : t ∈ Set.Ioc R₁ (L / 2))]
            have hcongr : ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
                S₁.indicator (fun z : R3 => f₀ (z 0) * f₁ (z 1) * f₂ (z 2))
                  (WithLp.toLp 2 ![t, y.1, y.2]) =
                ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
                  f₀ t * (f₁ y.1 * f₂ y.2) := by
              refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun y hy => ?_
              have hpt : WithLp.toLp 2 ![t, y.1, y.2] ∈ S₁ := by
                refine ⟨fun j => ?_, ht1⟩
                rw [show ⟪b3 j, WithLp.toLp 2 ![t, y.1, y.2]⟫ =
                  (WithLp.toLp 2 ![t, y.1, y.2] : R3) j by
                    simp [b3, EuclideanSpace.inner_single_left]]
                fin_cases j
                · exact ht
                · exact hy.1
                · exact hy.2
              rw [Set.indicator_of_mem hpt]; change f₀ t * f₁ y.1 * f₂ y.2 = _; ring
            rw [hcongr, integral_const_mul, Measure.volume_eq_prod, ← Measure.prod_restrict,
              integral_prod_mul,
              ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2),
              ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
          · rw [Set.indicator_of_notMem (fun h : t ∈ Set.Ioc R₁ (L / 2) => ht1 h.1)]
            refine setIntegral_eq_zero_of_forall_eq_zero fun y _ =>
              Set.indicator_of_notMem (fun h : WithLp.toLp 2 ![t, y.1, y.2] ∈ S₁ => ht1 h.2) _
        rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left (by dsimp only [R₁]; linarith)),
          integral_mul_const, ← intervalIntegral.integral_of_le hR₁_lt.le]
        ring
      have hsplit_p : term_p p = fun x =>
          ((A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * deriv (deriv χ) (x 0))) *
              (sineMode1D L p.1 (x 1) * η₁ (x 1)) * (sineMode1D L p.2 (x 2) * η₂ (x 2))) +
          ((A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * χ (x 0))) *
              (sineMode1D L p.1 (x 1) * deriv (deriv η₁) (x 1)) *
              (sineMode1D L p.2 (x 2) * η₂ (x 2))) +
          ((A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * χ (x 0))) *
              (sineMode1D L p.1 (x 1) * η₁ (x 1)) *
              (sineMode1D L p.2 (x 2) * deriv (deriv η₂) (x 2))) :=
        funext fun x => by dsimp only [term_p, Δφ]; ring
      have hc_sh : Continuous (fun t : ℝ => Real.sinh (μ * (L / 2 - t))) := by fun_prop
      have hc_χ2 := ((contDiff_succ_iff_deriv (n := 1)).mp hχ_cd).2.2.continuous_deriv (by norm_num)
      have hc_η12 := ((contDiff_succ_iff_deriv (n := 1)).mp hη₁).2.2.continuous_deriv (by norm_num)
      have hc_η22 := ((contDiff_succ_iff_deriv (n := 1)).mp hη₂).2.2.continuous_deriv (by norm_num)
      have hint_a : IntegrableOn (fun x : R3 =>
          (A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * deriv (deriv χ) (x 0))) *
            (sineMode1D L p.1 (x 1) * η₁ (x 1)) * (sineMode1D L p.2 (x 2) * η₂ (x 2))) S₁ volume :=
        IntegrableOn.mono_set ((memLp_two_μBox3_of_continuous L (by
          have c0 : Continuous (fun x : R3 => A p.1 p.2 *
              (Real.sinh (μ * (L / 2 - x 0)) * deriv (deriv χ) (x 0))) :=
            continuous_const.mul
              ((hc_sh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
              (hc_χ2.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))
          have c1 : Continuous (fun x : R3 => sineMode1D L p.1 (x 1) * η₁ (x 1)) :=
            ((contDiff_sineMode1D L p.1).continuous.mul hη₁.continuous).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
          have c2 : Continuous (fun x : R3 => sineMode1D L p.2 (x 2) * η₂ (x 2)) :=
            ((contDiff_sineMode1D L p.2).continuous.mul hη₂.continuous).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
          exact (c0.mul c1).mul c2)).integrable one_le_two) Set.inter_subset_left
      have hint_b : IntegrableOn (fun x : R3 =>
          (A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * χ (x 0))) *
            (sineMode1D L p.1 (x 1) * deriv (deriv η₁) (x 1)) *
            (sineMode1D L p.2 (x 2) * η₂ (x 2))) S₁ volume :=
        IntegrableOn.mono_set ((memLp_two_μBox3_of_continuous L (by
          have c0 : Continuous (fun x : R3 => A p.1 p.2 *
              (Real.sinh (μ * (L / 2 - x 0)) * χ (x 0))) :=
            continuous_const.mul
              ((hc_sh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
              (hχ_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))
          have c1 : Continuous (fun x : R3 => sineMode1D L p.1 (x 1) * deriv (deriv η₁) (x 1)) :=
            ((contDiff_sineMode1D L p.1).continuous.mul hc_η12).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
          have c2 : Continuous (fun x : R3 => sineMode1D L p.2 (x 2) * η₂ (x 2)) :=
            ((contDiff_sineMode1D L p.2).continuous.mul hη₂.continuous).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
          exact (c0.mul c1).mul c2)).integrable one_le_two) Set.inter_subset_left
      have hint_c : IntegrableOn (fun x : R3 =>
          (A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * χ (x 0))) *
            (sineMode1D L p.1 (x 1) * η₁ (x 1)) *
            (sineMode1D L p.2 (x 2) * deriv (deriv η₂) (x 2))) S₁ volume :=
        IntegrableOn.mono_set ((memLp_two_μBox3_of_continuous L (by
          have c0 : Continuous (fun x : R3 => A p.1 p.2 *
              (Real.sinh (μ * (L / 2 - x 0)) * χ (x 0))) :=
            continuous_const.mul
              ((hc_sh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).mul
              (hχ_cd.continuous.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous))
          have c1 : Continuous (fun x : R3 => sineMode1D L p.1 (x 1) * η₁ (x 1)) :=
            ((contDiff_sineMode1D L p.1).continuous.mul hη₁.continuous).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
          have c2 : Continuous (fun x : R3 => sineMode1D L p.2 (x 2) * deriv (deriv η₂) (x 2)) :=
            ((contDiff_sineMode1D L p.2).continuous.mul hc_η22).comp
              (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous
          exact (c0.mul c1).mul c2)).integrable one_le_two) Set.inter_subset_left
      have hint_ab : IntegrableOn (fun x : R3 =>
          (A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * deriv (deriv χ) (x 0))) *
            (sineMode1D L p.1 (x 1) * η₁ (x 1)) * (sineMode1D L p.2 (x 2) * η₂ (x 2)) +
          (A p.1 p.2 * (Real.sinh (μ * (L / 2 - x 0)) * χ (x 0))) *
            (sineMode1D L p.1 (x 1) * deriv (deriv η₁) (x 1)) *
            (sineMode1D L p.2 (x 2) * η₂ (x 2))) S₁ volume := hint_a.add hint_b
      rw [hsplit_p, integral_add hint_ab hint_c, integral_add hint_a hint_b,
        hsep_S1
          (fun t => A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * deriv (deriv χ) t))
          (fun t => sineMode1D L p.1 t * η₁ t)
          (fun t => sineMode1D L p.2 t * η₂ t)
          (continuous_const.mul (hc_sh.mul hc_χ2))
          ((contDiff_sineMode1D L p.1).continuous.mul hη₁.continuous)
          ((contDiff_sineMode1D L p.2).continuous.mul hη₂.continuous),
        hsep_S1
          (fun t => A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * χ t))
          (fun t => sineMode1D L p.1 t * deriv (deriv η₁) t)
          (fun t => sineMode1D L p.2 t * η₂ t)
          (continuous_const.mul (hc_sh.mul hχ_cd.continuous))
          ((contDiff_sineMode1D L p.1).continuous.mul hc_η12)
          ((contDiff_sineMode1D L p.2).continuous.mul hη₂.continuous),
        hsep_S1
          (fun t => A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * χ t))
          (fun t => sineMode1D L p.1 t * η₁ t)
          (fun t => sineMode1D L p.2 t * deriv (deriv η₂) t)
          (continuous_const.mul (hc_sh.mul hχ_cd.continuous))
          ((contDiff_sineMode1D L p.1).continuous.mul hη₁.continuous)
          ((contDiff_sineMode1D L p.2).continuous.mul hc_η22),
        hibp_1d η₁ hη₁ a₁ b₁ ha₁ h1 hb₁ hη₁_0 p.1,
        hibp_1d η₂ hη₂ a₂ b₂ ha₂ h2 hb₂ hη₂_0 p.2]
      have hcomb_t : (∫ t in R₁..(L / 2),
            A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * deriv (deriv χ) t)) -
          μ ^ 2 * (∫ t in R₁..(L / 2), A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * χ t)) =
          A p.1 p.2 * μ := by
        calc _ = A p.1 p.2 *
              ((∫ t in R₁..(L / 2), Real.sinh (μ * (L / 2 - t)) * deriv (deriv χ) t) -
                μ ^ 2 * ∫ t in R₁..(L / 2), Real.sinh (μ * (L / 2 - t)) * χ t) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]; ring
          _ = A p.1 p.2 * ∫ t in R₁..(L / 2),
                Real.sinh (μ * (L / 2 - t)) * (deriv (deriv χ) t - μ ^ 2 * χ t) := by
              congr 1
              have hi1 : IntervalIntegrable
                  (fun t => Real.sinh (μ * (L / 2 - t)) * deriv (deriv χ) t)
                  volume R₁ (L / 2) := (hc_sh.mul hc_χ2).intervalIntegrable _ _
              have hi2 : IntervalIntegrable
                  (fun t => μ ^ 2 * (Real.sinh (μ * (L / 2 - t)) * χ t))
                  volume R₁ (L / 2) :=
                (continuous_const.mul (hc_sh.mul hχ_cd.continuous)).intervalIntegrable _ _
              rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
              exact intervalIntegral.integral_congr fun t _ => by ring
          _ = A p.1 p.2 * μ := by rw [hftc_t]
      have hprod2 : ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
            sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 * η₁ y.1 * η₂ y.2 =
          (∫ t in (-L / 2)..(L / 2), sineMode1D L p.1 t * η₁ t) *
            (∫ t in (-L / 2)..(L / 2), sineMode1D L p.2 t * η₂ t) := by
        have hrew : (fun y : ℝ × ℝ =>
            sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 * η₁ y.1 * η₂ y.2) =
            fun y => (sineMode1D L p.1 y.1 * η₁ y.1) * (sineMode1D L p.2 y.2 * η₂ y.2) :=
          funext fun y => by ring
        rw [hrew, Measure.volume_eq_prod, ← Measure.prod_restrict,
          integral_prod_mul (f := fun t => sineMode1D L p.1 t * η₁ t)
            (g := fun t => sineMode1D L p.2 t * η₂ t),
          ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2),
          ← intervalIntegral.integral_of_le (by linarith : -L / 2 ≤ L / 2)]
      rw [hprod2]
      have hμ2 : μ ^ 2 = (Real.pi * ((p.1 : ℝ) + 1) / L) ^ 2 +
          (Real.pi * ((p.2 : ℝ) + 1) / L) ^ 2 := slabModeEig_sq p.1 p.2
      dsimp only [B]
      have hfactor :
          (∫ t in R₁..(L / 2), A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * deriv (deriv χ) t)) *
              (∫ t in (-L / 2)..(L / 2), sineMode1D L p.1 t * η₁ t) *
              (∫ t in (-L / 2)..(L / 2), sineMode1D L p.2 t * η₂ t) +
          (∫ t in R₁..(L / 2), A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * χ t)) *
              (-(Real.pi * ((p.1 : ℝ) + 1) / L) ^ 2 *
                ∫ t in (-L / 2)..(L / 2), sineMode1D L p.1 t * η₁ t) *
              (∫ t in (-L / 2)..(L / 2), sineMode1D L p.2 t * η₂ t) +
          (∫ t in R₁..(L / 2), A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * χ t)) *
              (∫ t in (-L / 2)..(L / 2), sineMode1D L p.1 t * η₁ t) *
              (-(Real.pi * ((p.2 : ℝ) + 1) / L) ^ 2 *
                ∫ t in (-L / 2)..(L / 2), sineMode1D L p.2 t * η₂ t) =
          ((∫ t in R₁..(L / 2), A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * deriv (deriv χ) t)) -
            μ ^ 2 * (∫ t in R₁..(L / 2), A p.1 p.2 * (Real.sinh (μ * (L / 2 - t)) * χ t))) *
            ((∫ t in (-L / 2)..(L / 2), sineMode1D L p.1 t * η₁ t) *
              (∫ t in (-L / 2)..(L / 2), sineMode1D L p.2 t * η₂ t)) := by
        rw [hμ2]; ring
      rw [hfactor, hcomb_t]; ring
    simp_rw [hterm_eval] at hint_S1_zero
    -- Swap `∑' p` back inside `∫_{(-L/2,L/2)²} h_norm y₁ y₂ * η₁ y₁ * η₂ y₂`!
    let K : Set ℝ := Set.Ioc (-L / 2) (L / 2)
    have hfinK2 : IsFiniteMeasure (volume.restrict (K ×ˢ K)) :=
      ⟨by rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
          Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
    let α_B : ℝ := 2 * r_h * Real.pi / L
    have hαB_pos : 0 < α_B := by dsimp only [α_B]; positivity
    have hsum_B : Summable (fun p : ℕ × ℕ =>
        (C_B * (2 / L)) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
          Real.exp (-α_B * ((p.2 : ℝ) + 1)))) :=
      ((summable_exp_neg_nat_succ hαB_pos).mul_of_nonneg (summable_exp_neg_nat_succ hαB_pos)
        (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
    obtain ⟨Mη, hMη⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      ((hη₁.continuous.comp continuous_fst).mul (hη₂.continuous.comp continuous_snd)).continuousOn
    let Mη' : ℝ := max Mη 0
    have hB_term_bd : ∀ (p : ℕ × ℕ) (y : ℝ × ℝ),
        ‖B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2‖ ≤
          (C_B * (2 / L)) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
            Real.exp (-α_B * ((p.2 : ℝ) + 1))) := fun p y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (by positivity)
      calc |B p.1 p.2| * |sineMode1D L p.1 y.1| * |sineMode1D L p.2 y.2|
          ≤ (C_B * Real.exp (-2 * r_h * (Real.pi * ((p.1 : ℝ) + 1) / L +
              Real.pi * ((p.2 : ℝ) + 1) / L))) *
              Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul (hB_decay p.1 p.2) (abs_sineMode1D_le p.1 y.1) (abs_nonneg _)
              (by positivity)) (abs_sineMode1D_le p.2 y.2) (abs_nonneg _) (by positivity)
        _ = C_B * (2 / L) * Real.exp (-2 * r_h * (Real.pi * ((p.1 : ℝ) + 1) / L +
              Real.pi * ((p.2 : ℝ) + 1) / L)) := by
            rw [mul_assoc, mul_assoc, hsq]; ring
        _ = C_B * (2 / L) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
              Real.exp (-α_B * ((p.2 : ℝ) + 1))) := by
            congr 1; rw [← Real.exp_add]; congr 1; dsimp only [α_B]; ring
    have hB_int : ∀ p : ℕ × ℕ, Integrable
        (fun y : ℝ × ℝ => B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 *
          η₁ y.1 * η₂ y.2) (volume.restrict (K ×ˢ K)) := fun p => by
      have hc : Continuous (fun y : ℝ × ℝ =>
          B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 * η₁ y.1 * η₂ y.2) :=
        ((((continuous_const.mul ((contDiff_sineMode1D L p.1).continuous.comp continuous_fst)).mul
          ((contDiff_sineMode1D L p.2).continuous.comp continuous_snd)).mul
          (hη₁.continuous.comp continuous_fst)).mul (hη₂.continuous.comp continuous_snd))
      exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
        (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
    have hB_sum_int : Summable (fun p : ℕ × ℕ =>
        ∫ y in K ×ˢ K, ‖B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 *
          η₁ y.1 * η₂ y.2‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun p => ?_) ((hsum_B.mul_left Mη').mul_right (volume (K ×ˢ K)).toReal)
      have hle := integral_mono_ae (hB_int p).norm
        (integrable_const (Mη' * ((C_B * (2 / L)) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
          Real.exp (-α_B * ((p.2 : ℝ) + 1))))))
        ((ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)).mono fun y hy => by
          have hηbd : ‖η₁ y.1 * η₂ y.2‖ ≤ Mη' :=
            (hMη y ⟨Set.Ioc_subset_Icc_self hy.1, Set.Ioc_subset_Icc_self hy.2⟩).trans
              (le_max_left _ _)
          have heq : ‖B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 * η₁ y.1 * η₂ y.2‖ =
              ‖B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2‖ * ‖η₁ y.1 * η₂ y.2‖ := by
            rw [← norm_mul]; congr 1; ring
          dsimp only
          rw [heq]
          calc _ ≤ ((C_B * (2 / L)) * (Real.exp (-α_B * ((p.1 : ℝ) + 1)) *
                Real.exp (-α_B * ((p.2 : ℝ) + 1)))) * Mη' :=
              mul_le_mul (hB_term_bd p y) hηbd (norm_nonneg _) (by positivity)
            _ = _ := by ring)
      rw [integral_const, Measure.real, smul_eq_mul, Measure.restrict_apply_univ] at hle
      linarith
    have hswap2 := integral_tsum_of_summable_integral_norm hB_int hB_sum_int
    have hpt_h : ∀ y : ℝ × ℝ, h_norm y.1 y.2 * η₁ y.1 * η₂ y.2 =
        ∑' p : ℕ × ℕ, B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 *
          η₁ y.1 * η₂ y.2 := fun y => by
      have hsm : Summable (fun p : ℕ × ℕ =>
          B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2) :=
        Summable.of_norm_bounded hsum_B fun p => hB_term_bd p y
      dsimp only [h_norm]
      have hprod : ∑' n₁ : ℕ, (∑' n₂ : ℕ, B n₁ n₂ * sineMode1D L n₂ y.2) * sineMode1D L n₁ y.1 =
          ∑' p : ℕ × ℕ, B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 := by
        rw [hsm.tsum_prod]
        refine tsum_congr fun n₁ => ?_
        rw [← tsum_mul_right]
        exact tsum_congr fun n₂ => by ring
      rw [hprod, ← tsum_mul_right, ← tsum_mul_right]
    have hneg_tsum : ∑' p : ℕ × ℕ,
        ∫ y in K ×ˢ K, B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 *
          η₁ y.1 * η₂ y.2 = 0 := by
      have hrew : (fun p : ℕ × ℕ => -B p.1 p.2 *
          ∫ y in K ×ˢ K, sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 * η₁ y.1 * η₂ y.2) =
          fun p => -(∫ y in K ×ˢ K, B p.1 p.2 * sineMode1D L p.1 y.1 * sineMode1D L p.2 y.2 *
            η₁ y.1 * η₂ y.2) := funext fun p => by
        rw [← integral_const_mul, ← integral_neg]
        refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) fun y _ => by ring
      rw [hrew, tsum_neg] at hint_S1_zero
      linarith
    simp_rw [hpt_h]
    rw [← hswap2, hneg_tsum]
  -- Step 3: Apply `sine_series_2D_vanish_of_rect_pair` to conclude `B = 0`, hence `A = 0`.
  have hB0 := sine_series_2D_vanish_of_rect_pair hL hrh_pos hCB_nn ha₁ h1 hb₁ ha₂ h2 hb₂
    hB_decay hpair_zero
  intro n₁ n₂
  have hb := hB0 n₁ n₂
  dsimp only [B] at hb
  have hne : -slabModeEig L n₁ n₂ ≠ 0 := neg_ne_zero.mpr (slabModeEig_pos hL n₁ n₂).ne'
  exact (mul_eq_zero.mp hb).resolve_left hne

/-- **Front-Slab Vanishing from Interior Sub-Box Vanishing (`AH65` Overlap Propagation Engine):**
if `w ∈ H¹₀(Q_L)` is weakly harmonic on the front slab `S₀ = {x ∈ Q_L | R₀ < x 0}` and vanishes
a.e. on ANY nonempty open sub-box `Ioo c₁ c₂ × Ioo a₁ b₁ × Ioo a₂ b₂` inside the inner sub-slab
`((R₀ + L/2)/2, L/2) × (-L/2, L/2)²`, then `w = 0` a.e. on the ENTIRE front slab `S₀`! -/
theorem front_slab_vanish_of_subbox_zero {L R₀ c₁ c₂ a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (hc₁ : (R₀ + L / 2) / 2 ≤ c₁) (hc : c₁ < c₂) (hc₂ : c₂ ≤ L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0)
    (hzero : ∀ᵐ x ∂(volume.restrict
        {x : R3 | x 0 ∈ Set.Ioo c₁ c₂ ∧ x 1 ∈ Set.Ioo a₁ b₁ ∧ x 2 ∈ Set.Ioo a₂ b₂}),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | R₀ < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by
  let R₁ : ℝ := (R₀ + L / 2) / 2
  let δ : ℝ := L / 2 - R₀
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  obtain ⟨A, C_A, hCA_nn, hA_decay, _, hS1_rep, hvan_all⟩ :=
    slab_harmonic_front_series_rep hL hR₀_lo hR₀_hi hw hharm
  refine hvan_all ?_
  let Bbox : Set R3 := {x : R3 | x 0 ∈ Set.Ioo c₁ c₂ ∧ x 1 ∈ Set.Ioo a₁ b₁ ∧ x 2 ∈ Set.Ioo a₂ b₂}
  let S₁ : Set R3 := boxSetND b3 L ∩ {x : R3 | R₁ < x 0}
  have hBbox_sub : Bbox ⊆ S₁ := fun x hx => by
    refine ⟨fun j => ?_, lt_of_le_of_lt hc₁ hx.1.1⟩
    rw [show ⟪b3 j, x⟫ = x j by simp [b3, EuclideanSpace.inner_single_left]]
    fin_cases j
    · exact ⟨lt_of_le_of_lt (by linarith) hx.1.1, le_trans hx.1.2.le hc₂⟩
    · exact ⟨lt_of_le_of_lt ha₁ hx.2.1.1, le_trans hx.2.1.2.le hb₁⟩
    · exact ⟨lt_of_le_of_lt ha₂ hx.2.2.1, le_trans hx.2.2.2.le hb₂⟩
  have hBbox_open : IsOpen Bbox :=
    ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous)))
  let ser0 : R3 → ℝ := fun x =>
    ∑' n₁ : ℕ, (∑' n₂ : ℕ, A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
      sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1)
  have hser0_ae : ∀ᵐ x ∂(volume.restrict Bbox), ser0 x = 0 := by
    filter_upwards [hzero, ae_mono (Measure.restrict_mono hBbox_sub le_rfl) hS1_rep]
      with x hz hrep
    dsimp only [ser0]
    rw [← hrep, hz]
  -- Continuity of `ser0` on `Bbox` (uniform exponential convergence on `[c₁, c₂] × ℝ²`!)
  let α_s : ℝ := (1 / 4) * δ * Real.pi / (L * Real.sqrt 2)
  have hαs_pos : 0 < α_s := by dsimp only [α_s]; positivity
  have hsum_0 : Summable (fun p : ℕ × ℕ =>
      (C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
        Real.exp (-α_s * ((p.2 : ℝ) + 1)))) :=
    ((summable_exp_neg_nat_succ hαs_pos).mul_of_nonneg (summable_exp_neg_nat_succ hαs_pos)
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).mul_left _
  have hser0_cont : ContinuousOn ser0 Bbox := by
    have hbd_B : ∀ (p : ℕ × ℕ) (x : Bbox),
        ‖A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - (x : R3) 0)) *
          sineMode1D L p.1 ((x : R3) 1) * sineMode1D L p.2 ((x : R3) 2)‖ ≤
        (C_A * (2 / L)) * (Real.exp (-α_s * ((p.1 : ℝ) + 1)) *
          Real.exp (-α_s * ((p.2 : ℝ) + 1))) := fun p ⟨x, hx⟩ => by
      have hx0 : R₁ ≤ x 0 ∧ x 0 ≤ L / 2 := ⟨le_trans hc₁ hx.1.1.le, le_trans hx.1.2.le hc₂⟩
      have hdt : 0 ≤ L / 2 - x 0 ∧ L / 2 - x 0 ≤ δ / 2 :=
        ⟨by linarith, by dsimp only [R₁, δ] at hx0 ⊢; linarith⟩
      have hsinh_le : |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| ≤
          Real.exp ((1 / 2) * slabModeEig L p.1 p.2 * δ) := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr
          (mul_nonneg (slabModeEig_pos hL p.1 p.2).le hdt.1)), Real.sinh_eq]
        have h1 := Real.exp_le_exp.mpr (show slabModeEig L p.1 p.2 * (L / 2 - x 0) ≤
          (1 / 2) * slabModeEig L p.1 p.2 * δ by nlinarith [slabModeEig_pos hL p.1 p.2])
        linarith [Real.exp_pos (-(slabModeEig L p.1 p.2 * (L / 2 - x 0))),
          Real.exp_pos ((1 / 2) * slabModeEig L p.1 p.2 * δ)]
      have hser_bd : Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) ≤
          Real.exp (-α_s * ((p.1 : ℝ) + 1)) * Real.exp (-α_s * ((p.2 : ℝ) + 1)) := by
        rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hge := slabModeEig_ge_sum hL p.1 p.2
        have hmul := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 1 / 4)) hδ.le
        have hid : (1 / 4) * ((Real.pi * ((p.1 : ℝ) + 1) / L + Real.pi * ((p.2 : ℝ) + 1) / L) /
            Real.sqrt 2) * δ = α_s * ((p.1 : ℝ) + 1) + α_s * ((p.2 : ℝ) + 1) := by
          dsimp only [α_s]; ring
        linarith
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      have hsq : Real.sqrt (2 / L) * Real.sqrt (2 / L) = 2 / L :=
        Real.mul_self_sqrt (by positivity)
      have hA_sinh : |A p.1 p.2| * |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| ≤
          C_A * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) := by
        calc _ ≤ (C_A * Real.exp (-(3 / 4) * slabModeEig L p.1 p.2 * δ)) *
                Real.exp ((1 / 2) * slabModeEig L p.1 p.2 * δ) :=
              mul_le_mul (hA_decay p.1 p.2) hsinh_le (abs_nonneg _) (by positivity)
          _ = C_A * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) := by
              rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      calc |A p.1 p.2| * |Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - x 0))| *
            |sineMode1D L p.1 (x 1)| * |sineMode1D L p.2 (x 2)|
          ≤ (C_A * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ)) *
              Real.sqrt (2 / L) * Real.sqrt (2 / L) :=
            mul_le_mul (mul_le_mul hA_sinh (abs_sineMode1D_le p.1 (x 1)) (abs_nonneg _)
              (by positivity)) (abs_sineMode1D_le p.2 (x 2)) (abs_nonneg _) (by positivity)
        _ = C_A * (2 / L) * Real.exp (-(1 / 4) * slabModeEig L p.1 p.2 * δ) := by
            rw [mul_assoc, mul_assoc, hsq]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hser_bd (by positivity)
    rw [continuousOn_iff_continuous_domRestrict]
    have hrew : Bbox.domRestrict ser0 = fun x : Bbox =>
        ∑' p : ℕ × ℕ, A p.1 p.2 * Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - (x : R3) 0)) *
          sineMode1D L p.1 ((x : R3) 1) * sineMode1D L p.2 ((x : R3) 2) := funext fun x => by
      have hsm := Summable.of_norm_bounded hsum_0 fun p => hbd_B p x
      change ser0 x.1 = _
      dsimp only [ser0]; rw [hsm.tsum_prod]
      refine tsum_congr fun n₁ => ?_
      rw [← tsum_mul_right]; exact tsum_congr fun n₂ => by ring
    rw [hrew]
    refine continuous_tsum (fun p => by
      have c0 : Continuous (fun x : Bbox => A p.1 p.2 *
          Real.sinh (slabModeEig L p.1 p.2 * (L / 2 - (x : R3) 0))) := by fun_prop
      have c1 : Continuous (fun x : Bbox => sineMode1D L p.1 ((x : R3) 1)) :=
        (contDiff_sineMode1D L p.1).continuous.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp continuous_subtype_val)
      have c2 : Continuous (fun x : Bbox => sineMode1D L p.2 ((x : R3) 2)) :=
        (contDiff_sineMode1D L p.2).continuous.comp
          ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val)
      exact (c0.mul c1).mul c2) hsum_0 hbd_B
  -- A continuous function that is `0` a.e. on an open set `Bbox` is identically `0` on `Bbox`!
  have hser0_all : ∀ x ∈ Bbox, ser0 x = 0 := by
    intro x hx
    by_contra hne
    have hopen_nz : IsOpen (Bbox ∩ {y : R3 | ser0 y ≠ 0}) := by
      rw [isOpen_iff_mem_nhds]
      intro y ⟨hyB, hynz⟩
      have hc : ContinuousAt ser0 y := hser0_cont.continuousAt (hBbox_open.mem_nhds hyB)
      exact Filter.inter_mem (hBbox_open.mem_nhds hyB)
        (hc.preimage_mem_nhds (isOpen_ne.mem_nhds hynz))
    have hmem : x ∈ Bbox ∩ {y : R3 | ser0 y ≠ 0} := ⟨hx, hne⟩
    have hpos : 0 < volume (Bbox ∩ {y : R3 | ser0 y ≠ 0}) :=
      hopen_nz.measure_pos volume ⟨x, hmem⟩
    have hzero_m : volume (Bbox ∩ {y : R3 | ser0 y ≠ 0}) = 0 := by
      have hle : volume (Bbox ∩ {y : R3 | ser0 y ≠ 0}) ≤
          (volume.restrict Bbox) {y : R3 | ser0 y ≠ 0} := by
        have heq : (volume.restrict Bbox) (Bbox ∩ {y : R3 | ser0 y ≠ 0}) =
            volume (Bbox ∩ {y : R3 | ser0 y ≠ 0}) := by
          rw [Measure.restrict_apply hopen_nz.measurableSet, Set.inter_right_comm, Set.inter_self]
        rw [← heq]
        exact measure_mono Set.inter_subset_right
      exact le_antisymm (hle.trans_eq hser0_ae) bot_le
    exact hpos.ne' hzero_m
  -- Fix `t₀ = (c₁ + c₂) / 2 ∈ (c₁, c₂) ⊂ (R₁, L/2)` and apply `sine_series_2D_vanish_of_rect`!
  let t₀ : ℝ := (c₁ + c₂) / 2
  have ht₀_in : t₀ ∈ Set.Ioo c₁ c₂ := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  have ht₀_lt : t₀ < L / 2 := lt_of_lt_of_le ht₀_in.2 hc₂
  let r₀ : ℝ := (1 / 8) * δ / Real.sqrt 2
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  let D : ℕ → ℕ → ℝ := fun n₁ n₂ => A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t₀))
  have hD_decay : ∀ n₁ n₂ : ℕ, |D n₁ n₂| ≤
      C_A * Real.exp (-2 * r₀ * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L)) :=
    fun n₁ n₂ => by
      have ht0_ge : R₁ ≤ t₀ := le_trans hc₁ ht₀_in.1.le
      have hdt : 0 ≤ L / 2 - t₀ ∧ L / 2 - t₀ ≤ δ / 2 :=
        ⟨by linarith, by dsimp only [R₁, δ] at ht0_ge ⊢; linarith⟩
      have hsinh_le : |Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t₀))| ≤
          Real.exp ((1 / 2) * slabModeEig L n₁ n₂ * δ) := by
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr
          (mul_nonneg (slabModeEig_pos hL n₁ n₂).le hdt.1)), Real.sinh_eq]
        have h1 := Real.exp_le_exp.mpr (show slabModeEig L n₁ n₂ * (L / 2 - t₀) ≤
          (1 / 2) * slabModeEig L n₁ n₂ * δ by nlinarith [slabModeEig_pos hL n₁ n₂])
        linarith [Real.exp_pos (-(slabModeEig L n₁ n₂ * (L / 2 - t₀))),
          Real.exp_pos ((1 / 2) * slabModeEig L n₁ n₂ * δ)]
      have hge := slabModeEig_ge_sum hL n₁ n₂
      have hid : 2 * r₀ * (Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) =
          (1 / 4) * ((Real.pi * ((n₁ : ℝ) + 1) / L + Real.pi * ((n₂ : ℝ) + 1) / L) /
            Real.sqrt 2) * δ := by dsimp only [r₀]; ring
      dsimp only [D]
      rw [abs_mul]
      calc |A n₁ n₂| * |Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t₀))|
          ≤ (C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * δ)) *
              Real.exp ((1 / 2) * slabModeEig L n₁ n₂ * δ) :=
            mul_le_mul (hA_decay n₁ n₂) hsinh_le (abs_nonneg _) (by positivity)
        _ = C_A * Real.exp (-(1 / 4) * slabModeEig L n₁ n₂ * δ) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        _ ≤ C_A * Real.exp (-2 * r₀ * (Real.pi * ((n₁ : ℝ) + 1) / L +
              Real.pi * ((n₂ : ℝ) + 1) / L)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
              have hmul := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 1 / 4)) hδ.le
              linarith)) hCA_nn
  have hD_van : ∀ y₁ ∈ Set.Ioo a₁ b₁, ∀ y₂ ∈ Set.Ioo a₂ b₂,
      ∑' n₁ : ℕ, (∑' n₂ : ℕ, D n₁ n₂ * sineMode1D L n₂ y₂) * sineMode1D L n₁ y₁ = 0 :=
    fun y₁ hy₁ y₂ hy₂ => hser0_all (WithLp.toLp 2 ![t₀, y₁, y₂]) ⟨ht₀_in, hy₁, hy₂⟩
  have hD0 := sine_series_2D_vanish_of_rect hL hr₀_pos hCA_nn h1 h2 hD_decay hD_van
  intro n₁ n₂
  have h0 := hD0 n₁ n₂
  dsimp only [D] at h0
  have hsh_pos : 0 < Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - t₀)) :=
    Real.sinh_pos_iff.mpr (mul_pos (slabModeEig_pos hL n₁ n₂) (by linarith))
  exact (mul_eq_zero.mp h0).resolve_right hsh_pos.ne'

/-- Signed coordinate-permutation linear isometry `faceIso j σ : R3 ≃ₗᵢ[ℝ] R3` mapping the
canonical front slab `{x 0 > R₀}` onto the `(j, σ)` face slab `{sgn(σ) * x j > R₀}`. -/
noncomputable def faceIso (j : Fin 3) (σ : Bool) : R3 ≃ₗᵢ[ℝ] R3 :=
  let perm : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  let s : Fin 3 → ℝ := fun k => if k = 0 ∧ !σ then -1 else 1
  have hs_sq : ∀ k, s k * s k = 1 := fun k => by dsimp only [s]; split_ifs <;> norm_num
  have hs_abs : ∀ k, |s k| = 1 := fun k => by dsimp only [s]; split_ifs <;> norm_num
  { toFun := fun x => WithLp.toLp 2 (fun k => s (perm k) * x (perm k))
    invFun := fun y => WithLp.toLp 2 (fun k => s k * y (perm k))
    left_inv := fun x => by
      ext k
      change s k * (s (perm (perm k)) * x (perm (perm k))) = x k
      have hperm : perm (perm k) = k := Equiv.swap_apply_self 0 j k
      rw [hperm, ← mul_assoc, hs_sq, one_mul]
    right_inv := fun y => by
      ext k
      change s (perm k) * (s (perm k) * y (perm (perm k))) = y k
      have hperm : perm (perm k) = k := Equiv.swap_apply_self 0 j k
      rw [hperm, ← mul_assoc, hs_sq, one_mul]
    map_add' := fun x y => by ext k; simp [mul_add]
    map_smul' := fun c x => by ext k; simp; ring
    norm_map' := fun x => by
      change ‖(WithLp.toLp 2 (fun k => s (perm k) * x (perm k)) : R3)‖ = ‖x‖
      have hsq : ‖(WithLp.toLp 2 (fun k => s (perm k) * x (perm k)) : R3)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        have hterm : ∀ k : Fin 3, ‖s (perm k) * x (perm k)‖ ^ 2 = ‖x (perm k)‖ ^ 2 := fun k => by
          rw [norm_mul, Real.norm_eq_abs, hs_abs, one_mul]
        change ∑ k : Fin 3, ‖s (perm k) * x (perm k)‖ ^ 2 = ∑ k : Fin 3, ‖x k‖ ^ 2
        simp_rw [hterm]
        exact Equiv.sum_comp perm (fun k => ‖x k‖ ^ 2)
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun k => s (perm k) * x (perm k)) : R3),
        norm_nonneg x] }

theorem faceIso_apply (j : Fin 3) (σ : Bool) (x : R3) (k : Fin 3) :
    faceIso j σ x k =
      (if Equiv.swap 0 j k = 0 ∧ !σ then (-1 : ℝ) else 1) * x (Equiv.swap 0 j k) := rfl

theorem faceIso_symm_apply (j : Fin 3) (σ : Bool) (y : R3) (k : Fin 3) :
    (faceIso j σ).symm y k =
      (if k = 0 ∧ !σ then (-1 : ℝ) else 1) * y (Equiv.swap 0 j k) := rfl

/-- Any continuous function satisfying `VanishesBoxBdryR L φ` vanishes on the entire closed
boundary `∂([-L/2, L/2]³)`. -/
theorem vanishes_closedBoxBdry_of_vanishesBoxBdryR {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ}
    (hcont : Continuous φ) (hbdry : VanishesBoxBdryR L φ) :
    ∀ p : R3, (∃ i : Fin 3, p i = L / 2 ∨ p i = -L / 2) →
      (∀ k : Fin 3, p k ∈ Set.Icc (-L / 2) (L / 2)) → φ p = 0 := by
  intro p ⟨i, hi⟩ hbox
  let seq : ℕ → R3 := fun n => WithLp.toLp 2 (fun k : Fin 3 =>
    if k = i then p i else (1 - 1 / ((n : ℝ) + 2)) * p k)
  have hseq : Tendsto seq atTop (𝓝 p) := by
    have hpi : Tendsto (fun n : ℕ => fun k : Fin 3 =>
        if k = i then p i else (1 - 1 / ((n : ℝ) + 2)) * p k) atTop (𝓝 (WithLp.ofLp p)) := by
      refine tendsto_pi_nhds.mpr fun k => ?_
      by_cases hki : k = i
      · subst hki; simp
      · simp only [hki, ↓reduceIte]
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have hsh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          refine hsh.congr fun n => ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        have h2 : Tendsto (fun n : ℕ => (1 - 1 / ((n : ℝ) + 2)) * p k) atTop
            (𝓝 ((1 - 0) * p k)) := (tendsto_const_nhds.sub h1).mul_const (p k)
        simpa [sub_zero, one_mul] using h2
    have hcont_lp : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → R3) := PiLp.continuous_toLp 2 _
    exact hcont_lp.continuousAt.tendsto.comp hpi
  have h0n : ∀ n : ℕ, φ (seq n) = 0 := fun n => by
    let y' : Fin 2 → ℝ := fun a => seq n (i.succAbove a)
    have hy' : y' ∈ boxCube 2 L := fun a _ => by
      have hne : i.succAbove a ≠ i := Fin.succAbove_ne i a
      have hval : y' a = (1 - 1 / ((n : ℝ) + 2)) * p (i.succAbove a) := by
        dsimp only [y', seq]; simp [hne]
      rw [hval]
      have hfrac_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      have hfrac_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by
        rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]; linarith
      have hpk := hbox (i.succAbove a)
      exact ⟨by nlinarith [hpk.1, hpk.2], by nlinarith [hpk.1, hpk.2]⟩
    have hpt_eq : seq n = boxPoint b3 i (p i) y' := by
      ext q
      by_cases hqi : q = i
      · subst hqi
        have h := boxPoint_inner_same b3 q (p q) y'
        rw [show ⟪b3 q, boxPoint b3 q (p q) y'⟫ = boxPoint b3 q (p q) y' q by
          simp [b3, EuclideanSpace.inner_single_left]] at h
        rw [h]; dsimp only [seq]; simp
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hqi
        have h := boxPoint_inner_succAbove b3 i (p i) y' a
        rw [show ⟪b3 (i.succAbove a), boxPoint b3 i (p i) y'⟫ =
          boxPoint b3 i (p i) y' (i.succAbove a) by
          simp [b3, EuclideanSpace.inner_single_left]] at h
        rw [h]
    rw [hpt_eq]
    rcases hi with hp | hn
    · rw [hp]; exact (hbdry i y' hy').1
    · rw [hn]; exact (hbdry i y' hy').2
  exact tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hseq)
    (tendsto_const_nhds.congr fun n => (h0n n).symm)

theorem vanishesBoxBdryR_comp_faceIso_symm {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool)
    {φ : R3 → ℝ} (hcont : Continuous φ) (hbdry : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (φ ∘ (faceIso j σ).symm) := fun m y hy => by
  let perm : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  have hpt_bdry : ∀ (r : ℝ), (r = L / 2 ∨ r = -L / 2) →
      (∃ i : Fin 3, ((faceIso j σ).symm (boxPoint b3 m r y)) i = L / 2 ∨
          ((faceIso j σ).symm (boxPoint b3 m r y)) i = -L / 2) ∧
      (∀ i : Fin 3, ((faceIso j σ).symm (boxPoint b3 m r y)) i ∈ Set.Icc (-L / 2) (L / 2)) :=
    fun r hr => by
      have hcoord : ∀ q : Fin 3, boxPoint b3 m r y q ∈ Set.Icc (-L / 2) (L / 2) := fun q => by
        by_cases hqm : q = m
        · subst hqm
          have h := boxPoint_inner_same b3 q r y
          rw [show ⟪b3 q, boxPoint b3 q r y⟫ = boxPoint b3 q r y q by
            simp [b3, EuclideanSpace.inner_single_left]] at h
          rw [h]; rcases hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hqm
          have h := boxPoint_inner_succAbove b3 m r y a
          rw [show ⟪b3 (m.succAbove a), boxPoint b3 m r y⟫ =
            boxPoint b3 m r y (m.succAbove a) by
            simp [b3, EuclideanSpace.inner_single_left]] at h
          rw [h]; exact Set.Ioc_subset_Icc_self (hy a trivial)
      have hsame : boxPoint b3 m r y m = r := by
        have h := boxPoint_inner_same b3 m r y
        rwa [show ⟪b3 m, boxPoint b3 m r y⟫ = boxPoint b3 m r y m by
          simp [b3, EuclideanSpace.inner_single_left]] at h
      refine ⟨⟨perm m, ?_⟩, fun i => ?_⟩
      · rw [faceIso_symm_apply, Equiv.swap_apply_self, hsame]
        split_ifs
        · rcases hr with rfl | rfl
          · right; ring
          · left; ring
        · rcases hr with rfl | rfl
          · left; ring
          · right; ring
      · rw [faceIso_symm_apply]
        have hi := hcoord (perm i)
        split_ifs
        · exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
        · exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  exact ⟨vanishes_closedBoxBdry_of_vanishesBoxBdryR hL hcont hbdry _
      (hpt_bdry (L / 2) (Or.inl rfl)).1 (hpt_bdry (L / 2) (Or.inl rfl)).2,
    vanishes_closedBoxBdry_of_vanishesBoxBdryR hL hcont hbdry _
      (hpt_bdry (-L / 2) (Or.inr rfl)).1 (hpt_bdry (-L / 2) (Or.inr rfl)).2⟩

theorem vanishesBoxBdryR_comp_faceIso {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool)
    {φ : R3 → ℝ} (hcont : Continuous φ) (hbdry : VanishesBoxBdryR L φ) :
    VanishesBoxBdryR L (φ ∘ faceIso j σ) := fun m y hy => by
  let perm : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  have hpt_bdry : ∀ (r : ℝ), (r = L / 2 ∨ r = -L / 2) →
      (∃ i : Fin 3, (faceIso j σ (boxPoint b3 m r y)) i = L / 2 ∨
          (faceIso j σ (boxPoint b3 m r y)) i = -L / 2) ∧
      (∀ i : Fin 3, (faceIso j σ (boxPoint b3 m r y)) i ∈ Set.Icc (-L / 2) (L / 2)) :=
    fun r hr => by
      have hcoord : ∀ q : Fin 3, boxPoint b3 m r y q ∈ Set.Icc (-L / 2) (L / 2) := fun q => by
        by_cases hqm : q = m
        · subst hqm
          have h := boxPoint_inner_same b3 q r y
          rw [show ⟪b3 q, boxPoint b3 q r y⟫ = boxPoint b3 q r y q by
            simp [b3, EuclideanSpace.inner_single_left]] at h
          rw [h]; rcases hr with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
        · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hqm
          have h := boxPoint_inner_succAbove b3 m r y a
          rw [show ⟪b3 (m.succAbove a), boxPoint b3 m r y⟫ =
            boxPoint b3 m r y (m.succAbove a) by
            simp [b3, EuclideanSpace.inner_single_left]] at h
          rw [h]; exact Set.Ioc_subset_Icc_self (hy a trivial)
      have hsame : boxPoint b3 m r y m = r := by
        have h := boxPoint_inner_same b3 m r y
        rwa [show ⟪b3 m, boxPoint b3 m r y⟫ = boxPoint b3 m r y m by
          simp [b3, EuclideanSpace.inner_single_left]] at h
      refine ⟨⟨perm m, ?_⟩, fun i => ?_⟩
      · rw [faceIso_apply, Equiv.swap_apply_self, hsame]
        split_ifs
        · rcases hr with rfl | rfl
          · right; ring
          · left; ring
        · rcases hr with rfl | rfl
          · left; ring
          · right; ring
      · rw [faceIso_apply]
        have hi := hcoord (perm i)
        split_ifs
        · exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
        · exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  exact ⟨vanishes_closedBoxBdry_of_vanishesBoxBdryR hL hcont hbdry _
      (hpt_bdry (L / 2) (Or.inl rfl)).1 (hpt_bdry (L / 2) (Or.inl rfl)).2,
    vanishes_closedBoxBdry_of_vanishesBoxBdryR hL hcont hbdry _
      (hpt_bdry (-L / 2) (Or.inr rfl)).1 (hpt_bdry (-L / 2) (Or.inr rfl)).2⟩

/-- `faceIso j σ` preserves the cube measure `μBox3 L`. -/
theorem measurePreserving_faceIso {L : ℝ} (j : Fin 3) (σ : Bool) :
    MeasurePreserving (faceIso j σ) (μBox3 L) (μBox3 L) := by
  let openBox : Set R3 := {x : R3 | ∀ k : Fin 3, -L / 2 < x k ∧ x k < L / 2}
  have hopen_meas : MeasurableSet openBox := by
    have heq : openBox = ⋂ k : Fin 3, {x : R3 | -L / 2 < x k} ∩ {x : R3 | x k < L / 2} := by
      ext x; simp [openBox]
    rw [heq]
    exact MeasurableSet.iInter fun k =>
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) k).continuous).measurableSet.inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) k).continuous continuous_const).measurableSet
  have hdiff0 : volume (boxSetND b3 L \ openBox) = 0 := by
    have hsub : boxSetND b3 L \ openBox ⊆ ⋃ k : Fin 3, {x : R3 | ⟪b3 k, x⟫ = L / 2} := by
      intro x ⟨hxb, hxo⟩
      simp only [openBox, Set.mem_ofPred_eq, not_forall, not_and_or, not_lt] at hxo
      obtain ⟨k, hk⟩ := hxo
      refine Set.mem_iUnion.mpr ⟨k, ?_⟩
      change ⟪b3 k, x⟫ = L / 2
      have hbk := hxb k
      rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]] at hbk ⊢
      rcases hk with hle | hge
      · exfalso; linarith [hbk.1]
      · exact le_antisymm hbk.2 hge
    refine measure_mono_null hsub (measure_iUnion_null fun k => ?_)
    have hfm : MeasurableSet {x : R3 | ⟪b3 k, x⟫ = L / 2} :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).measurableSet
    have hpre : boxCoordEquiv b3 ⁻¹' {x : R3 | ⟪b3 k, x⟫ = L / 2} =
        Set.univ.pi (fun m : Fin 3 => if m = k then {L / 2} else Set.univ) := by
      ext c; simp only [Set.mem_preimage, Set.mem_ofPred_eq, boxCoordEquiv_inner, Set.mem_univ_pi]
      constructor
      · intro h m; by_cases hmk : m = k <;> simp [hmk, h]
      · intro h; simpa using h k
    rw [← (measurePreserving_boxCoordEquiv b3).measure_preimage hfm.nullMeasurableSet, hpre,
      volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have hsub_open : openBox ⊆ boxSetND b3 L := fun x hx k => by
    rw [show ⟪b3 k, x⟫ = x k by simp [b3, EuclideanSpace.inner_single_left]]
    exact ⟨(hx k).1, (hx k).2.le⟩
  have hμ_eq : μBox3 L = volume.restrict openBox := by
    refine Measure.restrict_congr_set (MeasureTheory.ae_eq_set.mpr ⟨hdiff0, ?_⟩)
    rw [Set.sdiff_eq_empty.mpr hsub_open, measure_empty]
  have hpre_open : faceIso j σ ⁻¹' openBox = openBox := by
    ext x; simp only [Set.mem_preimage, openBox, Set.mem_ofPred_eq, faceIso_apply]
    constructor
    · intro h k
      have hk := h (Equiv.swap 0 j k)
      rw [Equiv.swap_apply_self] at hk
      split_ifs at hk <;> constructor <;> linarith [hk.1, hk.2]
    · intro h k
      have hk := h (Equiv.swap 0 j k)
      split_ifs <;> constructor <;> linarith [hk.1, hk.2]
  rw [hμ_eq]
  have hmp_vol : MeasurePreserving (faceIso j σ) volume volume :=
    (faceIso j σ).measurePreserving
  refine ⟨(faceIso j σ).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (faceIso j σ).continuous.measurable hs,
    Measure.restrict_apply ((faceIso j σ).continuous.measurable hs),
    Measure.restrict_apply hs]
  nth_rw 1 [← hpre_open]
  rw [← Set.preimage_inter,
    hmp_vol.measure_preimage (hs.inter hopen_meas).nullMeasurableSet]

/-- Pullback of `w ∈ H1Box3 L` along the cube-preserving symmetry `faceIso j σ`! -/
noncomputable def pullbackH1Face {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool) (w : H1Box3 L) :
    H1Box3 L := by
  let T := faceIso j σ
  let perm : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  let s : Fin 3 → ℝ := fun k => if k = 0 ∧ !σ then -1 else 1
  let J4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 4 =>
        Fin.cases (EuclideanSpace.proj (0 : Fin 4))
          (fun i : Fin 3 => s i • EuclideanSpace.proj (perm i).succ) k)
  let U : H1Ambient L := J4.compLpL 2 (μBox3 L)
    (Lp.compMeasurePreserving T (measurePreserving_faceIso j σ) w.1)
  refine ⟨U, fun φ hφ hφ_bdry k => ?_⟩
  let ψ : R3 → ℝ := φ ∘ T.symm
  have hψ_c2 : ContDiff ℝ 2 ψ :=
    hφ.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hψ_bdry : VanishesBoxBdryR L ψ :=
    vanishesBoxBdryR_comp_faceIso_symm hL j σ hφ.continuous hφ_bdry
  have hw_ibp := w.2 ψ hψ_c2 hψ_bdry (perm k)
  have hgrad_ψ : ∀ x : R3, gradVec ψ (T x) (perm k) = s k * gradVec φ x k := fun x => by
    unfold gradVec ψ
    have hf' : HasFDerivAt φ (fderiv ℝ φ x) (T.symm (T x)) := by
      rw [T.symm_apply_apply]; exact (hφ.differentiable (by norm_num) x).hasFDerivAt
    have hcomp := hf'.comp (T x)
      (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := T x))
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hT_single : T.symm (EuclideanSpace.single (perm k) (1 : ℝ)) =
        s k • EuclideanSpace.single k (1 : ℝ) := by
      ext m
      rw [faceIso_symm_apply]
      change (if m = 0 ∧ !σ then (-1 : ℝ) else 1) *
          (EuclideanSpace.single (perm k) (1 : ℝ)) (perm m) =
        s k * (EuclideanSpace.single k (1 : ℝ)) m
      have h1 : (EuclideanSpace.single (perm k) (1 : ℝ)) (perm m) =
          if perm m = perm k then 1 else 0 := by simp [eq_comm]
      have h2 : (EuclideanSpace.single k (1 : ℝ)) m = if m = k then 1 else 0 := by
        simp [eq_comm]
      rw [h1, h2]
      by_cases hmk : m = k
      · subst hmk; simp [s]
      · have hne : perm m ≠ perm k := fun h => hmk (perm.injective h)
        simp [hmk, hne]
    change fderiv ℝ φ x (T.symm (EuclideanSpace.single (perm k) (1 : ℝ))) = _
    rw [hT_single, map_smul, smul_eq_mul]
  have hdot_ibp : ∀ (v : EuclideanSpace ℝ (Fin 4)) (g : R3 → ℝ) (i : Fin 3) (z : R3),
      ⟪v, ibpTestVec g i z⟫ = v 0 * gradVec g z i + v i.succ * g z := fun v g i z => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_succ]
    simp only [star_trivial, ibpTestVec, WithLp.ofLp_toLp, ↓reduceIte, Fin.succ_ne_zero]
    congr 1
    · ring
    · rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro b _ hbi; simp [Fin.succ_inj.ne.mpr hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
  have hinner_eq : ⟪U, ibpTestLp L φ (hφ.of_le (by norm_num)) k⟫ =
      s k * ⟪w.1, ibpTestLp L ψ (hψ_c2.of_le (by norm_num)) (perm k)⟫ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def, ← integral_const_mul]
    have hmp := measurePreserving_faceIso (L := L) j σ
    have hcomp_int : ∫ x, s k * ⟪w.1 x, ibpTestLp L ψ (hψ_c2.of_le (by norm_num)) (perm k) x⟫
          ∂(μBox3 L) =
        ∫ x, s k * ⟪w.1 (T x), ibpTestLp L ψ (hψ_c2.of_le (by norm_num)) (perm k) (T x)⟫
          ∂(μBox3 L) :=
      (hmp.integral_comp T.toHomeomorph.measurableEmbedding (fun y => s k * ⟪w.1 y,
        ibpTestLp L ψ (hψ_c2.of_le (by norm_num)) (perm k) y⟫)).symm
    rw [hcomp_int]
    refine integral_congr_ae ?_
    have hae_comp := Lp.coeFn_compMeasurePreserving w.1 hmp
    have hae_J4 := J4.coeFn_compLpL (Lp.compMeasurePreserving T hmp w.1)
    have hae_ibp1 := (memLp_two_μBox3_of_continuous L
      (continuous_ibpTestVec (hφ.of_le (by norm_num)) k)).coeFn_toLp
    have hae_ibp2 : (fun x => ibpTestLp L ψ (hψ_c2.of_le (by norm_num)) (perm k) (T x)) =ᵐ[μBox3 L]
        fun x => ibpTestVec ψ (perm k) (T x) :=
      hmp.quasiMeasurePreserving.ae_eq_comp
        (memLp_two_μBox3_of_continuous L
          (continuous_ibpTestVec (hψ_c2.of_le (by norm_num)) (perm k))).coeFn_toLp
    filter_upwards [hae_comp, hae_J4, hae_ibp1, hae_ibp2] with x hcomp hJ4 hi1 hi2
    dsimp only [Function.comp_apply] at hcomp hi2
    change ⟪(J4.compLpL 2 (μBox3 L) (Lp.compMeasurePreserving T hmp w.1)) x,
        (memLp_two_μBox3_of_continuous L
          (continuous_ibpTestVec (hφ.of_le (by norm_num)) k)).toLp (ibpTestVec φ k) x⟫ = _
    rw [hJ4, hcomp, hi1, hi2]
    change ⟪J4 (w.1 (T x)), ibpTestVec φ k x⟫ =
      s k * ⟪w.1 (T x), ibpTestVec ψ (perm k) (T x)⟫
    rw [hdot_ibp, hdot_ibp]
    have hsk2 : s k * s k = 1 := by dsimp only [s]; split_ifs <;> norm_num
    have hψTx : ψ (T x) = φ x := by dsimp only [ψ, Function.comp_apply]; rw [T.symm_apply_apply]
    have hJ4_0 : J4 (w.1 (T x)) 0 = w.1 (T x) 0 := rfl
    have hJ4_s : J4 (w.1 (T x)) k.succ = s k * w.1 (T x) (perm k).succ := rfl
    rw [hJ4_0, hJ4_s, hψTx, hgrad_ψ x]
    calc w.1 (T x) 0 * gradVec φ x k + s k * w.1 (T x) (perm k).succ * φ x
        = (s k * s k) * w.1 (T x) 0 * gradVec φ x k + s k * w.1 (T x) (perm k).succ * φ x := by
          rw [hsk2, one_mul]
      _ = s k * (w.1 (T x) 0 * (s k * gradVec φ x k) + w.1 (T x) (perm k).succ * φ x) := by ring
  rw [hinner_eq, hw_ibp, mul_zero]

/-- `pullbackH1Face` preserves `H¹₀(Q_L)` and the Dirichlet energy pairing `h1AnisoBilin L 1`,
and pulls back the value component `w0` by `faceIso j σ`! -/
theorem pullbackH1Face_props {L : ℝ} (hL : 0 < L) (j : Fin 3) (σ : Bool)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) :
    pullbackH1Face hL j σ w ∈ H10Box3 L hL ∧
    (∀ᵐ x ∂(μBox3 L),
      ((pullbackH1Face hL j σ w).1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (w.1 (faceIso j σ x) : EuclideanSpace ℝ (Fin 4)) 0) ∧
    (∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ),
      h1AnisoBilin L (fun _ => 1) (pullbackH1Face hL j σ w) (embH1 L hL φ hφ) =
        h1AnisoBilin L (fun _ => 1) w
          (embH1 L hL (φ ∘ (faceIso j σ).symm)
            (hφ.comp
              (faceIso j σ).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff))) := by
  let T := faceIso j σ
  let perm : Equiv.Perm (Fin 3) := Equiv.swap 0 j
  let s : Fin 3 → ℝ := fun k => if k = 0 ∧ !σ then -1 else 1
  have hmp := measurePreserving_faceIso (L := L) j σ
  let J4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun k : Fin 4 =>
        Fin.cases (EuclideanSpace.proj (0 : Fin 4))
          (fun i : Fin 3 => s i • EuclideanSpace.proj (perm i).succ) k)
  have hae_all : ∀ u : H1Box3 L,
      (pullbackH1Face hL j σ u).1 =ᵐ[μBox3 L] fun x => J4 (u.1 (T x)) := fun u => by
    have h1 := J4.coeFn_compLpL (Lp.compMeasurePreserving T hmp u.1)
    have h2 := Lp.coeFn_compMeasurePreserving u.1 hmp
    filter_upwards [h1, h2] with x hx1 hx2
    dsimp only [Function.comp_apply] at hx2
    change (J4.compLpL 2 (μBox3 L) (Lp.compMeasurePreserving T hmp u.1)) x = _
    rw [hx1, hx2]
  have hval_ae : ∀ᵐ x ∂(μBox3 L),
      ((pullbackH1Face hL j σ w).1 x : EuclideanSpace ℝ (Fin 4)) 0 =
        (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) 0 :=
    (hae_all w).mono fun x hx => by rw [hx]; rfl
  have hcont_pb : Continuous (pullbackH1Face hL j σ) := by
    refine Continuous.subtype_mk ?_ _
    exact (J4.compLpL 2 (μBox3 L)).continuous.comp
      ((Lp.isometry_compMeasurePreserving
        (E := EuclideanSpace ℝ (Fin 4)) (p := 2) hmp).continuous.comp
        continuous_subtype_val)
  have hmem_H10 : pullbackH1Face hL j σ w ∈ H10Box3 L hL := by
    have hcl : IsClosed { u : H1Box3 L | pullbackH1Face hL j σ u ∈ H10Box3 L hL } :=
      (isClosed_H10Box3 L hL).preimage hcont_pb
    refine H10Box3_closed_prop hL hcl (fun e he hbe => ?_) w hw
    have heT_c2 : ContDiff ℝ 2 (e ∘ T) :=
      he.comp T.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
    have heT_bdry : VanishesBoxBdryR L (e ∘ T) :=
      vanishesBoxBdryR_comp_faceIso hL j σ he.continuous hbe
    have heq_emb : pullbackH1Face hL j σ (embH1 L hL e (he.of_le (by norm_num))) =
        embH1 L hL (e ∘ T) (heT_c2.of_le (by norm_num)) := by
      apply Subtype.ext; apply Lp.ext
      have h1 := hae_all (embH1 L hL e (he.of_le (by norm_num)))
      have h2 := hmp.quasiMeasurePreserving.ae_eq_comp
        (memLp_two_μBox3_of_continuous L (continuous_jet4 (he.of_le (by norm_num)))).coeFn_toLp
      have h3 := (memLp_two_μBox3_of_continuous L
        (continuous_jet4 (heT_c2.of_le (by norm_num)))).coeFn_toLp
      filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
      dsimp only [Function.comp_apply] at hx2
      rw [hx1]
      change J4 ((memLp_two_μBox3_of_continuous L
          (continuous_jet4 (he.of_le (by norm_num)))).toLp (jet4 e) (T x)) =
        (memLp_two_μBox3_of_continuous L
          (continuous_jet4 (heT_c2.of_le (by norm_num)))).toLp (jet4 (e ∘ T)) x
      rw [hx2, hx3]
      ext k
      refine Fin.cases rfl (fun i => ?_) k
      change s i * gradVec e (T x) (perm i) = gradVec (e ∘ T) x i
      unfold gradVec
      have hcomp := (he.differentiable (by norm_num) (T x)).hasFDerivAt.comp x
        T.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
      have hT_single : T (EuclideanSpace.single i (1 : ℝ)) =
          s i • EuclideanSpace.single (perm i) (1 : ℝ) := by
        ext m
        rw [faceIso_apply]
        change (if perm m = 0 ∧ !σ then (-1 : ℝ) else 1) *
            (EuclideanSpace.single i (1 : ℝ)) (perm m) =
          s i * (EuclideanSpace.single (perm i) (1 : ℝ)) m
        have h1' : (EuclideanSpace.single i (1 : ℝ)) (perm m) = if perm m = i then 1 else 0 := by
          simp [eq_comm]
        have h2' : (EuclideanSpace.single (perm i) (1 : ℝ)) m = if m = perm i then 1 else 0 := by
          simp
        rw [h1', h2']
        by_cases hm : m = perm i
        · subst hm; rw [Equiv.swap_apply_self]; simp [s]
        · have hne : perm m ≠ i := fun h => hm (by rw [← h, Equiv.swap_apply_self])
          simp [hm, hne]
      change s i * fderiv ℝ e (T x) (EuclideanSpace.single (perm i) (1 : ℝ)) =
        fderiv ℝ e (T x) (T (EuclideanSpace.single i (1 : ℝ)))
      rw [hT_single, map_smul, smul_eq_mul]
    rw [heq_emb]
    exact embH1_mem_H10Box3 hL heT_c2 heT_bdry
  refine ⟨hmem_H10, hval_ae, fun φ hφ => ?_⟩
  let ψ : R3 → ℝ := φ ∘ T.symm
  have hψ : ContDiff ℝ 1 ψ :=
    hφ.comp T.symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff
  have hgrad_ψ : ∀ x : R3, ∀ k : Fin 3,
      gradVec ψ (T x) (perm k) = s k * gradVec φ x k := fun x k => by
    unfold gradVec ψ
    have hf' : HasFDerivAt φ (fderiv ℝ φ x) (T.symm (T x)) := by
      rw [T.symm_apply_apply]; exact (hφ.differentiable one_ne_zero x).hasFDerivAt
    have hcomp := hf'.comp (T x)
      (T.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt (x := T x))
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hT_single : T.symm (EuclideanSpace.single (perm k) (1 : ℝ)) =
        s k • EuclideanSpace.single k (1 : ℝ) := by
      ext m; rw [faceIso_symm_apply]
      change (if m = 0 ∧ !σ then (-1 : ℝ) else 1) *
          (EuclideanSpace.single (perm k) (1 : ℝ)) (perm m) =
        s k * (EuclideanSpace.single k (1 : ℝ)) m
      have h1' : (EuclideanSpace.single (perm k) (1 : ℝ)) (perm m) =
          if perm m = perm k then 1 else 0 := by simp [eq_comm]
      have h2' : (EuclideanSpace.single k (1 : ℝ)) m = if m = k then 1 else 0 := by
        simp [eq_comm]
      rw [h1', h2']
      by_cases hmk : m = k
      · subst hmk; simp [s]
      · have hne : perm m ≠ perm k := fun h => hmk (perm.injective h)
        simp [hmk, hne]
    change fderiv ℝ φ x (T.symm (EuclideanSpace.single (perm k) (1 : ℝ))) = _
    rw [hT_single, map_smul, smul_eq_mul]
  unfold h1AnisoBilin
  rw [← hmp.integral_comp T.toHomeomorph.measurableEmbedding (fun y =>
    dotProduct (fun i : Fin 3 => (w.1 y : EuclideanSpace ℝ (Fin 4)) i.succ)
      ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec (fun k : Fin 3 =>
        ((embH1 L hL ψ hψ).1 y : EuclideanSpace ℝ (Fin 4)) k.succ)))]
  refine integral_congr_ae ?_
  have h1 := hae_all w
  have h2 := (memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp
  have h3 := hmp.quasiMeasurePreserving.ae_eq_comp
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hψ)).coeFn_toLp
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  dsimp only [Function.comp_apply] at hx3
  change (memLp_two_μBox3_of_continuous L (continuous_jet4 hψ)).toLp (jet4 ψ) (T x) =
    jet4 ψ (T x) at hx3
  rw [Matrix.one_mulVec, Matrix.one_mulVec, hx1]
  change dotProduct (fun i : Fin 3 => (J4 (w.1 (T x))) i.succ)
      (fun k : Fin 3 => ((embH1 L hL φ hφ).1 x : EuclideanSpace ℝ (Fin 4)) k.succ) =
    dotProduct (fun i : Fin 3 => (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) i.succ)
      (fun k : Fin 3 => ((embH1 L hL ψ hψ).1 (T x) : EuclideanSpace ℝ (Fin 4)) k.succ)
  have he2 : ∀ k : Fin 3, ((embH1 L hL φ hφ).1 x : EuclideanSpace ℝ (Fin 4)) k.succ =
      gradVec φ x k := fun k => by
    change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).toLp (jet4 φ) x) k.succ = _
    rw [hx2]; simp [jet4]
  have he3 : ∀ k : Fin 3, ((embH1 L hL ψ hψ).1 (T x) : EuclideanSpace ℝ (Fin 4)) k.succ =
      gradVec ψ (T x) k := fun k => by
    change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hψ)).toLp (jet4 ψ) (T x)) k.succ = _
    rw [hx3]; simp [jet4]
  unfold dotProduct
  simp_rw [he2, he3]
  have hterm : ∀ k : Fin 3, (J4 (w.1 (T x))) k.succ * gradVec φ x k =
      (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) (perm k).succ * gradVec ψ (T x) (perm k) := fun k => by
    change s k * (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) (perm k).succ * gradVec φ x k = _
    rw [hgrad_ψ x k]; ring
  simp_rw [hterm]
  exact Equiv.sum_comp perm (fun i : Fin 3 =>
    (w.1 (T x) : EuclideanSpace ℝ (Fin 4)) i.succ * gradVec ψ (T x) i)

end HarmonicSlabAndFaceSymmetries

end MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
