/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Three-ball inequality for harmonic functions (AH89, rung 1)

Hadamard-type three-ball inequality with the sharp exponent, in every finite dimension:
for `u` smooth with `Δ u = 0` on `ball 0 R` and `0 < r₁ < r₂ < r₃ < R`,

`∫_{B̄_{r₂}} u² ≤ (∫_{B̄_{r₁}} u²) ^ θ * (∫_{B̄_{r₃}} u²) ^ (1 - θ)`,
`θ = log (r₃ / r₂) / log (r₃ / r₁)`.

## Route

No spherical harmonics and no divergence theorem on spheres. Everything is a ball integral.

* `J f g s = ∫_{B̄₁} f (s • y) * g (s • y)` and the Euler operator `Z f x = f' x x`.
* Scaling: `s · d/ds J f g s = J (Z f) g s + J f (Z g) s`.
* Green symmetry: `J (Z f) g s = J f (Z g) s` when `f, g` are harmonic on `B̄_s`. Proved by
  integrating by parts once against the Lipschitz weight `(s² - min ‖y‖ s ²) / 2`, whose
  gradient is `-y` in the ball (the device of `MathlibExt.Analysis.PDE.LaplaceMeanValue`).
* `Δ (Z u) = 2 Δ u + Z (Δ u)`, so `Z u` is harmonic where `u` is.
* With `a = J u u`, `b = J u (Z u)`, `c = J (Z u) (Z u)` in the variable `t = log s`:
  `a' = 2 b`, `b' = 2 c`, and Cauchy–Schwarz `b² ≤ a c` gives `(log (a + ε))'' ≥ 0`.
* Convexity of `log (a + ε)` in `t`, then `ε → 0`, then undo the scaling: the factors
  `r^n` cancel exactly because `log r₂ = θ log r₁ + (1 - θ) log r₃`.

This is a log-convexity (frequency-function) proof, not a Carleman-estimate proof.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D

open InnerProductSpace Metric MeasureTheory Set Filter Laplacian
open scoped RealInnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E]

/-! ## Section 1: the truncated quadratic weight at radius `s` -/

/-- Weight supported on `closedBall 0 s` whose gradient inside the ball is `-y`. -/
def ballWeight (s : ℝ) (y : E) : ℝ := (s ^ 2 - min ‖y‖ s ^ 2) / 2

theorem ballWeight_lipschitz {s : ℝ} (hs : 0 ≤ s) :
    LipschitzWith (Real.toNNReal s) (ballWeight (E := E) s) := by
  let m (x : E) := min ‖x‖ s
  have hm : LipschitzWith 1 m := lipschitzWith_one_norm.min_const s
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.coe_toNNReal _ hs]
  have hmx : m x ≤ s := min_le_right _ _
  have hmy : m y ≤ s := min_le_right _ _
  have hmx0 : 0 ≤ m x := le_min (norm_nonneg _) hs
  have hmy0 : 0 ≤ m y := le_min (norm_nonneg _) hs
  calc
    |ballWeight s x - ballWeight s y| = |m y - m x| * ((m x + m y) / 2) := by
      have hn : 0 ≤ (m x + m y) / 2 := by positivity
      rw [← abs_of_nonneg hn, ← abs_mul]
      congr 1
      dsimp [ballWeight, m]
      ring
    _ ≤ dist x y * s := by
      have h := hm.dist_le_mul y x
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm y x] at h
      exact mul_le_mul h (by linarith) (by positivity) dist_nonneg
    _ = s * dist x y := mul_comm _ _

theorem ballWeight_eq_zero {s : ℝ} {y : E} (hy : y ∉ closedBall 0 s) : ballWeight s y = 0 := by
  simp only [mem_closedBall, dist_zero_right, not_le] at hy
  simp [ballWeight, min_eq_right hy.le]

theorem ballWeight_nonneg {s : ℝ} (hs : 0 ≤ s) (y : E) : 0 ≤ ballWeight s y := by
  have h1 : min ‖y‖ s ≤ s := min_le_right _ _
  have h0 : 0 ≤ min ‖y‖ s := le_min (norm_nonneg _) hs
  unfold ballWeight
  nlinarith

variable [InnerProductSpace ℝ E]

theorem ballWeight_lineDeriv {s : ℝ} {y : E} (hy : y ∈ ball 0 s) (v : E) :
    lineDeriv ℝ (ballWeight s) y (-v) = ⟪v, y⟫_ℝ := by
  have he : ballWeight s =ᶠ[𝓝 y] (fun z : E ↦ (s ^ 2 - ‖z‖ ^ 2) / 2) := by
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp [ballWeight, min_eq_left (mem_ball_zero_iff.mp hz).le]
  simp only [div_eq_mul_inv] at he
  have hd := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_sub (s ^ 2)).mul_const (2 : ℝ)⁻¹
  rw [he.lineDeriv_eq, (hd.hasLineDerivAt (-v)).lineDeriv]
  simp [real_inner_comm v y]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Integration by parts against `ballWeight s`: a coordinate of the position vector becomes a
derivative. Only the restriction of `q` to the closed ball matters. -/
theorem integral_inner_mul_ballWeight {s : ℝ} (hs : 0 < s) {q : E → ℝ} (v : E)
    (hq : ContDiffOn ℝ 1 q (closedBall 0 s)) :
    ∫ y in closedBall (0 : E) s, ⟪v, y⟫_ℝ * q y =
      ∫ y in closedBall (0 : E) s, ballWeight s y * fderiv ℝ q y v := by
  classical
  obtain ⟨K, hK⟩ := hq.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall ..) (isCompact_closedBall ..)
  obtain ⟨g, hg, he⟩ := hK.extend_real
  have hc : HasCompactSupport (ballWeight (E := E) s) :=
    HasCompactSupport.intro (isCompact_closedBall 0 s) fun _ ↦ ballWeight_eq_zero
  have hsph : ∀ᵐ y : E, y ∉ sphere 0 s :=
    measure_eq_zero_iff_ae_notMem.mp (Measure.addHaar_sphere_of_ne_zero volume 0 hs.ne')
  rw [← integral_indicator measurableSet_closedBall, ← integral_indicator measurableSet_closedBall]
  calc
    _ = ∫ y, lineDeriv ℝ (ballWeight s) y (-v) * g y := by
      apply integral_congr_ae
      filter_upwards [hsph] with y hy
      by_cases h : y ∈ closedBall (0 : E) s
      · have hi : y ∈ ball (0 : E) s := lt_of_le_of_ne h hy
        rw [indicator_of_mem h, ballWeight_lineDeriv hi, he h]
      · have hz : ballWeight s =ᶠ[𝓝 y] (fun _ : E ↦ (0 : ℝ)) := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with z hz
          exact ballWeight_eq_zero hz
        rw [indicator_of_notMem h, hz.lineDeriv_eq,
          ((hasFDerivAt_const (0 : ℝ) y).hasLineDerivAt (-v)).lineDeriv]
        simp
    _ = ∫ y, lineDeriv ℝ g y v * ballWeight s y :=
      (hg.integral_lineDeriv_mul_eq (ballWeight_lipschitz hs.le) hc v).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hsph] with y hy
      by_cases h : y ∈ closedBall (0 : E) s
      · have hi : y ∈ ball (0 : E) s := lt_of_le_of_ne h hy
        have hn := mem_of_superset (isOpen_ball.mem_nhds hi) ball_subset_closedBall
        have hd := (hq.differentiableOn_one y h).differentiableAt hn
        have he' : q =ᶠ[𝓝 y] g := Filter.eventually_of_mem hn fun _ hz ↦ he hz
        rw [indicator_of_mem h, ← he'.lineDeriv_eq, (hd.hasFDerivAt.hasLineDerivAt v).lineDeriv,
          mul_comm]
      · simp [indicator_of_notMem h, ballWeight_eq_zero h]


/-! ## Section 2: Euler operator and Green symmetry on balls -/

/-- The Euler (radial) operator `Z f x = f' x x = x · ∇ f x`. -/
def euler (f : E → ℝ) (x : E) : ℝ := fderiv ℝ f x x

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem hasFDerivAt_fderiv_apply {h : E → ℝ} (hh : ContDiff ℝ 2 h) (v y : E) :
    HasFDerivAt (fun z ↦ fderiv ℝ h z v) ((fderiv ℝ (fderiv ℝ h) y).flip v) y := by
  have hd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have := (hd y).hasFDerivAt.clm_apply (hasFDerivAt_const v y)
  simpa using this

omit [MeasurableSpace E] [BorelSpace E] in
theorem laplacian_eq_sum_fderiv_fderiv (h : E → ℝ) (y : E) :
    Δ h y = ∑ i, fderiv ℝ (fderiv ℝ h) y (stdOrthonormalBasis ℝ E i)
      (stdOrthonormalBasis ℝ E i) := by
  simp [laplacian_eq_iteratedFDeriv_orthonormalBasis h (stdOrthonormalBasis ℝ E),
    ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo]

omit [MeasurableSpace E] [BorelSpace E] in
theorem euler_eq_sum (f : E → ℝ) (y : E) :
    euler f y =
      ∑ i, ⟪stdOrthonormalBasis ℝ E i, y⟫_ℝ * fderiv ℝ f y (stdOrthonormalBasis ℝ E i) := by
  have := congrArg (fderiv ℝ f y) ((stdOrthonormalBasis ℝ E).sum_repr' y).symm
  simpa [euler, map_sum, map_smul, smul_eq_mul] using this

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_euler {f : E → ℝ} {n : ℕ∞} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (euler f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_id

/-- **Green symmetry of the Euler operator on a ball.** For `f, g` that are `C²` and harmonic
on `closedBall 0 s`, `∫_{B̄_s} (Z f) g = ∫_{B̄_s} f (Z g)`. -/
theorem integral_euler_mul_eq {s : ℝ} (hs : 0 < s) {f g : E → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hΔf : ∀ y ∈ closedBall (0 : E) s, Δ f y = 0) (hΔg : ∀ y ∈ closedBall (0 : E) s, Δ g y = 0) :
    ∫ y in closedBall (0 : E) s, euler f y * g y =
      ∫ y in closedBall (0 : E) s, f y * euler g y := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let B := closedBall (0 : E) s
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by norm_num)
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  let q : _ → E → ℝ := fun i y ↦ g y * fderiv ℝ f y (b i) - f y * fderiv ℝ g y (b i)
  have hqc i : ContDiff ℝ 1 (q i) :=
    (hg1.mul ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).sub
      (hf1.mul ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const))
  have hq' i y : fderiv ℝ (q i) y (b i) =
      g y * fderiv ℝ (fderiv ℝ f) y (b i) (b i) - f y * fderiv ℝ (fderiv ℝ g) y (b i) (b i) := by
    have h1 := ((hg1.differentiable one_ne_zero y).hasFDerivAt.mul
      (hasFDerivAt_fderiv_apply hf (b i) y)).sub
      ((hf1.differentiable one_ne_zero y).hasFDerivAt.mul (hasFDerivAt_fderiv_apply hg (b i) y))
    rw [show q i = ((g * fun z ↦ fderiv ℝ f z (b i)) - f * fun z ↦ fderiv ℝ g z (b i)) from rfl,
      h1.fderiv]
    simp only [sub_apply, add_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hcont : ∀ i, Continuous fun y : E ↦ ⟪b i, y⟫_ℝ * q i y := fun i ↦
    (continuous_const.inner continuous_id).mul (hqc i).continuous
  have key : ∫ y in B, (euler f y * g y - f y * euler g y) = 0 := by
    calc
      _ = ∫ y in B, ∑ i, ⟪b i, y⟫_ℝ * q i y := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro y _
        simp only [euler_eq_sum, q, b, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, ∫ y in B, ⟪b i, y⟫_ℝ * q i y :=
        integral_finsetSum _ fun i _ ↦ (hcont i).continuousOn.integrableOn_compact
          (isCompact_closedBall ..)
      _ = ∑ i, ∫ y in B, ballWeight s y * fderiv ℝ (q i) y (b i) := by
        apply Finset.sum_congr rfl
        intro i _
        exact integral_inner_mul_ballWeight hs _ (hqc i).contDiffOn
      _ = ∫ y in B, ∑ i, ballWeight s y * fderiv ℝ (q i) y (b i) := by
        refine (integral_finsetSum _ fun i _ ↦ ?_).symm
        exact ((ballWeight_lipschitz hs.le).continuous.mul
          (((hqc i).continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn
          |>.integrableOn_compact (isCompact_closedBall ..)
      _ = ∫ y in B, ballWeight s y * (g y * Δ f y - f y * Δ g y) := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro y _
        simp only [hq', laplacian_eq_sum_fderiv_fderiv, Finset.mul_sum, b]
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
        simp [hΔf y hy, hΔg y hy]
  have hi1 : IntegrableOn (fun y ↦ euler f y * g y) B :=
    (((hdf.clm_apply continuous_id).mul hg.continuous).continuousOn).integrableOn_compact
      (isCompact_closedBall ..)
  have hi2 : IntegrableOn (fun y ↦ f y * euler g y) B :=
    ((hf.continuous.mul (hdg.clm_apply continuous_id)).continuousOn).integrableOn_compact
      (isCompact_closedBall ..)
  rw [integral_sub hi1 hi2] at key
  linarith


/-! ## Section 3: the Euler operator preserves harmonicity -/

/-- Directional derivative as a function: `pd v h x = h' x v`. -/
def pd (v : E) (h : E → ℝ) : E → ℝ := fun x ↦ fderiv ℝ h x v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_pd {h : E → ℝ} (hh : ContDiff ℝ ∞ h) (v : E) : ContDiff ℝ ∞ (pd v h) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pd_pd {h : E → ℝ} (hh : ContDiff ℝ 2 h) (v w : E) (x : E) :
    pd w (pd v h) x = fderiv ℝ (fderiv ℝ h) x w v := by
  change fderiv ℝ (fun z ↦ fderiv ℝ h z v) x w = _
  rw [(hasFDerivAt_fderiv_apply hh v x).fderiv]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pd_pd_comm {h : E → ℝ} (hh : ContDiff ℝ 2 h) (v w : E) :
    pd w (pd v h) = pd v (pd w h) := by
  funext x
  rw [pd_pd hh, pd_pd hh]
  exact (hh.contDiffAt.isSymmSndFDerivAt (by simp)) w v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pd_mul {h k : E → ℝ} (hh : Differentiable ℝ h) (hk : Differentiable ℝ k) (v : E) :
    pd v (h * k) = pd v h * k + h * pd v k := by
  funext x
  simp only [pd, Pi.mul_apply, Pi.add_apply]
  rw [show h * k = fun y ↦ h y * k y from rfl, fderiv_fun_mul (hh x) (hk x)]
  simp [smul_eq_mul]
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pd_add {h k : E → ℝ} (hh : Differentiable ℝ h) (hk : Differentiable ℝ k) (v : E) :
    pd v (h + k) = pd v h + pd v k := by
  funext x
  simp [pd, fderiv_add (hh x) (hk x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pd_sum {ι : Type*} (S : Finset ι) {h : ι → E → ℝ} (hh : ∀ i, Differentiable ℝ (h i))
    (v : E) : pd v (∑ i ∈ S, h i) = ∑ i ∈ S, pd v (h i) := by
  classical
  induction S using Finset.induction_on with
  | empty => funext x; simp [pd]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pd_add (hh a)
      (Differentiable.sum fun i _ ↦ hh i) v, ih]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem pd_inner (w v : E) : pd v (fun x : E ↦ ⟪w, x⟫_ℝ) = fun _ ↦ ⟪w, v⟫_ℝ := by
  funext x
  simp only [pd]
  rw [show (fun x : E ↦ ⟪w, x⟫_ℝ) = innerSL ℝ w from rfl, ContinuousLinearMap.fderiv]
  simp

omit [MeasurableSpace E] [BorelSpace E] in
theorem laplacian_eq_sum_pd {h : E → ℝ} (hh : ContDiff ℝ 2 h) :
    Δ h = ∑ i, pd (stdOrthonormalBasis ℝ E i) (pd (stdOrthonormalBasis ℝ E i) h) := by
  funext x
  rw [laplacian_eq_sum_fderiv_fderiv, Finset.sum_apply]
  simp [pd_pd hh]

omit [MeasurableSpace E] [BorelSpace E] in
theorem euler_eq_sum_pd (f : E → ℝ) :
    euler f =
      ∑ j, (fun x : E ↦ ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) * pd (stdOrthonormalBasis ℝ E j) f := by
  funext x
  simp [euler_eq_sum, Finset.sum_apply, pd]

omit [MeasurableSpace E] [BorelSpace E] in
/-- `Δ (Z u) = 2 Δ u + Z (Δ u)`, written with directional derivatives. -/
theorem laplacian_euler {u : E → ℝ} (hu : ContDiff ℝ ∞ u) :
    Δ (euler u) = 2 • Δ u + ∑ j, (fun x : E ↦ ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) *
      pd (stdOrthonormalBasis ℝ E j) (Δ u) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let ℓ : _ → E → ℝ := fun j x ↦ ⟪b j, x⟫_ℝ
  have hℓ j : ContDiff ℝ ∞ (ℓ j) := ContDiff.inner ℝ contDiff_const contDiff_id
  have hd {h : E → ℝ} (hh : ContDiff ℝ ∞ h) : Differentiable ℝ h :=
    hh.differentiable (by simp)
  have h2 {h : E → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ 2 h := hh.of_le (by simp)
  -- `Δ (ℓ_j g) = 2 ∂_j g + ℓ_j Δ g`
  have hprod (j) {g : E → ℝ} (hg : ContDiff ℝ ∞ g) :
      Δ (ℓ j * g) = 2 • pd (b j) g + ℓ j * Δ g := by
    have hm : ContDiff ℝ ∞ (ℓ j * g) := (hℓ j).mul hg
    rw [laplacian_eq_sum_pd (h2 hm), laplacian_eq_sum_pd (h2 hg)]
    have h1 i : pd (b i) (ℓ j * g) = (fun _ ↦ ⟪b j, b i⟫_ℝ) * g + ℓ j * pd (b i) g := by
      rw [pd_mul (hd (hℓ j)) (hd hg), pd_inner]
    have h1' i : pd (b i) (pd (b i) (ℓ j * g)) =
        2 • ((fun _ ↦ ⟪b j, b i⟫_ℝ) * pd (b i) g) + ℓ j * pd (b i) (pd (b i) g) := by
      rw [h1 i, pd_add (h := (fun _ ↦ ⟪b j, b i⟫_ℝ) * g) (k := ℓ j * pd (b i) g)
        (hd (contDiff_const.mul hg)) (hd ((hℓ j).mul (contDiff_pd hg _))),
        pd_mul (hd contDiff_const) (hd hg),
        pd_mul (hd (hℓ j)) (hd (contDiff_pd hg _)), pd_inner]
      funext x
      simp [pd]
      ring
    change ∑ i, pd (b i) (pd (b i) (ℓ j * g)) =
      2 • pd (b j) g + ℓ j * ∑ i, pd (b i) (pd (b i) g)
    simp_rw [h1']
    funext x
    simp only [Finset.sum_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [← Finset.smul_sum]
    congr 1
    simp [b, OrthonormalBasis.inner_eq_ite]
  -- `Δ (∂_j u) = ∂_j (Δ u)`
  have hcomm (j) : Δ (pd (b j) u) = pd (b j) (Δ u) := by
    rw [laplacian_eq_sum_pd (h2 (contDiff_pd hu _)), laplacian_eq_sum_pd (h2 hu),
      pd_sum _ (fun i ↦ hd (contDiff_pd (contDiff_pd hu _) _))]
    change ∑ i, pd (b i) (pd (b i) (pd (b j) u)) = ∑ i, pd (b j) (pd (b i) (pd (b i) u))
    apply Finset.sum_congr rfl
    intro i _
    rw [pd_pd_comm (h2 hu) (b j) (b i), pd_pd_comm (h2 (contDiff_pd hu _)) (b i) (b j)]
  have hsumΔ : Δ (∑ j, ℓ j * pd (b j) u) = ∑ j, Δ (ℓ j * pd (b j) u) := by
    have hF j : ContDiff ℝ ∞ (ℓ j * pd (b j) u) := (hℓ j).mul (contDiff_pd hu _)
    have hS : ContDiff ℝ ∞ (∑ j, ℓ j * pd (b j) u) := by
      rw [show (∑ j, ℓ j * pd (b j) u) = fun x ↦ ∑ j, (ℓ j * pd (b j) u) x from by
        ext; simp [Finset.sum_apply]]
      exact ContDiff.sum fun j _ ↦ hF j
    rw [laplacian_eq_sum_pd (h2 hS)]
    simp_rw [laplacian_eq_sum_pd (h2 (hF _))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [pd_sum _ (fun j ↦ hd (hF j)), pd_sum _ (fun j ↦ hd (contDiff_pd (hF j) _))]
  rw [euler_eq_sum_pd]
  change Δ (∑ j, ℓ j * pd (b j) u) = 2 • Δ u + ∑ j, ℓ j * pd (b j) (Δ u)
  rw [hsumΔ]
  simp_rw [hprod _ (contDiff_pd hu _), hcomm]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, laplacian_eq_sum_pd (h2 hu)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The Euler image of a function harmonic on an open set is harmonic there. -/
theorem laplacian_euler_eq_zero {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {U : Set E} (hU : IsOpen U)
    (hΔ : ∀ x ∈ U, Δ u x = 0) {x : E} (hx : x ∈ U) : Δ (euler u) x = 0 := by
  have hz : Δ u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := Filter.eventually_of_mem (hU.mem_nhds hx) hΔ
  have hpd j : pd (stdOrthonormalBasis ℝ E j) (Δ u) x = 0 := by
    simp [pd, hz.fderiv_eq]
  rw [laplacian_euler hu]
  simp [Finset.sum_apply, hpd, hΔ x hx]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem contDiff_euler_top {u : E → ℝ} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (euler u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id

/-! ## Section 4: the scaled ball form `J` and its logarithmic derivative -/

/-- `J f g s = ∫_{B̄₁} f (s • y) * g (s • y)`; for `s > 0` it is `s^{-n} ∫_{B̄_s} f g`. -/
def J (f g : E → ℝ) (s : ℝ) : ℝ := ∫ y in closedBall (0 : E) 1, f (s • y) * g (s • y)

theorem J_comm (f g : E → ℝ) (s : ℝ) : J f g s = J g f s := by
  simp only [J, mul_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem euler_smul (f : E → ℝ) (s : ℝ) (y : E) :
    euler f (s • y) = s * fderiv ℝ f (s • y) y := by
  simp [euler, map_smul, smul_eq_mul]

theorem hasDerivAt_J {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {s : ℝ}
    (hs : s ≠ 0) :
    HasDerivAt (J f g) (s⁻¹ * (J (euler f) g s + J f (euler g) s)) s := by
  let B := closedBall (0 : E) 1
  let F : ℝ → E → ℝ := fun t y ↦ f (t • y) * g (t • y)
  have hp : ContDiff ℝ 1 (fun z : ℝ × E ↦ z.1 • z.2) := contDiff_fst.smul contDiff_snd
  have hc : ContDiffOn ℝ 1 F.uncurry (univ ×ˢ B) :=
    ((hf.comp hp).mul (hg.comp hp)).contDiffOn
  have h := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := F) (x₀ := s)
    Filter.univ_mem (isCompact_closedBall (0 : E) 1)
    (isCompact_closedBall (0 : E) 1).measure_ne_top Subset.rfl hc).hasDerivAt
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have hdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have ha (y : E) : HasDerivAt (fun t ↦ F t y)
      (fderiv ℝ f (s • y) y * g (s • y) + f (s • y) * fderiv ℝ g (s • y) y) s := by
    have hl : HasDerivAt (fun t : ℝ ↦ t • y) y s := by
      simpa using (hasDerivAt_id s).smul_const y
    have h1 := ((hf.differentiable one_ne_zero (s • y)).hasFDerivAt.comp_hasDerivAt s hl)
    have h2 := ((hg.differentiable one_ne_zero (s • y)).hasFDerivAt.comp_hasDerivAt s hl)
    simpa [F, Function.comp_def] using h1.fun_mul h2
  have hai : IntegrableOn (fun y ↦ fderiv ℝ (fun t ↦ F t y) s) B := by
    apply ContinuousOn.integrableOn_compact (isCompact_closedBall ..)
    exact ContinuousOn.uncurry_left (f := fun t y ↦ fderiv ℝ (fun z ↦ F z y) t) s
      (mem_univ s) (hc.fderiv_left (f := F) isOpen_univ (n := 0)).continuousOn
  have hD : (∫ y in B, fderiv ℝ (fun t ↦ F t y) s) 1 =
      s⁻¹ * (J (euler f) g s + J f (euler g) s) := by
    rw [ContinuousLinearMap.integral_apply hai]
    have hcont1 : Continuous fun y : E ↦ euler f (s • y) * g (s • y) :=
      ((hdf.clm_apply continuous_id).comp (continuous_const_smul s)).mul
        (hg.continuous.comp (continuous_const_smul s))
    have hcont2 : Continuous fun y : E ↦ f (s • y) * euler g (s • y) :=
      (hf.continuous.comp (continuous_const_smul s)).mul
        ((hdg.clm_apply continuous_id).comp (continuous_const_smul s))
    simp only [J]
    rw [← integral_add (hcont1.continuousOn.integrableOn_compact (isCompact_closedBall ..))
      (hcont2.continuousOn.integrableOn_compact (isCompact_closedBall ..)),
      ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y _
    simp only
    rw [(ha y).hasFDerivAt.fderiv, euler_smul, euler_smul]
    simp
    field_simp
  have := h
  rw [hD] at this
  exact this

theorem hasDerivAt_J_exp {f g : E → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ) :
    HasDerivAt (fun t ↦ J f g (Real.exp t))
      (J (euler f) g (Real.exp t) + J f (euler g) (Real.exp t)) t := by
  have h := (hasDerivAt_J hf hg (Real.exp_pos t).ne').comp t (Real.hasDerivAt_exp t)
  convert h using 1
  · rfl
  · rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Real.exp_pos t).ne', one_mul]


/-! ## Section 5: symmetry and Cauchy–Schwarz for `J` -/

theorem J_eq_setIntegral (f g : E → ℝ) {s : ℝ} (hs : 0 < s) :
    J f g s = (s ^ Module.finrank ℝ E)⁻¹ * ∫ y in closedBall (0 : E) s, f y * g y := by
  simp only [J]
  rw [Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ f y * g y) _ hs,
    smul_closedBall' hs.ne', smul_zero, Real.norm_of_nonneg hs.le, mul_one, smul_eq_mul]

theorem J_euler_symm {f g : E → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) {s : ℝ}
    (hs : 0 < s) (hΔf : ∀ y ∈ closedBall (0 : E) s, Δ f y = 0)
    (hΔg : ∀ y ∈ closedBall (0 : E) s, Δ g y = 0) :
    J (euler f) g s = J f (euler g) s := by
  rw [J_eq_setIntegral _ _ hs, J_eq_setIntegral _ _ hs, integral_euler_mul_eq hs hf hg hΔf hΔg]

theorem J_self_nonneg (f : E → ℝ) (s : ℝ) : 0 ≤ J f f s :=
  setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ mul_self_nonneg _

theorem integrableOn_closedBall_of_continuous {h : E → ℝ} (hh : Continuous h) (r : ℝ) :
    IntegrableOn h (closedBall (0 : E) r) :=
  hh.continuousOn.integrableOn_compact (isCompact_closedBall ..)

/-- Cauchy–Schwarz for `J`, via the discriminant of `x ↦ J (f + x g) (f + x g)`. -/
theorem J_sq_le {f g : E → ℝ} (hf : Continuous f) (hg : Continuous g) (s : ℝ) :
    J f g s ^ 2 ≤ J f f s * J g g s := by
  have hfs : Continuous fun y : E ↦ f (s • y) := hf.comp (continuous_const_smul s)
  have hgs : Continuous fun y : E ↦ g (s • y) := hg.comp (continuous_const_smul s)
  have hq : ∀ x : ℝ, 0 ≤ J g g s * (x * x) + 2 * J f g s * x + J f f s := by
    intro x
    have h0 : 0 ≤ ∫ y in closedBall (0 : E) 1,
        (f (s • y) + x * g (s • y)) * (f (s • y) + x * g (s • y)) :=
      setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ mul_self_nonneg _
    have e : (fun y : E ↦ (f (s • y) + x * g (s • y)) * (f (s • y) + x * g (s • y))) =
        fun y ↦ ((x * x) * (g (s • y) * g (s • y)) + (2 * x) * (f (s • y) * g (s • y))) +
          f (s • y) * f (s • y) := by
      funext y; ring
    rw [e, integral_add, integral_add, integral_const_mul, integral_const_mul] at h0
    · simp only [J]; linarith
    · exact integrableOn_closedBall_of_continuous (continuous_const.mul (hgs.mul hgs)) 1
    · exact integrableOn_closedBall_of_continuous (continuous_const.mul (hfs.mul hgs)) 1
    · exact integrableOn_closedBall_of_continuous
        ((continuous_const.mul (hgs.mul hgs)).add (continuous_const.mul (hfs.mul hgs))) 1
    · exact integrableOn_closedBall_of_continuous (hfs.mul hfs) 1
  have hd := discrim_le_zero hq
  unfold discrim at hd
  nlinarith

/-! ## Section 6: logarithmic convexity and the three-ball inequality -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem closedBall_exp_subset {R t : ℝ} (hR : 0 < R) (ht : t < Real.log R) :
    closedBall (0 : E) (Real.exp t) ⊆ ball 0 R :=
  closedBall_subset_ball (by rwa [← Real.lt_log_iff_exp_lt hR])

/-- **Logarithmic convexity.** For `u` harmonic on `ball 0 R` and `ε > 0`,
`t ↦ log (J u u (exp t) + ε)` is convex on `t < log R`. -/
theorem convexOn_log_J {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0 < R)
    (hΔ : ∀ x ∈ ball (0 : E) R, Δ u x = 0) {ε : ℝ} (hε : 0 < ε) :
    ConvexOn ℝ (Iio (Real.log R)) (fun t ↦ Real.log (J u u (Real.exp t) + ε)) := by
  let Zu := euler u
  have hZ : ContDiff ℝ ∞ Zu := contDiff_euler_top hu
  have h2 : ContDiff ℝ 2 u := hu.of_le (by simp)
  have hZ2 : ContDiff ℝ 2 Zu := hZ.of_le (by simp)
  have h1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hZ1 : ContDiff ℝ 1 Zu := hZ.of_le (by simp)
  have hΔZ : ∀ x ∈ ball (0 : E) R, Δ Zu x = 0 := fun x hx ↦
    laplacian_euler_eq_zero hu isOpen_ball hΔ hx
  let a := fun t ↦ J u u (Real.exp t)
  let b := fun t ↦ J u Zu (Real.exp t)
  let c := fun t ↦ J Zu Zu (Real.exp t)
  have ha (t) (ht : t < Real.log R) : HasDerivAt a (2 * b t) t := by
    have h := hasDerivAt_J_exp h1 h1 t
    have hs := J_euler_symm h2 h2 (Real.exp_pos t)
      (fun y hy ↦ hΔ y (closedBall_exp_subset hR ht hy))
      (fun y hy ↦ hΔ y (closedBall_exp_subset hR ht hy))
    rw [hs] at h
    convert h using 1
    simp only [b, Zu]; ring
  have hb (t) (ht : t < Real.log R) : HasDerivAt b (2 * c t) t := by
    have h := hasDerivAt_J_exp h1 hZ1 t
    have hs := J_euler_symm hZ2 h2 (Real.exp_pos t)
      (fun y hy ↦ hΔZ y (closedBall_exp_subset hR ht hy))
      (fun y hy ↦ hΔ y (closedBall_exp_subset hR ht hy))
    rw [J_comm u (euler Zu), hs] at h
    convert h using 1
    simp only [c, Zu]; ring
  have hpos (t : ℝ) : 0 < a t + ε := by
    have := J_self_nonneg u (Real.exp t); simp only [a]; linarith
  have hφ (t) (ht : t < Real.log R) :
      HasDerivAt (fun t ↦ Real.log (a t + ε)) (2 * b t / (a t + ε)) t :=
    ((ha t ht).add_const ε).log (hpos t).ne'
  have hφ' (t) (ht : t < Real.log R) :
      HasDerivAt (fun t ↦ 2 * b t / (a t + ε))
        ((2 * (2 * c t) * (a t + ε) - 2 * b t * (2 * b t)) / (a t + ε) ^ 2) t :=
    (((hb t ht).const_mul 2).div ((ha t ht).add_const ε) (hpos t).ne')
  have hint : interior (Iio (Real.log R)) = Iio (Real.log R) := isOpen_Iio.interior_eq
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Iio _)
  · exact fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt
  · rw [hint]; exact fun t ht ↦ (hφ t ht).hasDerivWithinAt
  · rw [hint]; exact fun t ht ↦ (hφ' t ht).hasDerivWithinAt
  · rw [hint]
    intro t _
    have hcs := J_sq_le h1.continuous hZ1.continuous (Real.exp t)
    have hc0 : 0 ≤ c t := J_self_nonneg Zu (Real.exp t)
    apply div_nonneg _ (sq_nonneg _)
    simp only [a, b, c] at hcs hc0 ⊢
    nlinarith

/-- Three-ball inequality for `J` in the logarithmic radius variable. -/
theorem J_three_ball {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ} (hR : 0 < R)
    (hΔ : ∀ x ∈ ball (0 : E) R, Δ u x = 0) {t₁ t₂ t₃ : ℝ} (h12 : t₁ < t₂) (h23 : t₂ < t₃)
    (h3 : t₃ < Real.log R) :
    J u u (Real.exp t₂) ≤ J u u (Real.exp t₁) ^ ((t₃ - t₂) / (t₃ - t₁)) *
      J u u (Real.exp t₃) ^ (1 - (t₃ - t₂) / (t₃ - t₁)) := by
  set θ := (t₃ - t₂) / (t₃ - t₁) with hθ
  have hd : 0 < t₃ - t₁ := by linarith
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hd.le
  have hθ1 : 0 ≤ 1 - θ := by
    rw [sub_nonneg, div_le_one hd]; linarith
  have ht : θ * t₁ + (1 - θ) * t₃ = t₂ := by
    rw [hθ]; field_simp; ring
  set a₁ := J u u (Real.exp t₁)
  set a₃ := J u u (Real.exp t₃)
  have ha₁ : 0 ≤ a₁ := J_self_nonneg u _
  have ha₃ : 0 ≤ a₃ := J_self_nonneg u _
  have hbound : ∀ ε : ℝ, 0 < ε → J u u (Real.exp t₂) ≤ (a₁ + ε) ^ θ * (a₃ + ε) ^ (1 - θ) := by
    intro ε hε
    have hc := (convexOn_log_J hu hR hΔ hε).2 (show t₁ ∈ Iio (Real.log R) by
      simp only [mem_Iio]; linarith) (show t₃ ∈ Iio (Real.log R) from h3) hθ0 hθ1
      (by ring)
    simp only [smul_eq_mul, ht] at hc
    have hp1 : 0 < a₁ + ε := by linarith
    have hp3 : 0 < a₃ + ε := by linarith
    have hp2 : 0 < J u u (Real.exp t₂) + ε := by
      have := J_self_nonneg u (Real.exp t₂); linarith
    rw [Real.rpow_def_of_pos hp1, Real.rpow_def_of_pos hp3, ← Real.exp_add]
    have h' : J u u (Real.exp t₂) + ε ≤
        Real.exp (Real.log (a₁ + ε) * θ + Real.log (a₃ + ε) * (1 - θ)) := by
      rw [← Real.exp_log hp2]
      exact Real.exp_le_exp.mpr (by linarith)
    linarith
  have hcont : Continuous fun ε : ℝ ↦ (a₁ + ε) ^ θ * (a₃ + ε) ^ (1 - θ) :=
    ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hθ0).mul
      ((continuous_const.add continuous_id).rpow_const fun _ ↦ Or.inr hθ1)
  have hlim : Tendsto (fun ε : ℝ ↦ (a₁ + ε) ^ θ * (a₃ + ε) ^ (1 - θ)) (𝓝[>] 0)
      (𝓝 (a₁ ^ θ * a₃ ^ (1 - θ))) := by
    have := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε ↦ hbound ε hε)


/-- The Hadamard exponent `θ = log (r₃ / r₂) / log (r₃ / r₁)`. -/
def threeBallExponent (r₁ r₂ r₃ : ℝ) : ℝ := Real.log (r₃ / r₂) / Real.log (r₃ / r₁)

theorem threeBallExponent_mem {r₁ r₂ r₃ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃) :
    0 < threeBallExponent r₁ r₂ r₃ ∧ threeBallExponent r₁ r₂ r₃ < 1 := by
  have h2 : 0 < r₂ := h1.trans h12
  have h3 : 0 < r₃ := h2.trans h23
  have hl12 := Real.log_lt_log h1 h12
  have hl23 := Real.log_lt_log h2 h23
  unfold threeBallExponent
  rw [Real.log_div h3.ne' h2.ne', Real.log_div h3.ne' h1.ne']
  have hd : 0 < Real.log r₃ - Real.log r₁ := by linarith
  exact ⟨div_pos (by linarith) hd, (div_lt_one hd).mpr (by linarith)⟩

/-- **Three-ball inequality for harmonic functions (sharp Hadamard exponent).**
Let `u` be smooth on a finite-dimensional real inner product space with `Δ u = 0` on
`ball 0 R`. For `0 < r₁ < r₂ < r₃ < R`, with `θ = log (r₃ / r₂) / log (r₃ / r₁) ∈ (0, 1)`,
`∫_{B̄_{r₂}} u² ≤ (∫_{B̄_{r₁}} u²) ^ θ * (∫_{B̄_{r₃}} u²) ^ (1 - θ)`.
The exponent is sharp: `u = 1` (any dimension) and the homogeneous harmonic polynomials give
`log ∫_{B̄_r} u² = c + (n + 2k) log r`, affine in `log r`. -/
theorem harmonic_three_ball {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {R : ℝ}
    (hΔ : ∀ x ∈ ball (0 : E) R, Δ u x = 0) {r₁ r₂ r₃ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) (h3 : r₃ < R) :
    ∫ x in closedBall (0 : E) r₂, u x ^ 2 ≤
      (∫ x in closedBall (0 : E) r₁, u x ^ 2) ^ threeBallExponent r₁ r₂ r₃ *
        (∫ x in closedBall (0 : E) r₃, u x ^ 2) ^ (1 - threeBallExponent r₁ r₂ r₃) := by
  have h2 : 0 < r₂ := h1.trans h12
  have hr3 : 0 < r₃ := h2.trans h23
  have hR : 0 < R := hr3.trans h3
  set n := Module.finrank ℝ E
  set θ := threeBallExponent r₁ r₂ r₃ with hθdef
  obtain ⟨hθ0, hθ1⟩ := threeBallExponent_mem h1 h12 h23
  have hJ := J_three_ball hu hR hΔ (Real.log_lt_log h1 h12) (Real.log_lt_log h2 h23)
    (Real.log_lt_log hr3 h3)
  have hθ : (Real.log r₃ - Real.log r₂) / (Real.log r₃ - Real.log r₁) = θ := by
    rw [hθdef, threeBallExponent, Real.log_div hr3.ne' h2.ne', Real.log_div hr3.ne' h1.ne']
  rw [hθ, Real.exp_log h1, Real.exp_log h2, Real.exp_log hr3] at hJ
  simp only [J_eq_setIntegral _ _ h1, J_eq_setIntegral _ _ h2, J_eq_setIntegral _ _ hr3] at hJ
  -- `D r = ∫_{B̄_r} u²`
  set D₁ := ∫ x in closedBall (0 : E) r₁, u x * u x
  set D₂ := ∫ x in closedBall (0 : E) r₂, u x * u x
  set D₃ := ∫ x in closedBall (0 : E) r₃, u x * u x
  have hsq (r : ℝ) :
      ∫ x in closedBall (0 : E) r, u x ^ 2 = ∫ x in closedBall (0 : E) r, u x * u x := by
    simp_rw [sq]
  rw [hsq, hsq, hsq]
  have hD₁ : 0 ≤ D₁ := setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ mul_self_nonneg _
  have hD₃ : 0 ≤ D₃ := setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ mul_self_nonneg _
  -- the radial factors cancel: `(r₂ ^ n)⁻¹ = ((r₁ ^ n)⁻¹) ^ θ * ((r₃ ^ n)⁻¹) ^ (1 - θ)`
  have hP (r : ℝ) (hr : 0 < r) : (r ^ n)⁻¹ = Real.exp (-(n : ℝ) * Real.log r) := by
    rw [neg_mul, Real.exp_neg, ← Real.exp_log hr, ← Real.exp_nat_mul, Real.log_exp]
  have hlog2 : Real.log r₂ = θ * Real.log r₁ + (1 - θ) * Real.log r₃ := by
    rw [← hθ]
    have : Real.log r₃ - Real.log r₁ ≠ 0 := by
      linarith [Real.log_lt_log h1 (h12.trans h23)]
    field_simp
    ring
  have hcancel : (r₂ ^ n)⁻¹ = ((r₁ ^ n)⁻¹) ^ θ * ((r₃ ^ n)⁻¹) ^ (1 - θ) := by
    rw [hP r₁ h1, hP r₂ h2, hP r₃ hr3, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, hlog2]
    congr 1
    ring
  have hP1 : 0 ≤ (r₁ ^ n)⁻¹ := by positivity
  have hP3 : 0 ≤ (r₃ ^ n)⁻¹ := by positivity
  have hP2 : 0 < (r₂ ^ n)⁻¹ := by positivity
  rw [Real.mul_rpow hP1 hD₁, Real.mul_rpow hP3 hD₃] at hJ
  have hJ' : (r₂ ^ n)⁻¹ * D₂ ≤ (r₂ ^ n)⁻¹ * (D₁ ^ θ * D₃ ^ (1 - θ)) := by
    calc (r₂ ^ n)⁻¹ * D₂ ≤ _ := hJ
      _ = _ := by rw [hcancel]; ring
  exact le_of_mul_le_mul_left hJ' hP2

omit [MeasurableSpace E] [BorelSpace E] in
theorem laplacian_comp_add_left (u : E → ℝ) (x₀ x : E) :
    Δ (fun z ↦ u (x₀ + z)) x = Δ u (x₀ + x) := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, iteratedFDeriv_comp_add_left]

theorem setIntegral_closedBall_translate (h : E → ℝ) (x₀ : E) (r : ℝ) :
    ∫ x in closedBall x₀ r, h x = ∫ z in closedBall (0 : E) r, h (x₀ + z) := by
  have hpre : (fun y ↦ x₀ + y) ⁻¹' closedBall x₀ r = closedBall 0 r := by
    ext y
    simp [mem_closedBall, dist_eq_norm]
  rw [← hpre, (measurePreserving_add_left volume x₀).setIntegral_preimage_emb
    (measurableEmbedding_addLeft x₀)]

/-- **Three-ball inequality, any centre.** For `u` smooth with `Δ u = 0` on `ball x₀ R` and
`0 < r₁ < r₂ < r₃ < R`:
`∫_{B̄_{r₂}(x₀)} u² ≤ (∫_{B̄_{r₁}(x₀)} u²) ^ θ * (∫_{B̄_{r₃}(x₀)} u²) ^ (1 - θ)`. -/
theorem harmonic_three_ball_centre {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {x₀ : E} {R : ℝ}
    (hΔ : ∀ x ∈ ball x₀ R, Δ u x = 0) {r₁ r₂ r₃ : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) (h3 : r₃ < R) :
    ∫ x in closedBall x₀ r₂, u x ^ 2 ≤
      (∫ x in closedBall x₀ r₁, u x ^ 2) ^ threeBallExponent r₁ r₂ r₃ *
        (∫ x in closedBall x₀ r₃, u x ^ 2) ^ (1 - threeBallExponent r₁ r₂ r₃) := by
  have hv : ContDiff ℝ ∞ (fun z ↦ u (x₀ + z)) := hu.comp (contDiff_const.add contDiff_id)
  have hΔv : ∀ z ∈ ball (0 : E) R, Δ (fun z ↦ u (x₀ + z)) z = 0 := by
    intro z hz
    rw [laplacian_comp_add_left]
    apply hΔ
    simpa [mem_ball, dist_eq_norm] using hz
  simp only [setIntegral_closedBall_translate (fun x ↦ u x ^ 2) x₀]
  exact harmonic_three_ball hv hΔv h1 h12 h23 h3

/-- **Propagation of smallness.** If `‖u‖_{L²(B̄_{r₁}(x₀))}² ≤ δ` and `‖u‖_{L²(B̄_{r₃}(x₀))}² ≤ M`
then `‖u‖_{L²(B̄_{r₂}(x₀))}² ≤ δ ^ θ * M ^ (1 - θ)`. -/
theorem harmonic_propagation_of_smallness {u : E → ℝ} (hu : ContDiff ℝ ∞ u) {x₀ : E} {R : ℝ}
    (hΔ : ∀ x ∈ ball x₀ R, Δ u x = 0) {r₁ r₂ r₃ δ M : ℝ} (h1 : 0 < r₁) (h12 : r₁ < r₂)
    (h23 : r₂ < r₃) (h3 : r₃ < R) (hδ : ∫ x in closedBall x₀ r₁, u x ^ 2 ≤ δ)
    (hM : ∫ x in closedBall x₀ r₃, u x ^ 2 ≤ M) :
    ∫ x in closedBall x₀ r₂, u x ^ 2 ≤
      δ ^ threeBallExponent r₁ r₂ r₃ * M ^ (1 - threeBallExponent r₁ r₂ r₃) := by
  obtain ⟨hθ0, hθ1⟩ := threeBallExponent_mem h1 h12 h23
  have hD₁ : 0 ≤ ∫ x in closedBall x₀ r₁, u x ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
  have hD₃ : 0 ≤ ∫ x in closedBall x₀ r₃, u x ^ 2 :=
    setIntegral_nonneg measurableSet_closedBall fun _ _ ↦ sq_nonneg _
  refine (harmonic_three_ball_centre hu hΔ h1 h12 h23 h3).trans ?_
  exact mul_le_mul (Real.rpow_le_rpow hD₁ hδ hθ0.le)
    (Real.rpow_le_rpow hD₃ hM (by linarith)) (by positivity) (by
      exact Real.rpow_nonneg (hD₁.trans hδ) _)

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
