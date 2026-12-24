/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

/-!
# The DtN difference as a shell integral (AH89, rung 2, piece b2, link 1)

Two anisotropic tensors `A₁`, `A₂` on the box `Q_L` that agree with the identity on a known
collar `{A₁ = A₂ = 1}` next to `∂Q_L`. For `g ∈ H¹(Q_L)` let `uₖ` be the weak `Aₖ`-lift of `g`
and `w = u₁ - u₂ ∈ H¹₀(Q_L)`.

## Main results

* `weakAnisoDtNPairing_sub_eq_collar`: for a `C¹` test `φ` whose gradient vanishes off the
  collar, `⟨Λ₁ g, φ⟩ - ⟨Λ₂ g, φ⟩ = ∫ ∇w · ∇φ`.
* `weakAnisoDtNPairing_sub_eq_shell`: for a `C²` cutoff `ψ` vanishing on `∂Q_L`, with `ψ = 1`,
  `∇ψ = 0` off the collar, and any `C²` test `h`,
  `⟨Λ₁ g, h⟩ - ⟨Λ₂ g, h⟩ = ∫ (w ∇v·∇ψ - v ∇w·∇ψ)`, `v` the `A₂`-lift of `h`. Only `w` and
  `∇w` on the shell `supp ∇ψ` enter.
* `weak_caccioppoli`, `weakAnisoDirichletLift_sub_caccioppoli`: for a cutoff `ζ` with `|ζ| ≤ 1`,
  `|∂ⱼζ| ≤ K`, and `ζ = 0`, `∇ζ = 0` off the collar, `∫ ζ² |∇w|² ≤ 4 ∫ w² |∇ζ|²`.
* `weakAnisoDirichletLift_grad_le`, `weakAnisoDirichletLift_val_le`: `H¹` energy bounds for
  the lift.
* `abs_weakAnisoDtNPairing_sub_le_shell`: if moreover `ζ = 1` where `∇ψ ≠ 0`,
  `|⟨Λ₁ g, h⟩ - ⟨Λ₂ g, h⟩| ≤ 6 Kψ (1 + L) (1 + C_max / c_min) (‖ζ w‖ + ‖w ∇ζ‖) ‖h‖_{H¹}`.

No smoothness of `w` is used: everything is at the level of `H¹` elements.

## Not in this file

Bounding `∫ w²` on the shell by the partial data (interior propagation through
`PartialDataSingleFaceToInterior3D`, which needs a smooth representative of `w` near the face)
and assembling `hloss` of `PartialDataSingleFaceLogLog3D`.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D

open MeasureTheory Filter
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D

/-- Coordinate `k` of an `H¹(Q_L)` element (`0`: value, `j.succ`: `∂ⱼ`). -/
abbrev h1c {L : ℝ} (u : H1Box3 L) (k : Fin 4) (x : R3) : ℝ := (u.1 x : EuclideanSpace ℝ (Fin 4)) k

theorem memLp_h1c (L : ℝ) (u : H1Box3 L) (k : Fin 4) : MemLp (h1c u k) 2 (μBox3 L) :=
  (Lp.memLp ((EuclideanSpace.proj (𝕜 := ℝ) k).compLpL 2 (μBox3 L) u.1)).ae_eq
    ((EuclideanSpace.proj (𝕜 := ℝ) k).coeFn_compLp u.1)

theorem integrable_h1c_mul (L : ℝ) (u v : H1Box3 L) (i j : Fin 4) :
    Integrable (fun x => h1c u i x * h1c v j x) (μBox3 L) :=
  (memLp_h1c L u i).integrable_mul (memLp_h1c L v j)

/-- The identity-tensor energy as an explicit sum. -/
theorem h1AnisoBilin_one_eq (L : ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L (fun _ => 1) u v =
      ∫ x, ∑ j : Fin 3, h1c u j.succ x * h1c v j.succ x ∂(μBox3 L) := by
  unfold h1AnisoBilin
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [Matrix.one_mulVec, dotProduct]

/-- Where the gradient of `f` vanishes off `{A = 1}`, the `A`-energy against `f` is the
identity energy. -/
theorem h1AnisoBilin_eq_one_of_grad {L : ℝ} {A : AnisoMatR 3} (u f : H1Box3 L)
    (hf : ∀ᵐ x ∂(μBox3 L), A x ≠ 1 → ∀ j : Fin 3, h1c f j.succ x = 0) :
    h1AnisoBilin L A u f = h1AnisoBilin L (fun _ => 1) u f := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  by_cases hA : A x = 1
  · simp only [hA]
  · have h0 : (fun j : Fin 3 => (f.1 x : EuclideanSpace ℝ (Fin 4)) j.succ) = 0 :=
      funext fun j ↦ hx hA j
    simp only [h0, Matrix.mulVec_zero]

/-- Coordinates of `h1MulSmooth`. -/
theorem h1c_h1MulSmooth_ae (L : ℝ) {a : R3 → ℝ} (ha : ContDiff ℝ 2 a) (u : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), h1c (h1MulSmooth L ha u) 0 x = a x * h1c u 0 x ∧
      ∀ j : Fin 3, h1c (h1MulSmooth L ha u) j.succ x =
        a x * h1c u j.succ x + h1c u 0 x * gradVec a x j := by
  filter_upwards [h1MulSmooth_coeFn_ae L ha u] with x hx
  refine ⟨?_, fun j ↦ ?_⟩
  · change ((h1MulSmooth L ha u).1 x : EuclideanSpace ℝ (Fin 4)) 0 = _
    rw [hx]; simp [jet4Mul]
  · change ((h1MulSmooth L ha u).1 x : EuclideanSpace ℝ (Fin 4)) j.succ = _
    rw [hx]; simp [jet4Mul]

theorem h1c_sub_ae (L : ℝ) (u v : H1Box3 L) :
    ∀ᵐ x ∂(μBox3 L), ∀ k : Fin 4, h1c (u - v) k x = h1c u k x - h1c v k x := by
  filter_upwards [Lp.coeFn_sub u.1 v.1] with x hx k
  change ((u - v).1 x : EuclideanSpace ℝ (Fin 4)) k = _
  rw [Submodule.coe_sub, hx]; rfl

theorem h1c_embH1_ae {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    ∀ᵐ x ∂(μBox3 L), h1c (embH1 L hL φ hφ) 0 x = φ x ∧
      ∀ j : Fin 3, h1c (embH1 L hL φ hφ) j.succ x = gradVec φ x j := by
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).coeFn_toLp] with x hx
  refine ⟨?_, fun j ↦ ?_⟩
  · change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).toLp (jet4 φ) x) 0 = _
    rw [hx]; simp [jet4]
  · change ((memLp_two_μBox3_of_continuous L (continuous_jet4 hφ)).toLp (jet4 φ) x) j.succ = _
    rw [hx]; simp [jet4]

theorem integrable_gradDot (L : ℝ) (u v : H1Box3 L) :
    Integrable (fun x => ∑ j : Fin 3, h1c u j.succ x * h1c v j.succ x) (μBox3 L) :=
  integrable_finsetSum _ fun j _ ↦ integrable_h1c_mul L u v j.succ j.succ

/-- The identity energy is linear in the left slot (pointwise, no ellipticity needed). -/
theorem h1AnisoBilin_one_sub_left (L : ℝ) (u₁ u₂ v : H1Box3 L) :
    h1AnisoBilin L (fun _ => 1) u₁ v - h1AnisoBilin L (fun _ => 1) u₂ v =
      h1AnisoBilin L (fun _ => 1) (u₁ - u₂) v := by
  rw [h1AnisoBilin_one_eq, h1AnisoBilin_one_eq, h1AnisoBilin_one_eq,
    ← integral_sub (integrable_gradDot L u₁ v) (integrable_gradDot L u₂ v)]
  refine integral_congr_ae ?_
  filter_upwards [h1c_sub_ae L u₁ u₂] with x hx
  simp only [hx, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Collar form of the DtN difference (link L3c).** If the gradient of the test `φ` vanishes
wherever `A₁ ≠ 1` or `A₂ ≠ 1`, then
`⟨Λ₁ g, φ⟩ - ⟨Λ₂ g, φ⟩ = ∫ ∇w · ∇φ`, `w = u₁ - u₂` the difference of the two lifts of `g`. -/
theorem weakAnisoDtNPairing_sub_eq_collar {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3} (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₂ : IsAnisoElliptic c_min C_max A₂) (g : H1Box3 L) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφA : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ∀ j : Fin 3, gradVec φ x j = 0) :
    weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL φ hφ) -
        weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL φ hφ) =
      h1AnisoBilin L (fun _ => 1)
        (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g)
        (embH1 L hL φ hφ) := by
  unfold weakAnisoDtNPairing
  have hgr : ∀ {A : AnisoMatR 3}, (∀ x, A x ≠ 1 → A₁ x ≠ 1 ∨ A₂ x ≠ 1) →
      ∀ᵐ x ∂(μBox3 L), A x ≠ 1 → ∀ j : Fin 3, h1c (embH1 L hL φ hφ) j.succ x = 0 := by
    intro A hA
    filter_upwards [h1c_embH1_ae hL hφ] with x hx hAx j
    rw [hx.2 j]; exact hφA x (hA x hAx) j
  rw [h1AnisoBilin_eq_one_of_grad _ _ (hgr fun x h ↦ Or.inl h),
    h1AnisoBilin_eq_one_of_grad _ _ (hgr fun x h ↦ Or.inr h), h1AnisoBilin_one_sub_left]

/-- **The DtN difference as a shell integral (AH89 rung 2, piece b2, link 1).**
`ψ` is a `C²` cutoff vanishing on `∂Q_L` with `ψ = 1` and `∇ψ = 0` wherever `A₁ ≠ 1` or
`A₂ ≠ 1` (the known collar is `{A₁ = A₂ = 1}`). For `g ∈ H¹(Q_L)` and `h ∈ C²`, with
`w = u₁ - u₂` (the two lifts of `g`) and `v` the `A₂`-lift of `h`:
`⟨Λ₁ g, h⟩ - ⟨Λ₂ g, h⟩ = ∫_{Q_L} (w ∇v·∇ψ - v ∇w·∇ψ)`.
The integrand vanishes off `supp ∇ψ`, so only `w` on the shell enters. -/
theorem weakAnisoDtNPairing_sub_eq_shell {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3} (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j))
    (hE₁ : IsAnisoElliptic c_min C_max A₁) (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j))
    (hE₂ : IsAnisoElliptic c_min C_max A₂) {ψ : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψb : VanishesBoxBdryR L ψ)
    (hψA : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ψ x = 1 ∧ ∀ j : Fin 3, gradVec ψ x j = 0)
    (g : H1Box3 L) {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) :
    weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL h (hh.of_le (by norm_num))) -
        weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL h (hh.of_le (by norm_num))) =
      ∫ x, (h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
            weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 x *
          ∑ j : Fin 3, h1c (weakAnisoDirichletLift hL hc_min hA₂ hE₂
            (embH1 L hL h (hh.of_le (by norm_num)))) j.succ x * gradVec ψ x j -
        h1c (weakAnisoDirichletLift hL hc_min hA₂ hE₂ (embH1 L hL h (hh.of_le (by norm_num)))) 0 x *
          ∑ j : Fin 3, h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
            weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) j.succ x * gradVec ψ x j) ∂(μBox3 L) := by
  set e := embH1 L hL h (hh.of_le (by norm_num))
  set u₁ := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g
  set u₂ := weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
  set w := u₁ - u₂
  set v := weakAnisoDirichletLift hL hc_min hA₂ hE₂ e
  -- membership facts
  have hw : w ∈ H10Box3 L hL := by
    have := Submodule.sub_mem _ (weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ g)
      (weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ g)
    simpa [w] using this
  have hve : v - e ∈ H10Box3 L hL := weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ e
  have hψe : h1MulSmooth L hψ e ∈ H10Box3 L hL := by
    rw [show e = embH1 L hL h ((hh.of_le (by norm_num) : ContDiff ℝ 1 h)) from rfl,
      h1MulSmooth_embH1 hL hψ]
    exact embH1_mem_H10Box3 hL (hψ.mul hh) fun j y hy ↦ by
      obtain ⟨h1, h2⟩ := hψb j y hy; simp [h1, h2]
  have hψv : h1MulSmooth L hψ v ∈ H10Box3 L hL := by
    have := Submodule.add_mem _ (h1MulSmooth_mem_H10 hL hψ hve) hψe
    rwa [h1MulSmooth_sub, sub_add_cancel] at this
  set f := v - h1MulSmooth L hψ v
  set z := w - h1MulSmooth L hψ w
  have hz : z ∈ H10Box3 L hL := Submodule.sub_mem _ hw (h1MulSmooth_mem_H10 hL hψ hw)
  -- each pairing is the energy against `f`
  have hPk : ∀ {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
      (hE : IsAnisoElliptic c_min C_max A),
      weakAnisoDtNPairing hL hc_min hA hE g e =
        h1AnisoBilin L A (weakAnisoDirichletLift hL hc_min hA hE g) f := by
    intro A hA hE
    have harm := weakAnisoDirichletLift_harmonic hL hc_min hA hE g
    unfold weakAnisoDtNPairing
    have h1 := harm _ hve
    have h2 := harm _ hψv
    rw [h1AnisoBilin_sub_right hc_min hA hE] at h1
    rw [h1AnisoBilin_sub_right hc_min hA hE]
    linarith
  -- pointwise gradients of `f` and `z`
  have hfz : ∀ᵐ x ∂(μBox3 L), (∀ j : Fin 3, h1c f j.succ x =
      h1c v j.succ x - (ψ x * h1c v j.succ x + h1c v 0 x * gradVec ψ x j)) ∧
      (∀ j : Fin 3, h1c z j.succ x =
      h1c w j.succ x - (ψ x * h1c w j.succ x + h1c w 0 x * gradVec ψ x j)) := by
    filter_upwards [h1c_sub_ae L v (h1MulSmooth L hψ v), h1c_sub_ae L w (h1MulSmooth L hψ w),
      h1c_h1MulSmooth_ae L hψ v, h1c_h1MulSmooth_ae L hψ w] with x h1 h2 h3 h4
    exact ⟨fun j ↦ by rw [h1, h3.2], fun j ↦ by rw [h2, h4.2]⟩
  have hvan : ∀ {A : AnisoMatR 3}, (∀ x, A x ≠ 1 → A₁ x ≠ 1 ∨ A₂ x ≠ 1) →
      (∀ᵐ x ∂(μBox3 L), A x ≠ 1 → ∀ j : Fin 3, h1c f j.succ x = 0) ∧
      (∀ᵐ x ∂(μBox3 L), A x ≠ 1 → ∀ j : Fin 3, h1c z j.succ x = 0) := by
    intro A hA
    constructor
    · filter_upwards [hfz] with x hx hAx j
      obtain ⟨h1, h2⟩ := hψA x (hA x hAx)
      rw [hx.1 j, h1, h2 j]; ring
    · filter_upwards [hfz] with x hx hAx j
      obtain ⟨h1, h2⟩ := hψA x (hA x hAx)
      rw [hx.2 j, h1, h2 j]; ring
  have hP₁ := hPk hA₁ hE₁
  have hP₂ := hPk hA₂ hE₂
  rw [h1AnisoBilin_eq_one_of_grad _ _ (hvan fun x h ↦ Or.inl h).1] at hP₁
  rw [h1AnisoBilin_eq_one_of_grad _ _ (hvan fun x h ↦ Or.inr h).1] at hP₂
  -- the `A₂`-harmonicity of `v` against `z ∈ H¹₀`
  have hz0 : h1AnisoBilin L (fun _ => 1) v z = 0 := by
    rw [← h1AnisoBilin_eq_one_of_grad _ _ (hvan (A := A₂) fun x h ↦ Or.inr h).2]
    exact weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ e z hz
  rw [hP₁, hP₂, h1AnisoBilin_one_sub_left]
  change h1AnisoBilin L (fun _ => 1) w f = _
  rw [← sub_zero (h1AnisoBilin L (fun _ => 1) w f), ← hz0, h1AnisoBilin_one_eq,
    h1AnisoBilin_one_eq, ← integral_sub (integrable_gradDot L w f) (integrable_gradDot L v z)]
  refine integral_congr_ae ?_
  filter_upwards [hfz] with x hx
  simp only [hx.1, hx.2, Fin.sum_univ_three]
  ring

/-- **Weak Caccioppoli inequality (identity tensor).** If `w ∈ H¹(Q_L)` is weakly harmonic
against the single test `ζ (ζ w)`, then `∫ ζ² |∇w|² ≤ 4 ∫ w² |∇ζ|²`. No smoothness of `w`. -/
theorem weak_caccioppoli (L : ℝ) {ζ : R3 → ℝ} (hζ : ContDiff ℝ 2 ζ) {K : ℝ}
    (hζ1 : ∀ x, |ζ x| ≤ 1) (hK : ∀ x j, |gradVec ζ x j| ≤ K) (w : H1Box3 L)
    (h0 : h1AnisoBilin L (fun _ => 1) w (h1MulSmooth L hζ (h1MulSmooth L hζ w)) = 0) :
    ∫ x, ζ x ^ 2 * ∑ j : Fin 3, h1c w j.succ x ^ 2 ∂(μBox3 L) ≤
      4 * ∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec ζ x j ^ 2 ∂(μBox3 L) := by
  have hζc : Continuous ζ := hζ.continuous
  have hgc : ∀ j : Fin 3, Continuous fun x => gradVec ζ x j := fun j ↦
    continuous_gradVec_coord_h1 (hζ.of_le (by norm_num)) j
  have hm : ∀ k, AEStronglyMeasurable (h1c w k) (μBox3 L) := fun k ↦
    (memLp_h1c L w k).aestronglyMeasurable
  have hI1 : Integrable (fun x => ζ x ^ 2 * ∑ j : Fin 3, h1c w j.succ x ^ 2) (μBox3 L) := by
    refine Integrable.mono' (integrable_gradDot L w w) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (hζc.aestronglyMeasurable.pow 2).mul
        (Finset.aestronglyMeasurable_fun_sum _ fun (j : Fin 3) _ ↦ (hm j.succ).pow 2)
    · have hs : 0 ≤ ∑ j : Fin 3, h1c w j.succ x ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hz : ζ x ^ 2 ≤ 1 := by
        have := hζ1 x; rw [← sq_abs]; nlinarith [abs_nonneg (ζ x)]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hs)]
      simp only [← sq]
      nlinarith [mul_le_mul_of_nonneg_right hz hs]
  have hI2 : Integrable (fun x => h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec ζ x j ^ 2)
      (μBox3 L) := by
    refine Integrable.mono' ((integrable_h1c_mul L w w 0 0).const_mul (3 * K ^ 2)) ?_
      (Eventually.of_forall fun x ↦ ?_)
    · exact ((hm 0).pow 2).mul
        (Finset.aestronglyMeasurable_fun_sum _ fun (j : Fin 3) _ ↦
          ((hgc j).aestronglyMeasurable.pow 2))
    · have hs : 0 ≤ ∑ j : Fin 3, gradVec ζ x j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hb : ∑ j : Fin 3, gradVec ζ x j ^ 2 ≤ 3 * K ^ 2 := by
        have : ∀ j, gradVec ζ x j ^ 2 ≤ K ^ 2 := fun j ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hK x j) 2
        simpa [Fin.sum_univ_three] using
          (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ this j).trans_eq (by simp)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hs)]
      nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (h1c w 0 x))]
  have key : ∫ x, ((1 / 2) * (ζ x ^ 2 * ∑ j : Fin 3, h1c w j.succ x ^ 2) -
      2 * (h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec ζ x j ^ 2)) ∂(μBox3 L) ≤ 0 := by
    rw [← h0, h1AnisoBilin_one_eq]
    refine integral_mono_ae ((hI1.const_mul _).sub (hI2.const_mul _))
      (integrable_gradDot L _ _) ?_
    filter_upwards [h1c_h1MulSmooth_ae L hζ (h1MulSmooth L hζ w), h1c_h1MulSmooth_ae L hζ w]
      with x h1 h2
    simp only [h1.2, h2.1, h2.2, Fin.sum_univ_three]
    nlinarith [sq_nonneg (ζ x * h1c w (0 : Fin 3).succ x + 2 * h1c w 0 x * gradVec ζ x 0),
      sq_nonneg (ζ x * h1c w (1 : Fin 3).succ x + 2 * h1c w 0 x * gradVec ζ x 1),
      sq_nonneg (ζ x * h1c w (2 : Fin 3).succ x + 2 * h1c w 0 x * gradVec ζ x 2)]
  rw [integral_sub (hI1.const_mul _) (hI2.const_mul _), integral_const_mul,
    integral_const_mul] at key
  linarith

/-- The two-lift difference `w = u₁ - u₂` satisfies the weak Caccioppoli inequality for any
cutoff `ζ` with `ζ = 0`, `∇ζ = 0` where `A₁ ≠ 1` or `A₂ ≠ 1`. -/
theorem weakAnisoDirichletLift_sub_caccioppoli {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    (g : H1Box3 L) {ζ : R3 → ℝ} (hζ : ContDiff ℝ 2 ζ) {K : ℝ}
    (hζ1 : ∀ x, |ζ x| ≤ 1) (hK : ∀ x j, |gradVec ζ x j| ≤ K)
    (hζA : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ζ x = 0 ∧ ∀ j : Fin 3, gradVec ζ x j = 0) :
    ∫ x, ζ x ^ 2 * ∑ j : Fin 3, h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
        weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) j.succ x ^ 2 ∂(μBox3 L) ≤
      4 * ∫ x, h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
        weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 x ^ 2 *
          ∑ j : Fin 3, gradVec ζ x j ^ 2 ∂(μBox3 L) := by
  set u₁ := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g
  set u₂ := weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
  set w := u₁ - u₂
  have hw : w ∈ H10Box3 L hL := by
    have := Submodule.sub_mem _ (weakAnisoDirichletLift_sub_mem hL hc_min hA₁ hE₁ g)
      (weakAnisoDirichletLift_sub_mem hL hc_min hA₂ hE₂ g)
    simpa [w] using this
  set φ := h1MulSmooth L hζ (h1MulSmooth L hζ w)
  have hφ : φ ∈ H10Box3 L hL := h1MulSmooth_mem_H10 hL hζ (h1MulSmooth_mem_H10 hL hζ hw)
  have hgr : ∀ {A : AnisoMatR 3}, (∀ x, A x ≠ 1 → A₁ x ≠ 1 ∨ A₂ x ≠ 1) →
      ∀ᵐ x ∂(μBox3 L), A x ≠ 1 → ∀ j : Fin 3, h1c φ j.succ x = 0 := by
    intro A hA
    filter_upwards [h1c_h1MulSmooth_ae L hζ (h1MulSmooth L hζ w), h1c_h1MulSmooth_ae L hζ w]
      with x h1 h2 hAx j
    obtain ⟨hz, hg⟩ := hζA x (hA x hAx)
    rw [h1.2, h2.1, hz, hg j]; ring
  refine weak_caccioppoli L hζ hζ1 hK w ?_
  have e₁ := weakAnisoDirichletLift_harmonic hL hc_min hA₁ hE₁ g φ hφ
  have e₂ := weakAnisoDirichletLift_harmonic hL hc_min hA₂ hE₂ g φ hφ
  rw [h1AnisoBilin_eq_one_of_grad _ _ (hgr fun x h ↦ Or.inl h)] at e₁
  rw [h1AnisoBilin_eq_one_of_grad _ _ (hgr fun x h ↦ Or.inr h)] at e₂
  rw [← h1AnisoBilin_one_sub_left, e₁, e₂, sub_zero]

/-! ### Energy bounds and the shell estimate -/

/-- Cauchy–Schwarz on `L²` functions, in the `√` form. -/
theorem integral_abs_mul_le_sqrt {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x| * |g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
    (f := fun x => |f x|) (g := fun x => |g x|) (Eventually.of_forall fun x => abs_nonneg _)
    (Eventually.of_forall fun x => abs_nonneg _)
    (by rw [ENNReal.ofReal_ofNat]; simpa [Real.norm_eq_abs] using hf.norm)
    (by rw [ENNReal.ofReal_ofNat]; simpa [Real.norm_eq_abs] using hg.norm)
  simp only [Real.rpow_two, sq_abs] at h
  rwa [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h

theorem integrable_sq_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : Integrable (fun x => f x ^ 2) μ :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf

theorem h1ValNormSq_eq_h1c (L : ℝ) (u : H1Box3 L) :
    h1ValNormSq L u = ∫ x, h1c u 0 x ^ 2 ∂(μBox3 L) := by
  unfold h1ValNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [valProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((valProjCLM.compLp u.1) x) ((valProjCLM.compLp u.1) x) = _
  rw [hx]
  simp [valProjCLM, sq]

theorem h1GradNormSq_eq_h1c (L : ℝ) (u : H1Box3 L) :
    h1GradNormSq L u = ∫ x, ∑ j : Fin 3, h1c u j.succ x ^ 2 ∂(μBox3 L) := by
  unfold h1GradNormSq
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [gradProjCLM.coeFn_compLp u.1] with x hx
  change inner ℝ ((gradProjCLM.compLp u.1) x) ((gradProjCLM.compLp u.1) x) = _
  rw [hx, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [gradProjCLM, Real.norm_eq_abs, sq_abs]

theorem integral_h1c_succ_sq_le (L : ℝ) (u : H1Box3 L) (j : Fin 3) :
    ∫ x, h1c u j.succ x ^ 2 ∂(μBox3 L) ≤ h1GradNormSq L u := by
  rw [h1GradNormSq_eq_h1c]
  refine integral_mono (integrable_sq_of_memLp (memLp_h1c L u j.succ))
    (integrable_finsetSum _ fun (i : Fin 3) _ ↦ integrable_sq_of_memLp (memLp_h1c L u i.succ))
    fun x ↦ ?_
  exact Finset.single_le_sum (f := fun i : Fin 3 => h1c u i.succ x ^ 2)
    (fun i _ ↦ sq_nonneg _) (Finset.mem_univ j)

theorem sqrt_h1ValNormSq (L : ℝ) (u : H1Box3 L) :
    Real.sqrt (h1ValNormSq L u) = ‖h1ValLp L u‖ := Real.sqrt_sq (norm_nonneg _)

theorem sqrt_h1GradNormSq (L : ℝ) (u : H1Box3 L) :
    Real.sqrt (h1GradNormSq L u) = ‖h1GradLp L u‖ := Real.sqrt_sq (norm_nonneg _)

/-- **Gradient energy bound for the lift**: `‖∇u_g‖ ≤ (C_max / c_min) ‖∇g‖`. -/
theorem weakAnisoDirichletLift_grad_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) :
    Real.sqrt (h1GradNormSq L (weakAnisoDirichletLift hL hc_min hA hE g)) ≤
      C_max / c_min * Real.sqrt (h1GradNormSq L g) := by
  set ug := weakAnisoDirichletLift hL hc_min hA hE g
  have hB : h1AnisoBilin L A ug ug = h1AnisoBilin L A ug g := by
    have := weakAnisoDirichletLift_harmonic hL hc_min hA hE g (ug - g)
      (weakAnisoDirichletLift_sub_mem hL hc_min hA hE g)
    rw [h1AnisoBilin_sub_right hc_min hA hE] at this; linarith
  have hlo := h1AnisoBilin_ge_elliptic hc_min hA hE ug
  have hup := (le_abs_self _).trans (abs_h1AnisoBilin_le hc_min hA hE ug g)
  have hCnn : 0 ≤ C_max := by
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  set G1 := Real.sqrt (h1GradNormSq L ug)
  set G0 := Real.sqrt (h1GradNormSq L g)
  have hG1 : 0 ≤ G1 := Real.sqrt_nonneg _
  have hG0 : 0 ≤ G0 := Real.sqrt_nonneg _
  have hsq : h1GradNormSq L ug = G1 ^ 2 :=
    (Real.sq_sqrt (by unfold h1GradNormSq; positivity)).symm
  rw [hsq, hB] at hlo
  rw [div_mul_eq_mul_div, le_div_iff₀ hc_min]
  rcases hG1.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; positivity
  · nlinarith

/-- **Value bound for the lift**: `‖u_g‖ ≤ ‖g‖ + L (1 + C_max / c_min) ‖∇g‖` (Poincaré on
`u_g - g ∈ H¹₀`). -/
theorem weakAnisoDirichletLift_val_le {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {A : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous (fun x => A x i j))
    (hE : IsAnisoElliptic c_min C_max A) (g : H1Box3 L) :
    Real.sqrt (h1ValNormSq L (weakAnisoDirichletLift hL hc_min hA hE g)) ≤
      Real.sqrt (h1ValNormSq L g) + L * (1 + C_max / c_min) * Real.sqrt (h1GradNormSq L g) := by
  have hgr := weakAnisoDirichletLift_grad_le hL hc_min hA hE g
  set ug := weakAnisoDirichletLift hL hc_min hA hE g
  have he := weakAnisoDirichletLift_sub_mem hL hc_min hA hE g
  have hP := h10_poincare_ineq hL he
  rw [sqrt_h1GradNormSq, sqrt_h1GradNormSq] at hgr
  rw [sqrt_h1ValNormSq, sqrt_h1ValNormSq, sqrt_h1GradNormSq]
  unfold h1ValNormSq h1GradNormSq at hP
  have hve : ‖h1ValLp L (ug - g)‖ ≤ L * ‖h1GradLp L (ug - g)‖ := by
    have h2 : ‖h1ValLp L (ug - g)‖ ^ 2 ≤ (L * ‖h1GradLp L (ug - g)‖) ^ 2 := by
      nlinarith [sq_nonneg (‖h1GradLp L (ug - g)‖), sq_nonneg L]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hge : ‖h1GradLp L (ug - g)‖ ≤ ‖h1GradLp L ug‖ + ‖h1GradLp L g‖ := by
    rw [map_sub]; exact norm_sub_le _ _
  have hvu : ‖h1ValLp L ug‖ ≤ ‖h1ValLp L g‖ + ‖h1ValLp L (ug - g)‖ := by
    rw [map_sub]
    calc ‖h1ValLp L ug‖ = ‖h1ValLp L g + (h1ValLp L ug - h1ValLp L g)‖ := by abel_nf
      _ ≤ _ := norm_add_le _ _
  have hCc : 0 ≤ C_max / c_min := by
    have := (norm_nonneg (h1GradLp L ug)).trans hgr
    by_contra hneg
    push Not at hneg
    have hg0 : ‖h1GradLp L g‖ = 0 := by
      nlinarith [norm_nonneg (h1GradLp L g), norm_nonneg (h1GradLp L ug)]
    have : C_max / c_min * ‖h1GradLp L g‖ = 0 := by rw [hg0, mul_zero]
    have h1 := ((hE 0).2 ![1, 0, 0]).1; have h2 := ((hE 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2
    exact absurd (div_nonneg (by linarith) hc_min.le) (not_le.2 hneg)
  have := mul_le_mul_of_nonneg_left (hge.trans (add_le_add_left hgr _)) hL.le
  nlinarith [norm_nonneg (h1GradLp L g)]

/-- **Abstract shell estimate.** `ψ` has `|∂ⱼψ| ≤ Kψ` and `ζ = 1` wherever `∇ψ ≠ 0`, `|ζ| ≤ 1`;
if `w` obeys the Caccioppoli bound for `ζ`, the shell integral of `shell` is at most
`3 Kψ (‖ζ w‖ ‖∇v‖ + 2 ‖v‖ ‖w ∇ζ‖)`. -/
theorem abs_shell_integral_le (L : ℝ) {ψ ζ : R3 → ℝ} (hζ : ContDiff ℝ 2 ζ) {Kψ : ℝ}
    (hKψ : ∀ x j, |gradVec ψ x j| ≤ Kψ) (hζ1 : ∀ x, |ζ x| ≤ 1)
    (hψζ : ∀ x j, gradVec ψ x j ≠ 0 → ζ x = 1) (w v : H1Box3 L)
    (hcacc : ∫ x, ζ x ^ 2 * ∑ j : Fin 3, h1c w j.succ x ^ 2 ∂(μBox3 L) ≤
      4 * ∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec ζ x j ^ 2 ∂(μBox3 L)) :
    |∫ x, (h1c w 0 x * ∑ j : Fin 3, h1c v j.succ x * gradVec ψ x j -
        h1c v 0 x * ∑ j : Fin 3, h1c w j.succ x * gradVec ψ x j) ∂(μBox3 L)| ≤
      3 * Kψ * (Real.sqrt (∫ x, (ζ x * h1c w 0 x) ^ 2 ∂(μBox3 L)) *
          Real.sqrt (h1GradNormSq L v) +
        2 * Real.sqrt (h1ValNormSq L v) *
          Real.sqrt (∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec ζ x j ^ 2 ∂(μBox3 L))) := by
  have hK0 : 0 ≤ Kψ := (abs_nonneg _).trans (hKψ 0 0)
  have hζc : Continuous ζ := hζ.continuous
  have hmζ : ∀ k, MemLp (fun x => ζ x * h1c w k x) 2 (μBox3 L) := fun k ↦
    (memLp_h1c L w k).of_le (hζc.aestronglyMeasurable.mul (memLp_h1c L w k).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hζ1 x))
  -- pointwise bound
  set F : R3 → ℝ := fun x => ∑ j : Fin 3, (|ζ x * h1c w 0 x| * |h1c v j.succ x| +
    |h1c v 0 x| * |ζ x * h1c w j.succ x|)
  have hpt : ∀ x, |h1c w 0 x * ∑ j : Fin 3, h1c v j.succ x * gradVec ψ x j -
      h1c v 0 x * ∑ j : Fin 3, h1c w j.succ x * gradVec ψ x j| ≤ Kψ * F x := by
    intro x
    have hj : ∀ j : Fin 3, |h1c w 0 x * (h1c v j.succ x * gradVec ψ x j) -
        h1c v 0 x * (h1c w j.succ x * gradVec ψ x j)| ≤
        Kψ * (|ζ x * h1c w 0 x| * |h1c v j.succ x| + |h1c v 0 x| * |ζ x * h1c w j.succ x|) := by
      intro j
      by_cases hz : gradVec ψ x j = 0
      · simp only [hz, mul_zero, sub_zero, abs_zero]; positivity
      · rw [hψζ x j hz, one_mul, one_mul]
        calc _ = |gradVec ψ x j| * |h1c w 0 x * h1c v j.succ x - h1c v 0 x * h1c w j.succ x| := by
                rw [← abs_mul]; ring_nf
          _ ≤ Kψ * (|h1c w 0 x| * |h1c v j.succ x| + |h1c v 0 x| * |h1c w j.succ x|) := by
                refine mul_le_mul (hKψ x j) ?_ (abs_nonneg _) hK0
                rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hj j)
  have hFi : Integrable F (μBox3 L) :=
    integrable_finsetSum _ fun j _ ↦
      ((hmζ 0).abs.integrable_mul (memLp_h1c L v j.succ).abs).add
        ((memLp_h1c L v 0).abs.integrable_mul (hmζ j.succ).abs)
  have hint : |∫ x, (h1c w 0 x * ∑ j : Fin 3, h1c v j.succ x * gradVec ψ x j -
        h1c v 0 x * ∑ j : Fin 3, h1c w j.succ x * gradVec ψ x j) ∂(μBox3 L)| ≤
      Kψ * ∫ x, F x ∂(μBox3 L) := by
    rw [← integral_const_mul]
    exact (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun x ↦ abs_nonneg _) (hFi.const_mul _) (Eventually.of_forall hpt))
  -- Cauchy–Schwarz term by term
  set A := Real.sqrt (∫ x, (ζ x * h1c w 0 x) ^ 2 ∂(μBox3 L))
  set G := Real.sqrt (h1GradNormSq L v)
  set V := Real.sqrt (h1ValNormSq L v)
  set Q := Real.sqrt (∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec ζ x j ^ 2 ∂(μBox3 L))
  have h1 : ∀ j : Fin 3, ∫ x, |ζ x * h1c w 0 x| * |h1c v j.succ x| ∂(μBox3 L) ≤ A * G := by
    intro j
    refine (integral_abs_mul_le_sqrt _ (hmζ 0) (memLp_h1c L v j.succ)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_h1c_succ_sq_le L v j))
      (Real.sqrt_nonneg _)
  have h2 : ∀ j : Fin 3, ∫ x, |h1c v 0 x| * |ζ x * h1c w j.succ x| ∂(μBox3 L) ≤ V * (2 * Q) := by
    intro j
    refine (integral_abs_mul_le_sqrt _ (memLp_h1c L v 0) (hmζ j.succ)).trans ?_
    rw [← h1ValNormSq_eq_h1c]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hle : ∫ x, (ζ x * h1c w j.succ x) ^ 2 ∂(μBox3 L) ≤
        ∫ x, ζ x ^ 2 * ∑ i : Fin 3, h1c w i.succ x ^ 2 ∂(μBox3 L) := by
      refine integral_mono (integrable_sq_of_memLp (hmζ j.succ)) ?_ fun x ↦ ?_
      · have : (fun x => ζ x ^ 2 * ∑ i : Fin 3, h1c w i.succ x ^ 2) =
            fun x => ∑ i : Fin 3, (ζ x * h1c w i.succ x) ^ 2 := by
          funext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [this]
        exact integrable_finsetSum _ fun i _ ↦ integrable_sq_of_memLp (hmζ i.succ)
      · rw [mul_pow, Finset.mul_sum]
        exact Finset.single_le_sum (f := fun i : Fin 3 => ζ x ^ 2 * h1c w i.succ x ^ 2)
          (fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ j)
    calc Real.sqrt _ ≤ Real.sqrt (4 * (Q ^ 2)) := by
          refine Real.sqrt_le_sqrt (hle.trans (hcacc.trans_eq ?_))
          rw [Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _)
            (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))]
      _ = 2 * Q := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Real.sqrt_nonneg _),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum : ∫ x, F x ∂(μBox3 L) ≤ 3 * (A * G + 2 * V * Q) := by
    rw [integral_finsetSum _ fun j _ ↦ ((hmζ 0).abs.integrable_mul
      (memLp_h1c L v j.succ).abs).add ((memLp_h1c L v 0).abs.integrable_mul (hmζ j.succ).abs)]
    calc _ = ∑ j : Fin 3, (∫ x, |ζ x * h1c w 0 x| * |h1c v j.succ x| ∂(μBox3 L) +
          ∫ x, |h1c v 0 x| * |ζ x * h1c w j.succ x| ∂(μBox3 L)) :=
          Finset.sum_congr rfl fun j _ ↦ integral_add
            ((hmζ 0).abs.integrable_mul (memLp_h1c L v j.succ).abs)
            ((memLp_h1c L v 0).abs.integrable_mul (hmζ j.succ).abs)
      _ ≤ ∑ _j : Fin 3, (A * G + V * (2 * Q)) :=
          Finset.sum_le_sum fun j _ ↦ add_le_add (h1 j) (h2 j)
      _ = 3 * (A * G + 2 * V * Q) := by simp; ring
  calc _ ≤ Kψ * ∫ x, F x ∂(μBox3 L) := hint
    _ ≤ Kψ * (3 * (A * G + 2 * V * Q)) := mul_le_mul_of_nonneg_left hsum hK0
    _ = _ := by ring

/-- **Shell estimate for the DtN difference (link 1, final form).** With the cutoffs `ψ`
(`ψ = 1`, `∇ψ = 0` off the collar, `0` on `∂Q_L`, `|∂ⱼψ| ≤ Kψ`) and `ζ` (`ζ = 0`, `∇ζ = 0` off
the collar, `|ζ| ≤ 1`, `|∂ⱼζ| ≤ Kζ`, `ζ = 1` where `∇ψ ≠ 0`), for `g ∈ H¹` and `h ∈ C²`:
`|⟨Λ₁ g, h⟩ - ⟨Λ₂ g, h⟩| ≤ 6 Kψ (1 + L) (1 + C_max / c_min) (‖ζ w‖ + ‖w ∇ζ‖) ‖h‖_{H¹}`,
`w = u₁ - u₂`. Both `w`-norms live on `supp ζ`, inside the collar. -/
theorem abs_weakAnisoDtNPairing_sub_le_shell {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    (hA₁ : ∀ i j : Fin 3, Continuous (fun x => A₁ x i j)) (hE₁ : IsAnisoElliptic c_min C_max A₁)
    (hA₂ : ∀ i j : Fin 3, Continuous (fun x => A₂ x i j)) (hE₂ : IsAnisoElliptic c_min C_max A₂)
    {ψ ζ : R3 → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψb : VanishesBoxBdryR L ψ)
    (hψA : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ψ x = 1 ∧ ∀ j : Fin 3, gradVec ψ x j = 0)
    {Kψ : ℝ} (hKψ : ∀ x j, |gradVec ψ x j| ≤ Kψ)
    (hζ : ContDiff ℝ 2 ζ) {Kζ : ℝ} (hζ1 : ∀ x, |ζ x| ≤ 1) (hKζ : ∀ x j, |gradVec ζ x j| ≤ Kζ)
    (hζA : ∀ x, (A₁ x ≠ 1 ∨ A₂ x ≠ 1) → ζ x = 0 ∧ ∀ j : Fin 3, gradVec ζ x j = 0)
    (hψζ : ∀ x j, gradVec ψ x j ≠ 0 → ζ x = 1)
    (g : H1Box3 L) {h : R3 → ℝ} (hh : ContDiff ℝ 2 h) :
    |weakAnisoDtNPairing hL hc_min hA₁ hE₁ g (embH1 L hL h (hh.of_le (by norm_num))) -
        weakAnisoDtNPairing hL hc_min hA₂ hE₂ g (embH1 L hL h (hh.of_le (by norm_num)))| ≤
      6 * Kψ * (1 + L) * (1 + C_max / c_min) *
        (Real.sqrt (∫ x, (ζ x * h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
            weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 x) ^ 2 ∂(μBox3 L)) +
          Real.sqrt (∫ x, h1c (weakAnisoDirichletLift hL hc_min hA₁ hE₁ g -
            weakAnisoDirichletLift hL hc_min hA₂ hE₂ g) 0 x ^ 2 *
              ∑ j : Fin 3, gradVec ζ x j ^ 2 ∂(μBox3 L))) *
        Real.sqrt (h1ValNormSq L (embH1 L hL h (hh.of_le (by norm_num))) +
          h1GradNormSq L (embH1 L hL h (hh.of_le (by norm_num)))) := by
  rw [weakAnisoDtNPairing_sub_eq_shell hL hc_min hA₁ hE₁ hA₂ hE₂ hψ hψb hψA g hh]
  set e := embH1 L hL h (hh.of_le (by norm_num))
  set w := weakAnisoDirichletLift hL hc_min hA₁ hE₁ g - weakAnisoDirichletLift hL hc_min hA₂ hE₂ g
  set v := weakAnisoDirichletLift hL hc_min hA₂ hE₂ e
  have hb := abs_shell_integral_le L hζ hKψ hζ1 hψζ w v
    (weakAnisoDirichletLift_sub_caccioppoli hL hc_min hA₁ hE₁ hA₂ hE₂ g hζ hζ1 hKζ hζA)
  have hgv := weakAnisoDirichletLift_grad_le hL hc_min hA₂ hE₂ e
  have hvv := weakAnisoDirichletLift_val_le hL hc_min hA₂ hE₂ e
  set Aw := Real.sqrt (∫ x, (ζ x * h1c w 0 x) ^ 2 ∂(μBox3 L))
  set Qw := Real.sqrt (∫ x, h1c w 0 x ^ 2 * ∑ j : Fin 3, gradVec ζ x j ^ 2 ∂(μBox3 L))
  set N := Real.sqrt (h1ValNormSq L e + h1GradNormSq L e)
  have hV0 : 0 ≤ h1ValNormSq L e := by unfold h1ValNormSq; positivity
  have hG0 : 0 ≤ h1GradNormSq L e := by unfold h1GradNormSq; positivity
  have hVN : Real.sqrt (h1ValNormSq L e) ≤ N := Real.sqrt_le_sqrt (by linarith)
  have hGN : Real.sqrt (h1GradNormSq L e) ≤ N := Real.sqrt_le_sqrt (by linarith)
  have hK0 : 0 ≤ Kψ := (abs_nonneg _).trans (hKψ 0 0)
  have hCc : 0 ≤ C_max / c_min := by
    have h1 := ((hE₁ 0).2 ![1, 0, 0]).1; have h2 := ((hE₁ 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2
    exact div_nonneg (by linarith) hc_min.le
  have hA0 : 0 ≤ Aw := Real.sqrt_nonneg _
  have hQ0 : 0 ≤ Qw := Real.sqrt_nonneg _
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hGv0 : 0 ≤ Real.sqrt (h1GradNormSq L v) := Real.sqrt_nonneg _
  have hVv0 : 0 ≤ Real.sqrt (h1ValNormSq L v) := Real.sqrt_nonneg _
  -- `‖∇v‖ ≤ (C/c) N`, `‖v‖ ≤ (1 + L (1 + C/c)) N`
  have hG' : Real.sqrt (h1GradNormSq L v) ≤ C_max / c_min * N :=
    hgv.trans (mul_le_mul_of_nonneg_left hGN hCc)
  have hV' : Real.sqrt (h1ValNormSq L v) ≤ (1 + L * (1 + C_max / c_min)) * N := by
    have := mul_le_mul_of_nonneg_left hGN (by positivity : 0 ≤ L * (1 + C_max / c_min))
    nlinarith
  refine hb.trans ?_
  have hX : Aw * Real.sqrt (h1GradNormSq L v) + 2 * Real.sqrt (h1ValNormSq L v) * Qw ≤
      2 * (1 + L) * (1 + C_max / c_min) * (Aw + Qw) * N := by
    have e1 : Aw * Real.sqrt (h1GradNormSq L v) ≤ Aw * (C_max / c_min * N) :=
      mul_le_mul_of_nonneg_left hG' hA0
    have e2 : Real.sqrt (h1ValNormSq L v) * Qw ≤ (1 + L * (1 + C_max / c_min)) * N * Qw :=
      mul_le_mul_of_nonneg_right hV' hQ0
    nlinarith [mul_nonneg hA0 hN0, mul_nonneg hQ0 hN0, mul_nonneg (mul_nonneg hA0 hN0) hCc,
      mul_nonneg (mul_nonneg hA0 hN0) hL.le, mul_nonneg (mul_nonneg (mul_nonneg hA0 hN0) hCc) hL.le,
      mul_nonneg (mul_nonneg hQ0 hN0) hL.le, mul_nonneg (mul_nonneg hQ0 hN0) hCc]
  calc 3 * Kψ * (Aw * Real.sqrt (h1GradNormSq L v) + 2 * Real.sqrt (h1ValNormSq L v) * Qw)
      ≤ 3 * Kψ * (2 * (1 + L) * (1 + C_max / c_min) * (Aw + Qw) * N) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceShellDtN3D
