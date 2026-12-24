/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Half-ball Green identity with a Cauchy-data flux (AH89, rung 2, piece a1)

Rung 2 of AH89 is log-log stability of single-face partial-data Calderón. **The brief's form
`‖γ₁ - γ₂‖_{L^∞} ≤ C (log log 1/ε)^{-α}` with no a priori bound is false**: every published
log-log result (Heck–Wang 2006; Lai, arXiv 1304.2250; Caro–Dos Santos Ferreira–Ruiz,
arXiv 1405.1217) assumes an a priori smoothness bound (`C^{1,σ} ∩ H^{3/2+σ}`, resp.
`W^{2,∞} ∩ H^{2+σ}`, norm `≤ M`) and the constant depends on `M`. The rung-2 target therefore
carries the a priori bound as a hypothesis.

The first piece of that route is boundary quantitative unique continuation from the face. This
file proves its integral identity: on a half ball `B̄(P, s) ∩ {x_last > 0}` (any centre `P`,
in particular one below the face), with the Euler operator `Z_P f x = f' x (x - P)`,

`∫_{half ball} ((Z_P f) g - f (Z_P g)) = ∫_{face} w (g ∂ₙ f - f ∂ₙ g)`,
`w x = (s² - min (|x - P|, s)²) / 2`,

for `f, g` that are `C²` and harmonic on the half ball. The only boundary term is on the flat
face and involves only the Cauchy data of `f` and `g` there: the weight kills the spherical
part. With `f = u`, `g = Z_P u` this is the identity whose right side is bounded by the
Cauchy data of `u` (with up to two tangential derivatives, since `∂ₙ² u = -Δ' u` on the face),
which feeds the log-convexity step of the boundary three-ball inequality (next piece).

## Route

Coordinates `ℝⁿ⁺¹ = EuclideanSpace ℝ (Fin (n + 1))`, face `{x_last = 0}`. Fubini along each
coordinate (`MeasurableEquiv.piFinSuccAbove`), then the fundamental theorem of calculus on each
line for `τ ↦ w q` off the at most two points where the line meets the sphere
(`integral_eq_of_hasDerivAt_off_countable_of_le`). Tangential lines give `0`, normal half-lines
give `-(w q)` at the face. Summing over directions with `qⱼ = g ∂ⱼ f - f ∂ⱼ g` gives the identity.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D

open MeasureTheory Set Metric Filter
open scoped Topology
open MathlibExt.Analysis.Scattering.PartialDataSingleFaceStability3D

variable {n : ℕ}

local notation "𝔼" n => EuclideanSpace ℝ (Fin (n + 1))

/-- The point of `ℝⁿ⁺¹` with `j`-th coordinate `τ` and the other coordinates `x'`. -/
noncomputable def slicePt (j : Fin (n + 1)) (τ : ℝ) (x' : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) j τ x')

theorem slicePt_eq (j : Fin (n + 1)) (τ : ℝ) (x' : Fin n → ℝ) :
    slicePt j τ x' = slicePt j 0 x' + τ • EuclideanSpace.single j (1 : ℝ) := by
  ext k
  rcases j.eq_self_or_eq_succAbove k with rfl | ⟨k, rfl⟩
  · simp [slicePt]
  · simp [slicePt, Fin.succAbove_ne]

theorem slicePt_apply_self (j : Fin (n + 1)) (τ : ℝ) (x' : Fin n → ℝ) : slicePt j τ x' j = τ := by
  simp [slicePt]

/-- Fubini along the `j`-th coordinate. -/
theorem integral_eq_integral_slice (j : Fin (n + 1)) {F : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hF : Integrable F) :
    ∫ x, F x = ∫ x', ∫ τ, F (slicePt j τ x') := by
  let e := (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
    (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) j)
  have he : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ ↦ ℝ) j).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)
  have hs : ∀ p : ℝ × (Fin n → ℝ), e.symm p = slicePt j p.1 p.2 := fun p ↦ rfl
  have h1 : ∫ x, F x = ∫ p, F (e.symm p) := by
    rw [← he.integral_comp' (fun p ↦ F (e.symm p))]; simp
  have hi : Integrable (fun p ↦ F (e.symm p)) (volume.prod volume) := by
    have := (he.symm).integrable_comp_emb e.symm.measurableEmbedding |>.mpr hF
    rw [← Measure.volume_eq_prod]; exact this
  rw [h1, Measure.volume_eq_prod, integral_prod_symm _ hi]
  rfl


/-- FTC on a line for a compactly supported function differentiable off a countable set. -/
theorem integral_deriv_line {φ φ' : ℝ → ℝ} {S : Set ℝ} (hS : S.Countable) (hc : Continuous φ)
    {R : ℝ} (hR : ∀ τ, R ≤ |τ| → φ τ = 0) (hd : ∀ τ ∉ S, HasDerivAt φ (φ' τ) τ)
    (hi : Integrable φ') :
    (∫ τ, φ' τ = 0) ∧ ∫ τ in Ioi 0, φ' τ = -φ 0 := by
  set R₁ := |R| + 1 with hR₁
  have hR₁0 : 0 < R₁ := by positivity
  have hR₁' : ∀ τ, R₁ ≤ |τ| → φ τ = 0 := fun τ h ↦ hR τ (by linarith [le_abs_self R])
  have hz : ∀ τ ∉ S, R₁ < |τ| → φ' τ = 0 := by
    intro τ hτS hτ
    have h0 : φ =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      have ho : IsOpen {σ : ℝ | R₁ < |σ|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [ho.mem_nhds hτ] with σ hσ using hR₁' σ hσ.le
    exact (hd τ hτS).unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq h0)
  have hSnull : ∀ᵐ τ : ℝ, τ ∉ S := (hS.measure_zero volume) |> measure_eq_zero_iff_ae_notMem.mp
  have hii : ∀ a b : ℝ, IntervalIntegrable φ' volume a b := fun a b ↦ hi.intervalIntegrable
  have hftc : ∀ a b : ℝ, a ≤ b → ∫ τ in a..b, φ' τ = φ b - φ a := fun a b hab ↦
    integral_eq_of_hasDerivAt_off_countable_of_le φ φ' hab hS hc.continuousOn
      (fun τ hτ ↦ hd τ hτ.2) (hii a b)
  constructor
  · have h1 : ∫ τ in Icc (-R₁) R₁, φ' τ = ∫ τ, φ' τ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hSnull] with τ hτS hτ
      apply hz τ hτS
      simp only [mem_Icc, not_and_or, not_le] at hτ
      rcases hτ with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h
    rw [← h1, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      hftc _ _ (by linarith),
      hR₁' _ (by simp [abs_of_pos hR₁0]), hR₁' _ (by simp [abs_of_pos hR₁0])]
    simp
  · have h1 : ∫ τ in Ioi 0, φ' τ = ∫ τ in Ioc 0 R₁, φ' τ := by
      apply setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Ioc_subset_Ioi_self
      filter_upwards [hSnull] with τ hτS hτ
      apply hz τ hτS
      simp only [Set.mem_sdiff, mem_Ioi, mem_Ioc, not_and_or, not_le] at hτ
      obtain ⟨h0, h | h⟩ := hτ
      · exact absurd h0 h
      · rw [abs_of_pos h0]; exact h
    rw [h1, ← intervalIntegral.integral_of_le hR₁0.le, hftc _ _ hR₁0.le,
      hR₁' _ (by simp [abs_of_pos hR₁0])]
    simp



/-- A line meets a sphere in at most two points. -/
theorem countable_line_sphere (b v : 𝔼 n) (j : Fin (n + 1)) (s : ℝ) :
    {τ : ℝ | ‖b + τ • EuclideanSpace.single j (1 : ℝ) - v‖ = s}.Countable := by
  set c := b - v
  set a := c j
  set k := s ^ 2 - ‖c‖ ^ 2 + a ^ 2
  refine (((countable_singleton (-√k - a)).insert (√k - a))).mono ?_
  intro τ hτ
  simp only [mem_ofPred_eq] at hτ
  have h1 : ‖b + τ • EuclideanSpace.single j (1 : ℝ) - v‖ ^ 2 = ‖c‖ ^ 2 + 2 * τ * a + τ ^ 2 := by
    rw [show b + τ • EuclideanSpace.single j (1 : ℝ) - v = c + τ • EuclideanSpace.single j 1 by
      simp only [c]; abel, norm_add_sq_real, inner_smul_right,
      EuclideanSpace.inner_single_right, norm_smul]
    simp [a]; ring
  have h2 : (τ + a) ^ 2 = k := by rw [hτ] at h1; simp only [k]; nlinarith
  have hk : 0 ≤ k := h2 ▸ sq_nonneg _
  have h3 : |τ + a| = √k := by rw [← h2, Real.sqrt_sq_eq_abs]
  rcases abs_eq (Real.sqrt_nonneg k) |>.mp h3 with h | h
  · left; linarith
  · right; simp only [mem_singleton_iff]; linarith


/-- The open upper half space `{x | 0 < x last}`. -/
def upperHalf (n : ℕ) : Set (𝔼 n) := {x | 0 < x (Fin.last n)}

/-- The flat face `{x | x last = 0}`, parametrised by the other coordinates. -/
noncomputable def face (x' : Fin n → ℝ) : 𝔼 n := slicePt (Fin.last n) 0 x'

theorem measurableSet_upperHalf : MeasurableSet (upperHalf n) :=
  (isOpen_lt continuous_const (by fun_prop)).measurableSet

/-- The boundary-flux slice identity in direction `j`: integrating `∂ⱼ (w q)` over the upper half
space, with `w = ballWeight s (· - P)`, gives `0` for a tangential direction and minus the face
integral of `w q` for the normal direction. -/
theorem integral_upperHalf_slice {P : 𝔼 n} {s : ℝ} (hs : 0 < s) {q : (𝔼 n) → ℝ}
    (hq : ContDiff ℝ 1 q) (j : Fin (n + 1)) :
    ∫ x in upperHalf n, (ballWeight s (x - P) * fderiv ℝ q x (EuclideanSpace.single j 1) -
        (closedBall P s).indicator (fun x ↦ (x - P) j * q x) x) =
      if j = Fin.last n then -∫ x', ballWeight s (face x' - P) * q (face x') else 0 := by
  set e : 𝔼 n := EuclideanSpace.single j (1 : ℝ) with he_def
  set w : (𝔼 n) → ℝ := fun x ↦ ballWeight s (x - P) with hw_def
  set g : (𝔼 n) → ℝ := fun x ↦ (x - P) j * q x with hg_def
  set D : (𝔼 n) → ℝ := fun x ↦ w x * fderiv ℝ q x e - (closedBall P s).indicator g x with hD_def
  have hw : Continuous w :=
    (ballWeight_lipschitz hs.le).continuous.comp (continuous_id.sub continuous_const)
  have hwz : ∀ x, x ∉ closedBall P s → w x = 0 := fun x hx ↦ ballWeight_eq_zero (by
    simpa [mem_closedBall, dist_eq_norm] using hx)
  have hdq : Continuous fun x ↦ fderiv ℝ q x e :=
    (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgc : Continuous g := by
    have : Continuous fun x : 𝔼 n ↦ (x - P) j := by fun_prop
    exact this.mul hq.continuous
  have hD1 : Continuous fun x ↦ w x * fderiv ℝ q x e := hw.mul hdq
  have hDint : Integrable D := by
    refine Integrable.sub ?_ ?_
    · exact hD1.integrable_of_hasCompactSupport
        ((HasCompactSupport.intro (isCompact_closedBall P s) hwz).mul_right)
    · exact (hgc.continuousOn.integrableOn_compact (isCompact_closedBall P s)).integrable_indicator
        measurableSet_closedBall
  -- slice facts
  have hslice : ∀ x' : Fin n → ℝ,
      (∫ τ, D (slicePt j τ x') = 0) ∧
        ∫ τ in Ioi 0, D (slicePt j τ x') = -(w (slicePt j 0 x') * q (slicePt j 0 x')) := by
    intro x'
    set b := slicePt j 0 x'
    set path : ℝ → 𝔼 n := fun τ ↦ b + τ • e with hpath_def
    have hsp : ∀ τ, slicePt j τ x' = path τ := fun τ ↦ slicePt_eq j τ x'
    simp only [hsp]
    have hpc : Continuous path := continuous_const.add (continuous_id.smul continuous_const)
    have hpd : ∀ τ, HasDerivAt path e τ := fun τ ↦ by
      have h := ((hasDerivAt_id τ).smul_const e).const_add b
      rw [one_smul] at h; exact h
    have hne : ‖e‖ = 1 := by simp [he_def]
    set R := ‖b - P‖ + s + 1
    have hfar : ∀ τ, R ≤ |τ| → s < ‖path τ - P‖ := by
      intro τ hτ
      have h1 : ‖τ • e‖ ≤ ‖path τ - P‖ + ‖b - P‖ := by
        have : τ • e = (path τ - P) - (b - P) := by simp [hpath_def]
        rw [this]; exact norm_sub_le _ _
      rw [norm_smul, hne, mul_one, Real.norm_eq_abs] at h1
      linarith
    have hR : ∀ τ, R ≤ |τ| → w (path τ) * q (path τ) = 0 := fun τ hτ ↦ by
      rw [hwz _ (by simpa [mem_closedBall, dist_eq_norm] using hfar τ hτ), zero_mul]
    have hd : ∀ τ ∉ {τ : ℝ | ‖b + τ • e - P‖ = s},
        HasDerivAt (fun τ ↦ w (path τ) * q (path τ)) (D (path τ)) τ := by
      intro τ hτ
      simp only [mem_ofPred_eq] at hτ
      have hq' : HasDerivAt (fun σ ↦ q (path σ)) (fderiv ℝ q (path τ) e) τ :=
        (hq.differentiable one_ne_zero (path τ)).hasFDerivAt.comp_hasDerivAt τ (hpd τ)
      rcases lt_or_gt_of_ne hτ with hlt | hgt
      · have hev : (fun σ ↦ w (path σ)) =ᶠ[𝓝 τ] fun σ ↦ (s ^ 2 - ‖path σ - P‖ ^ 2) / 2 := by
          have ho : IsOpen {σ : ℝ | ‖path σ - P‖ < s} :=
            isOpen_lt ((hpc.sub continuous_const).norm) continuous_const
          filter_upwards [ho.mem_nhds hlt] with σ hσ
          simp [hw_def, ballWeight, min_eq_left hσ.le]
        have hw' : HasDerivAt (fun σ ↦ w (path σ)) (-((path τ - P) j)) τ := by
          have := ((((hpd τ).sub_const P).norm_sq).const_sub (s ^ 2)).div_const 2
          refine (this.congr_of_eventuallyEq hev).congr_deriv ?_
          simp [he_def, EuclideanSpace.inner_single_right]; ring
        convert hw'.mul hq' using 1
        have hin : path τ ∈ closedBall P s := by
          simpa [mem_closedBall, dist_eq_norm] using hlt.le
        simp only [hD_def, indicator_of_mem hin, hg_def]
        ring
      · have hev : (fun σ ↦ w (path σ)) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
          have ho : IsOpen {σ : ℝ | s < ‖path σ - P‖} :=
            isOpen_lt continuous_const ((hpc.sub continuous_const).norm)
          filter_upwards [ho.mem_nhds hgt] with σ hσ
          exact hwz _ (by simpa [mem_closedBall, dist_eq_norm] using hσ)
        have hw' : HasDerivAt (fun σ ↦ w (path σ)) 0 τ :=
          (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
        convert hw'.mul hq' using 1
        have hout : path τ ∉ closedBall P s := by
          simpa [mem_closedBall, dist_eq_norm] using hgt
        simp [hD_def, indicator_of_notMem hout, hwz _ hout]
    have hi : Integrable fun τ ↦ D (path τ) := by
      refine Integrable.sub ?_ ?_
      · refine (hD1.comp hpc).integrable_of_hasCompactSupport
          (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun τ hτ ↦ ?_)
        have hτ' : R ≤ |τ| := by
          simp only [mem_Icc, not_and_or, not_le] at hτ
          rcases hτ with h | h
          · rw [abs_of_neg (by linarith [norm_nonneg (b - P)])]; linarith
          · rw [abs_of_pos (by linarith [norm_nonneg (b - P)])]; linarith
        simp [hwz _ (by simpa [mem_closedBall, dist_eq_norm] using hfar τ hτ')]
      · have hm : MeasurableSet (path ⁻¹' closedBall P s) :=
          (isClosed_closedBall.preimage hpc).measurableSet
        have hsub : path ⁻¹' closedBall P s ⊆ Icc (-R) R := by
          intro τ hτ
          by_contra hc
          have hτ' : R ≤ |τ| := by
            simp only [mem_Icc, not_and_or, not_le] at hc
            rcases hc with h | h
            · rw [abs_of_neg (by linarith [norm_nonneg (b - P)])]; linarith
            · rw [abs_of_pos (by linarith [norm_nonneg (b - P)])]; linarith
          have := hfar τ hτ'
          simp only [mem_preimage, mem_closedBall, dist_eq_norm] at hτ
          linarith
        have := (((hgc.comp hpc).continuousOn.integrableOn_Icc (μ := volume) (a := -R)
          (b := R)).mono_set hsub).integrable_indicator hm
        refine this.congr (Eventually.of_forall fun τ ↦ ?_)
        simp only [Function.comp_def]
        exact (indicator_comp_right path (s := closedBall P s) (g := g) (x := τ)).symm
    have h := integral_deriv_line (countable_line_sphere b P j s)
      ((hw.comp hpc).mul (hq.continuous.comp hpc)) hR hd hi
    simp only [Pi.mul_apply, Function.comp_apply, hpath_def, zero_smul, add_zero] at h
    exact h
  rw [← integral_indicator measurableSet_upperHalf,
    integral_eq_integral_slice j (hDint.indicator measurableSet_upperHalf)]
  split_ifs with hj
  · subst hj
    rw [← integral_neg]
    congr 1; ext x'
    rw [show ballWeight s (face x' - P) * q (face x') =
      w (slicePt (Fin.last n) 0 x') * q (slicePt (Fin.last n) 0 x') from rfl, ← (hslice x').2,
      ← integral_indicator measurableSet_Ioi]
    congr 1; ext τ
    simp only [indicator, upperHalf, mem_ofPred_eq, slicePt_apply_self, mem_Ioi]
  · rw [← integral_zero (Fin n → ℝ) ℝ]
    congr 1; ext x'
    have hconst : ∀ τ, slicePt j τ x' ∈ upperHalf n ↔ slicePt j 0 x' ∈ upperHalf n := by
      intro τ
      rw [slicePt_eq j τ x']
      simp [upperHalf, Ne.symm hj]
    by_cases h0 : slicePt j 0 x' ∈ upperHalf n
    · rw [← (hslice x').1]
      congr 1; ext τ
      rw [indicator_of_mem ((hconst τ).mpr h0)]
    · have : ∀ τ, (upperHalf n).indicator D (slicePt j τ x') = 0 := fun τ ↦
        indicator_of_notMem (fun h ↦ h0 ((hconst τ).mp h)) _
      simp [this]


open Laplacian InnerProductSpace in
/-- **Green identity on a half ball with a Cauchy-data flux.** For `f, g` that are `C²` and
harmonic on `B̄(P, s) ∩ {x_last > 0}`, the Euler-operator commutator integral over the half ball
equals a face integral of the Cauchy data `f, ∂ₙ f, g, ∂ₙ g` against the weight
`(s² - |x - P|²)₊ / 2`. No other boundary term appears: the weight vanishes on the sphere. -/
theorem integral_halfBall_euler_green {P : 𝔼 n} {s : ℝ} (hs : 0 < s) {f g : (𝔼 n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hΔf : ∀ x ∈ upperHalf n ∩ closedBall P s, Δ f x = 0)
    (hΔg : ∀ x ∈ upperHalf n ∩ closedBall P s, Δ g x = 0) :
    ∫ x in upperHalf n ∩ closedBall P s, (fderiv ℝ f x (x - P) * g x - f x * fderiv ℝ g x (x - P)) =
      ∫ x', ballWeight s (face x' - P) *
        (g (face x') * fderiv ℝ f (face x') (EuclideanSpace.single (Fin.last n) 1) -
          f (face x') * fderiv ℝ g (face x') (EuclideanSpace.single (Fin.last n) 1)) := by
  classical
  set e : Fin (n + 1) → 𝔼 n := fun j ↦ EuclideanSpace.single j (1 : ℝ) with he
  set w : (𝔼 n) → ℝ := fun x ↦ ballWeight s (x - P) with hw_def
  set q : Fin (n + 1) → (𝔼 n) → ℝ := fun j x ↦ g x * fderiv ℝ f x (e j) - f x * fderiv ℝ g x (e j)
    with hq_def
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  have hqc j : ContDiff ℝ 1 (q j) :=
    (hg1.mul ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)).sub
      (hf1.mul ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const))
  have hq' j y : fderiv ℝ (q j) y (e j) =
      g y * fderiv ℝ (fderiv ℝ f) y (e j) (e j) - f y * fderiv ℝ (fderiv ℝ g) y (e j) (e j) +
        (fderiv ℝ g y (e j) * fderiv ℝ f y (e j) - fderiv ℝ f y (e j) * fderiv ℝ g y (e j)) := by
    have h1 := ((hg1.differentiable one_ne_zero y).hasFDerivAt.mul
      (hasFDerivAt_fderiv_apply hf (e j) y)).sub
      ((hf1.differentiable one_ne_zero y).hasFDerivAt.mul (hasFDerivAt_fderiv_apply hg (e j) y))
    rw [show q j = ((g * fun z ↦ fderiv ℝ f z (e j)) - f * fun z ↦ fderiv ℝ g z (e j)) from rfl,
      h1.fderiv]
    simp only [sub_apply, add_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul]
    ring
  have hlap (h : (𝔼 n) → ℝ) (y : 𝔼 n) : Δ h y = ∑ j, fderiv ℝ (fderiv ℝ h) y (e j) (e j) := by
    simp [laplacian_eq_iteratedFDeriv_orthonormalBasis h (EuclideanSpace.basisFun _ ℝ),
      ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo, he]
  have hexp (h : (𝔼 n) → ℝ) (x : 𝔼 n) :
      fderiv ℝ h x (x - P) = ∑ j, (x - P) j * fderiv ℝ h x (e j) := by
    have hv : x - P = ∑ j, (x - P) j • e j := by
      have := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).sum_repr (x - P)
      simpa [he] using this.symm
    conv_lhs => rw [hv]
    simp [map_sum, smul_eq_mul]
  have hwz : ∀ x, x ∉ closedBall P s → w x = 0 := fun x hx ↦ ballWeight_eq_zero (by
    simpa [mem_closedBall, dist_eq_norm] using hx)
  have hw : Continuous w :=
    (ballWeight_lipschitz hs.le).continuous.comp (continuous_id.sub continuous_const)
  have hint j : Integrable fun x ↦ w x * fderiv ℝ (q j) x (e j) -
      (closedBall P s).indicator (fun x ↦ (x - P) j * q j x) x := by
    refine Integrable.sub ?_ ?_
    · exact (hw.mul (((hqc j).continuous_fderiv one_ne_zero).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport
        ((HasCompactSupport.intro (isCompact_closedBall P s) hwz).mul_right)
    · have : Continuous fun x : 𝔼 n ↦ (x - P) j := by fun_prop
      exact ((this.mul (hqc j).continuous).continuousOn.integrableOn_compact
        (isCompact_closedBall P s)).integrable_indicator measurableSet_closedBall
  have hsum := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦
    integral_upperHalf_slice (P := P) hs (hqc j) j
  rw [Finset.sum_ite_eq' Finset.univ (Fin.last n), ite_eq_left (Finset.mem_univ _),
    ← integral_finsetSum _ fun j _ ↦ (hint j).integrableOn] at hsum
  have hpt : ∀ x ∈ upperHalf n, ∑ j, (w x * fderiv ℝ (q j) x (e j) -
      (closedBall P s).indicator (fun x ↦ (x - P) j * q j x) x) =
      -(closedBall P s).indicator
        (fun x ↦ fderiv ℝ f x (x - P) * g x - f x * fderiv ℝ g x (x - P)) x := by
    intro x hx
    by_cases hB : x ∈ closedBall P s
    · simp only [indicator_of_mem hB, hq', hexp]
      have hA : ∑ j, w x * (g x * fderiv ℝ (fderiv ℝ f) x (e j) (e j) -
          f x * fderiv ℝ (fderiv ℝ g) x (e j) (e j) +
          (fderiv ℝ g x (e j) * fderiv ℝ f x (e j) - fderiv ℝ f x (e j) * fderiv ℝ g x (e j))) =
          w x * (g x * Δ f x - f x * Δ g x) := by
        simp only [hlap, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [Finset.sum_sub_distrib, hA, hΔf x ⟨hx, hB⟩, hΔg x ⟨hx, hB⟩, Finset.sum_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
      simp only [mul_zero, sub_zero, zero_sub, neg_inj]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [hq_def]; ring
    · simp [indicator_of_notMem hB, hwz x hB]
  rw [setIntegral_congr_fun measurableSet_upperHalf hpt, integral_neg, neg_inj] at hsum
  rw [← setIntegral_indicator measurableSet_closedBall, hsum]

open Laplacian in
/-- Qualitative corollary: if the Cauchy-data flux `g ∂ₙ f - f ∂ₙ g` vanishes on the face, the
Euler-operator commutator integral over every half ball vanishes. -/
theorem integral_halfBall_euler_green_eq_zero {P : 𝔼 n} {s : ℝ} (hs : 0 < s) {f g : (𝔼 n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hΔf : ∀ x ∈ upperHalf n ∩ closedBall P s, Δ f x = 0)
    (hΔg : ∀ x ∈ upperHalf n ∩ closedBall P s, Δ g x = 0)
    (hC : ∀ x' : Fin n → ℝ,
      g (face x') * fderiv ℝ f (face x') (EuclideanSpace.single (Fin.last n) 1) =
        f (face x') * fderiv ℝ g (face x') (EuclideanSpace.single (Fin.last n) 1)) :
    ∫ x in upperHalf n ∩ closedBall P s,
      (fderiv ℝ f x (x - P) * g x - f x * fderiv ℝ g x (x - P)) = 0 := by
  rw [integral_halfBall_euler_green hs hf hg hΔf hΔg]
  simp [hC]

end MathlibExt.Analysis.Scattering.PartialDataSingleFaceBoundaryGreen3D
