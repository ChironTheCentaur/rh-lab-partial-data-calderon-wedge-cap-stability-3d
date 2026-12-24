/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SlabFacePairing3D

/-!
# Smooth slab representative with face normal derivative bound (AH89, rung 2, piece b2, S1 + S2)

The two statements that the `hloss` assembly of AH89 rung 2 asks for, in one existential so that
both talk about the same smooth function `U`. For `w ∈ H¹₀(Q_L)` weakly harmonic on the front slab
`{R₀ < x 0}` (hypotheses of `slab_harmonic_front_series_rep`), `δ = L/2 - R₀`:

* **S1.** `U` is `C^∞` on `ℝ³`, harmonic on the whole slab `|L/2 - x 0| < δ/4`, a.e. equal to
  `w0` on `Q_L ∩ {L/2 - δ/4 < x 0}`, zero on the face `x 0 = L/2`, and
  `‖D^k U x‖ ≤ slabRepConst L δ · ‖h1ValLp L w‖` for `k ≤ 2` on `|L/2 - x 0| ≤ δ/4`.
* **S2.** For the explicit test `patchTest L R₀ y₀ r` (a fixed cutoff in `x 0` times two scaled
  bumps of radius `r` around `y₀`), if the weak pairing is at most `η`, then
  `|∂₀ U (L/2, y₀)| ≤ η + 2 r · slabRepConst L δ · ‖h1ValLp L w‖`.

`norm_patchTest_le` bounds the `H¹(Q_L)` norm of the test by the explicit `patchTestConst L R₀ r`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SlabFaceAssembly3D

open MeasureTheory Filter Topology Real
open scoped ContDiff RealInnerProductSpace ENNReal
open _root_.InnerProductSpace Laplacian
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D
open MathlibExt.Analysis.Scattering.SlabFacePairing3D

/-! ## Constants -/

/-- The `C⁰`-`C²` constant of the smooth representative, per unit `‖h1ValLp L w‖`. -/
noncomputable def slabRepConst (L δ : ℝ) : ℝ :=
  slabCoeffConst L (L / 2 - δ) *
    (slabSupConst L δ 0 + slabSupConst L δ 1 + slabSupConst L δ 2)

theorem slabSupConst_nonneg {L : ℝ} (hL : 0 < L) (δ : ℝ) (k : ℕ) : 0 ≤ slabSupConst L δ k := by
  unfold slabSupConst
  refine mul_nonneg (by positivity) (tsum_nonneg fun p => mul_nonneg ?_ (Real.exp_pos _).le)
  exact pow_nonneg (by linarith [slabModeEig_pos hL p.1 p.2]) _

theorem slabCoeffConst_nonneg {L R₀ : ℝ} (hL : 0 < L) (hR₀ : R₀ < L / 2) :
    0 ≤ slabCoeffConst L R₀ := by
  unfold slabCoeffConst
  have hy : 0 ≤ (3 / 4) * (Real.pi / L) * (L / 2 - R₀) := by
    have := Real.pi_pos
    have : 0 ≤ L / 2 - R₀ := by linarith
    positivity
  have hk : 0 ≤ (1 - Real.exp (-2 * ((3 / 4) * (Real.pi / L) * (L / 2 - R₀)))) / 2 := by
    have : Real.exp (-2 * ((3 / 4) * (Real.pi / L) * (L / 2 - R₀))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by linarith)
    linarith
  exact mul_nonneg (by positivity) (div_nonneg hL.le (mul_nonneg (Real.sqrt_nonneg _) hk))

theorem slabRepConst_nonneg {L R₀ : ℝ} (hL : 0 < L) (hR₀ : R₀ < L / 2) :
    0 ≤ slabRepConst L (L / 2 - R₀) := by
  unfold slabRepConst
  rw [show L / 2 - (L / 2 - R₀) = R₀ by ring]
  exact mul_nonneg (slabCoeffConst_nonneg hL hR₀)
    (add_nonneg (add_nonneg (slabSupConst_nonneg hL _ 0) (slabSupConst_nonneg hL _ 1))
      (slabSupConst_nonneg hL _ 2))

/-! ## The patch test -/

/-- The fixed cutoff in the normal variable: `1` near the face, `0` on `t ≤ (R₀ + L/2)/2`. -/
noncomputable def patchCutoff (L R₀ : ℝ) (t : ℝ) : ℝ := slabCutoff L (4 * (L / 2 - R₀) / 5) t

theorem contDiff_patchCutoff (L R₀ : ℝ) : ContDiff ℝ ∞ (patchCutoff L R₀) :=
  contDiff_slabCutoff L _

theorem patchCutoff_eq_zero {L R₀ t : ℝ} (hR₀ : R₀ < L / 2) (ht : t ≤ (R₀ + L / 2) / 2) :
    patchCutoff L R₀ t = 0 := by
  unfold patchCutoff
  refine slabCutoff_eq_zero (by linarith) ?_
  rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

theorem patchCutoff_face {L R₀ : ℝ} (hR₀ : R₀ < L / 2) : patchCutoff L R₀ (L / 2) = 1 := by
  unfold patchCutoff
  refine slabCutoff_eq_one (by linarith) ?_
  rw [sub_self, abs_zero]; linarith

theorem bddAbove_patchCutoff {L R₀ : ℝ} (hR₀ : R₀ < L / 2) :
    BddAbove (Set.range fun t => |patchCutoff L R₀ t| + |deriv (patchCutoff L R₀) t|) := by
  obtain ⟨M, -, hM⟩ := exists_bound_iteratedDeriv_slabCutoff L
    (by linarith : 0 < 4 * (L / 2 - R₀) / 5) 1
  refine ⟨M + M, ?_⟩
  rintro _ ⟨t, rfl⟩
  have h0 := hM 0 (by norm_num) t
  have h1 := hM 1 le_rfl t
  rw [iteratedDeriv_zero] at h0
  rw [iteratedDeriv_one] at h1
  exact add_le_add h0 h1

/-- Bound for `|χ|` and `|χ'|` of the cutoff. -/
noncomputable def patchCutoffBound (L R₀ : ℝ) : ℝ :=
  ⨆ t, (|patchCutoff L R₀ t| + |deriv (patchCutoff L R₀) t|)

theorem abs_patchCutoff_le {L R₀ : ℝ} (hR₀ : R₀ < L / 2) (t : ℝ) :
    |patchCutoff L R₀ t| ≤ patchCutoffBound L R₀ := by
  have := le_ciSup (bddAbove_patchCutoff hR₀) t
  unfold patchCutoffBound; linarith [abs_nonneg (deriv (patchCutoff L R₀) t)]

theorem abs_deriv_patchCutoff_le {L R₀ : ℝ} (hR₀ : R₀ < L / 2) (t : ℝ) :
    |deriv (patchCutoff L R₀) t| ≤ patchCutoffBound L R₀ := by
  have := le_ciSup (bddAbove_patchCutoff hR₀) t
  unfold patchCutoffBound; linarith [abs_nonneg (patchCutoff L R₀ t)]

/-- Slope bound of the unit bump. -/
noncomputable def unitBumpSlope : ℝ := ⨆ x, |deriv unitBump x|

theorem abs_deriv_unitBump_le (x : ℝ) : |deriv unitBump x| ≤ unitBumpSlope := by
  obtain ⟨K, -, hK⟩ := exists_bound_deriv_unitBump
  exact le_ciSup ⟨K, by rintro _ ⟨y, rfl⟩; exact hK y⟩ x

/-- The patch test `χ(x 0) · η_{r, y₀.1}(x 1) · η_{r, y₀.2}(x 2)`. -/
noncomputable def patchTest (L R₀ : ℝ) (y₀ : ℝ × ℝ) (r : ℝ) (x : R3) : ℝ :=
  patchCutoff L R₀ (x 0) * bumpTest r y₀.1 (x 1) * bumpTest r y₀.2 (x 2)

theorem contDiff_patchTest (L R₀ : ℝ) (y₀ : ℝ × ℝ) (r : ℝ) :
    ContDiff ℝ ∞ (patchTest L R₀ y₀ r) := by
  unfold patchTest
  exact (((contDiff_patchCutoff L R₀).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
    (((contDiff_bumpTest r y₀.1).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
    (((contDiff_bumpTest r y₀.2).of_le (by simp)).comp
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)

theorem patchTest_eq_zero {L R₀ : ℝ} (hR₀ : R₀ < L / 2) (y₀ : ℝ × ℝ) (r : ℝ) {x : R3}
    (hx : x 0 ≤ (R₀ + L / 2) / 2) : patchTest L R₀ y₀ r x = 0 := by
  unfold patchTest; rw [patchCutoff_eq_zero hR₀ hx]; ring

/-- The explicit `H¹(Q_L)` bound of the patch test. -/
noncomputable def patchTestConst (L R₀ r : ℝ) : ℝ :=
  Real.sqrt (L ^ 3 * ((patchCutoffBound L R₀ * (r⁻¹ * r⁻¹)) ^ 2 +
    3 * (patchCutoffBound L R₀ * (r⁻¹ * (r⁻¹ + unitBumpSlope / r ^ 2))) ^ 2))

/-- **c_test.** `‖patchTest‖_{H¹(Q_L)} ≤ patchTestConst L R₀ r`. -/
theorem norm_patchTest_le {L R₀ : ℝ} (hL : 0 < L) (hR₀ : R₀ < L / 2) (y₀ : ℝ × ℝ) {r : ℝ}
    (hr : 0 < r) :
    Real.sqrt (h1ValNormSq L (embH1 L hL (patchTest L R₀ y₀ r)
        ((contDiff_patchTest L R₀ y₀ r).of_le (by simp))) +
      h1GradNormSq L (embH1 L hL (patchTest L R₀ y₀ r)
        ((contDiff_patchTest L R₀ y₀ r).of_le (by simp)))) ≤ patchTestConst L R₀ r := by
  rw [← h1_norm_sq_eq]
  unfold patchTestConst
  refine Real.sqrt_le_sqrt ?_
  exact norm_embH1_bumpTest_sq_le hL ((contDiff_patchCutoff L R₀).of_le (by simp))
    (abs_patchCutoff_le hR₀) (abs_deriv_patchCutoff_le hR₀) abs_deriv_unitBump_le hr y₀.1 y₀.2
    ((contDiff_patchTest L R₀ y₀ r).of_le (by simp))

/-! ## S1 + S2 -/

/-- The face point `(L/2, y.1, y.2)`. -/
noncomputable def faceAt (L : ℝ) (y : ℝ × ℝ) : R3 := WithLp.toLp 2 ![L / 2, y.1, y.2]

theorem continuous_faceAt (L : ℝ) : Continuous (faceAt L) := by
  unfold faceAt
  exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)

/-- **S1 + S2.** -/
theorem exists_slab_rep_face_bound {L R₀ : ℝ} (hL : 0 < L) (hR₀_lo : -L / 2 ≤ R₀)
    (hR₀_hi : R₀ < L / 2) {w : H1Box3 L} (hw : w ∈ H10Box3 L hL)
    (hharm : ∀ (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ), VanishesBoxBdryR L φ →
      (∀ x : R3, x 0 ≤ R₀ → φ x = 0) →
      h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ.of_le (by norm_num))) = 0) :
    ∃ U : R3 → ℝ, ContDiff ℝ ∞ U ∧
      (∀ x : R3, |L / 2 - x 0| < (L / 2 - R₀) / 4 → Δ U x = 0) ∧
      (∀ᵐ x ∂(μBox3 L), L / 2 - (L / 2 - R₀) / 4 < x 0 →
        U x = (w.1 x : EuclideanSpace ℝ (Fin 4)) 0) ∧
      (∀ x : R3, x 0 = L / 2 → U x = 0) ∧
      (∀ x : R3, |L / 2 - x 0| ≤ (L / 2 - R₀) / 4 → ∀ k ≤ 2,
        ‖iteratedFDeriv ℝ k U x‖ ≤ slabRepConst L (L / 2 - R₀) * ‖h1ValLp L w‖) ∧
      (∀ (r η : ℝ) (y₀ : ℝ × ℝ), 0 < r → -L / 2 ≤ y₀.1 - r → y₀.1 + r ≤ L / 2 →
        -L / 2 ≤ y₀.2 - r → y₀.2 + r ≤ L / 2 →
        |h1AnisoBilin L (fun _ => 1) w (embH1 L hL (patchTest L R₀ y₀ r)
          ((contDiff_patchTest L R₀ y₀ r).of_le (by simp)))| ≤ η →
        |gradVec U (faceAt L y₀) 0| ≤
          η + 2 * r * (slabRepConst L (L / 2 - R₀) * ‖h1ValLp L w‖)) := by
  obtain ⟨A, C_A, hCdef, hC, hA, hU, hΔ, hbd, hface, hrep, hser⟩ :=
    exists_smooth_harmonic_slab_rep hL hR₀_lo hR₀_hi hw hharm
  set δ := L / 2 - R₀ with hδdef
  have hδ : 0 < δ := by linarith
  set U := slabExt L δ A
  set K := slabRepConst L δ * ‖h1ValLp L w‖ with hKdef
  have hK0 : 0 ≤ K := mul_nonneg (slabRepConst_nonneg hL hR₀_hi) (norm_nonneg _)
  -- the `C²` bound
  have hbd2 : ∀ x : R3, |L / 2 - x 0| ≤ δ / 4 → ∀ k ≤ 2, ‖iteratedFDeriv ℝ k U x‖ ≤ K := by
    intro x hx k hk
    have hx' : |x 0 - L / 2| < δ / 2 := by rw [abs_sub_comm]; linarith
    refine (hbd k x hx').trans ?_
    rw [hKdef, hCdef]
    unfold slabRepConst
    rw [show L / 2 - δ = R₀ by rw [hδdef]; ring]
    have hc := slabCoeffConst_nonneg hL hR₀_hi
    have h0 := slabSupConst_nonneg hL δ 0
    have h1 := slabSupConst_nonneg hL δ 1
    have h2 := slabSupConst_nonneg hL δ 2
    have hle : slabSupConst L δ k ≤
        slabSupConst L δ 0 + slabSupConst L δ 1 + slabSupConst L δ 2 := by
      interval_cases k <;> linarith
    calc slabCoeffConst L R₀ * ‖h1ValLp L w‖ * slabSupConst L δ k
        ≤ slabCoeffConst L R₀ * ‖h1ValLp L w‖ *
            (slabSupConst L δ 0 + slabSupConst L δ 1 + slabSupConst L δ 2) :=
          mul_le_mul_of_nonneg_left hle (mul_nonneg hc (norm_nonneg _))
      _ = _ := by ring
  refine ⟨U, hU, fun x hx => hΔ x (by rw [abs_sub_comm]; linarith), ?_, hface, hbd2, ?_⟩
  · -- a.e. equality on the box
    have hSm : MeasurableSet {x : R3 | (R₀ + L / 2) / 2 < x 0} :=
      (isOpen_lt continuous_const
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous).measurableSet
    have h1 : ∀ᵐ x ∂((volume.restrict (boxSetND b3 L)).restrict
        {x : R3 | (R₀ + L / 2) / 2 < x 0}), (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = U x := by
      rw [Measure.restrict_restrict hSm, Set.inter_comm]; exact hrep
    filter_upwards [(ae_restrict_iff' hSm).1 h1] with x hx hlt
    exact (hx (show (R₀ + L / 2) / 2 < x 0 by simp only [hδdef] at hlt; linarith)).symm
  · -- the face normal derivative
    intro r η y₀ hr ha₁ hb₁ ha₂ hb₂ hη
    have hR₁ : ∀ t, t ≤ (R₀ + L / 2) / 2 → patchCutoff L R₀ t = 0 := fun t ht =>
      patchCutoff_eq_zero hR₀_hi ht
    have hηz : ∀ (y t : ℝ), t ≤ y - r ∨ y + r ≤ t → bumpTest r y t = 0 := by
      intro y t ht
      apply bumpTest_eq_zero hr
      rcases ht with h | h
      · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hpair := h1AnisoBilin_patch_eq_face_integral hL hR₀_lo hR₀_hi ha₁
      (by linarith : y₀.1 - r < y₀.1 + r) hb₁ ha₂ (by linarith : y₀.2 - r < y₀.2 + r) hb₂ hw hC
      hA hser ((contDiff_patchCutoff L R₀).of_le (by simp))
      ((contDiff_bumpTest r y₀.1).of_le (by simp)) ((contDiff_bumpTest r y₀.2).of_le (by simp))
      hR₁ (patchCutoff_face hR₀_hi) (hηz y₀.1) (hηz y₀.2)
    -- `h y = ∂₀ U (L/2, y)`
    let g : R3 → ℝ := fun z => fderiv ℝ U z (EuclideanSpace.single 0 1)
    let h : ℝ × ℝ → ℝ := fun y => g (faceAt L y)
    have hface0 : ∀ y : ℝ × ℝ, (faceAt L y) 0 = L / 2 := fun y => by simp [faceAt]
    have hface1 : ∀ y : ℝ × ℝ, (faceAt L y) 1 = y.1 := fun y => by simp [faceAt]
    have hface2 : ∀ y : ℝ × ℝ, (faceAt L y) 2 = y.2 := fun y => by simp [faceAt]
    have hh_eq : ∀ y : ℝ × ℝ, h y = slabFaceNormal L A y.1 y.2 := fun y => by
      have := fderiv_slabExt_face hL hδ hA (hface0 y)
      rw [hface1, hface2] at this; exact this
    have hgd : Differentiable ℝ (fderiv ℝ U) :=
      (hU.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
    have hg_cont : Continuous g := hgd.continuous.clm_apply continuous_const
    have hh_cont : Continuous h := hg_cont.comp (continuous_faceAt L)
    -- the pairing is the face integral of `h`
    have hpair' : h1AnisoBilin L (fun _ => 1) w (embH1 L hL (patchTest L R₀ y₀ r)
          ((contDiff_patchTest L R₀ y₀ r).of_le (by simp))) =
        ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
          h y * bumpTest r y₀.1 y.1 * bumpTest r y₀.2 y.2 := by
      rw [show (fun y : ℝ × ℝ => h y * bumpTest r y₀.1 y.1 * bumpTest r y₀.2 y.2) =
        fun y => slabFaceNormal L A y.1 y.2 * bumpTest r y₀.1 y.1 * bumpTest r y₀.2 y.2 from
          funext fun y => by rw [hh_eq]]
      exact hpair
    -- oscillation of `h` on the `r`-square
    have hconv : Convex ℝ {z : R3 | z 0 = L / 2} := by
      intro a ha b hb θ φ hθ hφ hsum
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb]
      linear_combination (L / 2) * hsum
    have hderiv : ∀ z ∈ {z : R3 | z 0 = L / 2},
        HasFDerivWithinAt g ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).comp
          (fderiv ℝ (fderiv ℝ U) z)) {z : R3 | z 0 = L / 2} z := fun z _ =>
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).hasFDerivAt.comp
        z (hgd z).hasFDerivAt).hasFDerivWithinAt
    have hbound : ∀ z ∈ {z : R3 | z 0 = L / 2},
        ‖(ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single 0 1)).comp
          (fderiv ℝ (fderiv ℝ U) z)‖ ≤ K := fun z hz => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hap :
          ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))‖ ≤ 1 := by
        refine (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_)
        simp only [ContinuousLinearMap.apply_apply, one_mul]
        refine (T.le_opNorm _).trans ?_
        simp
      have h2 : ‖fderiv ℝ (fderiv ℝ U) z‖ ≤ K := by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        refine hbd2 z ?_ 2 le_rfl
        simp only [Set.mem_ofPred_eq] at hz
        rw [hz, sub_self, abs_zero]; positivity
      calc _ ≤ 1 * K := mul_le_mul hap h2 (norm_nonneg (fderiv ℝ (fderiv ℝ U) z)) zero_le_one
        _ = K := one_mul K
    have hosc : ∀ y : ℝ × ℝ, |y.1 - y₀.1| ≤ r → |y.2 - y₀.2| ≤ r →
        |h y - h y₀| ≤ 2 * r * K := by
      intro y h1 h2
      have := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbound
        (hface0 y₀) (hface0 y)
      rw [Real.norm_eq_abs] at this
      refine this.trans ?_
      have hn : ‖faceAt L y - faceAt L y₀‖ ≤ 2 * r := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, hface0, hface1, hface2, sub_self, Real.norm_eq_abs, sq_abs]
        have e1 : (y.1 - y₀.1) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have e2 : (y.2 - y₀.2) ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        calc Real.sqrt ((0 : ℝ) ^ 2 + (y.1 - y₀.1) ^ 2 + (y.2 - y₀.2) ^ 2)
            ≤ Real.sqrt ((2 * r) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = 2 * r := Real.sqrt_sq (by positivity)
      calc K * ‖faceAt L y - faceAt L y₀‖ ≤ K * (2 * r) := mul_le_mul_of_nonneg_left hn hK0
        _ = 2 * r * K := by ring
    have hb := abs_sub_setIntegral_bump_le hh_cont
      (contDiff_bumpTest r y₀.1).continuous (contDiff_bumpTest r y₀.2).continuous
      (bumpTest_nonneg hr y₀.1) (bumpTest_nonneg hr y₀.2)
      (fun t ht => bumpTest_eq_zero hr ht.le) (fun t ht => bumpTest_eq_zero hr ht.le)
      (setIntegral_Ioc_bumpTest hr ha₁ hb₁) (setIntegral_Ioc_bumpTest hr ha₂ hb₂) hosc
    rw [← hpair'] at hb
    change |h y₀| ≤ _
    have := abs_sub_abs_le_abs_sub (h y₀) (h1AnisoBilin L (fun _ => 1) w (embH1 L hL
      (patchTest L R₀ y₀ r) ((contDiff_patchTest L R₀ y₀ r).of_le (by simp))))
    linarith

end MathlibExt.Analysis.Scattering.SlabFaceAssembly3D
