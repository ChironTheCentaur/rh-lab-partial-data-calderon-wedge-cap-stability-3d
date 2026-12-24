/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D

/-!
# The weak patch pairing of a weakly harmonic `H¹₀(Q_L)` function is its face normal derivative
(AH89, rung 2, piece b2, link 3a)

`front_slab_vanish_of_patch_normal_zero` (AH65) computes, inside its proof, the pairing
`h1AnisoBilin L 1 w φ` for a separable test `φ = χ(x 0) η₁(x 1) η₂(x 2)` near the face
`x 0 = L/2`, under the premise that it vanishes. This file states that computation as an identity:

* `slabFaceNormal L A y₁ y₂ = ∑ (-μ A n₁ n₂) s_{n₁}(y₁) s_{n₂}(y₂)` (defined in
  `SlabSeriesSmoothRep3D`, where `fderiv_slabExt_face` shows it is `∂₀ U` on the face);
* `h1AnisoBilin_patch_eq_face_integral`: for any coefficients `A` with the decay bound and the a.e.
  series representation of `slab_harmonic_front_series_rep` (passed in, so that the same `A` can
  be used by the smooth representative of `SlabSeriesSmoothRep3D`), and any `C²` profiles with
  `χ = 0` on `t ≤ (R₀ + L/2)/2`, `χ (L/2) = 1`, `ηᵢ = 0` off `(aᵢ, bᵢ) ⊆ [-L/2, L/2]`:
  `h1AnisoBilin L 1 w φ = ∫_{(-L/2, L/2]²} slabFaceNormal L A y₁ y₂ · η₁ y₁ · η₂ y₂`.

The proof is the AH65 computation verbatim (Green identity for `H¹₀`, termwise integration, 1D
integration by parts in `y₁, y₂`, FTC in `x 0`), with the premise `= 0` replaced by the value of
the pairing.

Link 3b (`abs_sub_setIntegral_bump_le`, `exists_normed_bump`, `setIntegral_Ioc_bump`): a
nonnegative product test of mass `1` supported in the `r`-square around `y₀` recovers `h y₀` up to
the oscillation of `h` on that square.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.SlabFacePairing3D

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
open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D
open MathlibExt.Analysis.Scattering.SlabSeriesSmoothRep3D

/-- **Link 3a.** The weak patch pairing equals the face integral of the normal derivative of the
front-slab series against `η₁ η₂`. -/
theorem h1AnisoBilin_patch_eq_face_integral {L R₀ a₁ b₁ a₂ b₂ : ℝ} (hL : 0 < L)
    (hR₀_lo : -L / 2 ≤ R₀) (hR₀_hi : R₀ < L / 2)
    (ha₁ : -L / 2 ≤ a₁) (h1 : a₁ < b₁) (hb₁ : b₁ ≤ L / 2)
    (ha₂ : -L / 2 ≤ a₂) (h2 : a₂ < b₂) (hb₂ : b₂ ≤ L / 2)
    {w : H1Box3 L} (hw : w ∈ H10Box3 L hL) {A : ℕ → ℕ → ℝ} {C_A : ℝ} (hCA_nn : 0 ≤ C_A)
    (hA_decay : ∀ n₁ n₂ : ℕ, |A n₁ n₂| ≤
      C_A * Real.exp (-(3 / 4) * slabModeEig L n₁ n₂ * (L / 2 - R₀)))
    (hS1_rep : ∀ᵐ x ∂(volume.restrict (boxSetND b3 L ∩ {x : R3 | (R₀ + L / 2) / 2 < x 0})),
      (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 = ∑' n₁ : ℕ, (∑' n₂ : ℕ,
          A n₁ n₂ * Real.sinh (slabModeEig L n₁ n₂ * (L / 2 - x 0)) *
            sineMode1D L n₂ (x 2)) * sineMode1D L n₁ (x 1))
    {χ η₁ η₂ : ℝ → ℝ} (hχ_cd : ContDiff ℝ 2 χ) (hη₁ : ContDiff ℝ 2 η₁) (hη₂ : ContDiff ℝ 2 η₂)
    (hχ_zero : ∀ t, t ≤ (R₀ + L / 2) / 2 → χ t = 0) (hχ_one : χ (L / 2) = 1)
    (hη₁_0 : ∀ t, t ≤ a₁ ∨ b₁ ≤ t → η₁ t = 0) (hη₂_0 : ∀ t, t ≤ a₂ ∨ b₂ ≤ t → η₂ t = 0) :
    h1AnisoBilin L (fun _ => 1) w (embH1 L hL
        (fun x : R3 => χ (x 0) * η₁ (x 1) * η₂ (x 2))
        ((((hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
          (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
          (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)).of_le
            (by norm_num))) =
      ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
        slabFaceNormal L A y.1 y.2 * η₁ y.1 * η₂ y.2 := by
  let R₁ : ℝ := (R₀ + L / 2) / 2
  let δ : ℝ := L / 2 - R₀
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hR₁_lt : R₁ < L / 2 := by dsimp only [R₁]; linarith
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
  change _ = ∫ y in Set.Ioc (-L / 2) (L / 2) ×ˢ Set.Ioc (-L / 2) (L / 2),
    h_norm y.1 y.2 * η₁ y.1 * η₂ y.2
  let φ : R3 → ℝ := fun x => χ (x 0) * η₁ (x 1) * η₂ (x 2)
  have hφ_c2 : ContDiff ℝ 2 φ :=
    ((hχ_cd.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff).mul
      (hη₁.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff)).mul
      (hη₂.comp (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff)
  change h1AnisoBilin L (fun _ => 1) w (embH1 L hL φ (hφ_c2.of_le (by norm_num))) = _
  rw [h10_green_laplacian_free_test hL hw hφ_c2]
  obtain ⟨Q, hneg0⟩ : ∃ Q : ℝ, (∫ x in boxSetND b3 L, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 *
      ∑ j : Fin 3, gradVec (fun z => gradVec φ z j) x j) = Q := ⟨_, rfl⟩
  rw [hneg0]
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
  have hint_S1_zero : ∫ x in S₁, (w.1 x : EuclideanSpace ℝ (Fin 4)) 0 * Δφ x = Q := by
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
        η₁ y.1 * η₂ y.2 = -Q := by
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

/-! ## Link 3b: bump tests recover the face function pointwise -/

/-- **Link 3b.** Bump test: a normalised nonnegative product test supported in the square
`[y₀ ± r]²` recovers `h y₀` up to the oscillation of `h` on that square. -/
theorem abs_sub_setIntegral_bump_le {a b : ℝ} {h : ℝ × ℝ → ℝ} (hh : Continuous h)
    {η₁ η₂ : ℝ → ℝ} (hη₁c : Continuous η₁) (hη₂c : Continuous η₂)
    (hη₁0 : ∀ t, 0 ≤ η₁ t) (hη₂0 : ∀ t, 0 ≤ η₂ t)
    {y₀ : ℝ × ℝ} {r K : ℝ}
    (hη₁s : ∀ t, r < |t - y₀.1| → η₁ t = 0) (hη₂s : ∀ t, r < |t - y₀.2| → η₂ t = 0)
    (hη₁1 : ∫ t in Set.Ioc a b, η₁ t = 1) (hη₂1 : ∫ t in Set.Ioc a b, η₂ t = 1)
    (hK : ∀ y : ℝ × ℝ, |y.1 - y₀.1| ≤ r → |y.2 - y₀.2| ≤ r → |h y - h y₀| ≤ K) :
    |h y₀ - ∫ y in Set.Ioc a b ×ˢ Set.Ioc a b, h y * η₁ y.1 * η₂ y.2| ≤ K := by
  set S := Set.Ioc a b ×ˢ Set.Ioc a b
  have hSm : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hSc : S ⊆ Set.Icc a b ×ˢ Set.Icc a b :=
    Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
  have hint : ∀ f : ℝ × ℝ → ℝ, Continuous f → IntegrableOn f S := fun f hf =>
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hSc
  have hprod : ∫ y in S, η₁ y.1 * η₂ y.2 = 1 := by
    rw [Measure.volume_eq_prod, setIntegral_prod_mul, hη₁1, hη₂1, one_mul]
  have hc1 : Continuous (fun y : ℝ × ℝ => η₁ y.1 * η₂ y.2) :=
    (hη₁c.comp continuous_fst).mul (hη₂c.comp continuous_snd)
  have heq : h y₀ - ∫ y in S, h y * η₁ y.1 * η₂ y.2 =
      ∫ y in S, (h y₀ - h y) * (η₁ y.1 * η₂ y.2) := by
    have h1 : (fun y : ℝ × ℝ => (h y₀ - h y) * (η₁ y.1 * η₂ y.2)) =
        fun y => h y₀ * (η₁ y.1 * η₂ y.2) - h y * η₁ y.1 * η₂ y.2 := by
      funext y; ring
    have hg : Continuous (fun y : ℝ × ℝ => h y * η₁ y.1 * η₂ y.2) :=
      (hh.mul (hη₁c.comp continuous_fst)).mul (hη₂c.comp continuous_snd)
    rw [h1, integral_sub (f := fun y : ℝ × ℝ => h y₀ * (η₁ y.1 * η₂ y.2))
      (g := fun y : ℝ × ℝ => h y * η₁ y.1 * η₂ y.2) ((hint _ hc1).const_mul _) (hint _ hg),
      integral_const_mul, hprod, mul_one]
  rw [heq]
  have hpt : ∀ y ∈ S, |(h y₀ - h y) * (η₁ y.1 * η₂ y.2)| ≤ K * (η₁ y.1 * η₂ y.2) := by
    intro y _
    have hnn : 0 ≤ η₁ y.1 * η₂ y.2 := mul_nonneg (hη₁0 _) (hη₂0 _)
    rw [abs_mul, abs_of_nonneg hnn]
    by_cases h1 : r < |y.1 - y₀.1|
    · rw [hη₁s _ h1]; simp
    by_cases h2 : r < |y.2 - y₀.2|
    · rw [hη₂s _ h2]; simp
    rw [not_lt] at h1 h2
    rw [abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hK y h1 h2) hnn
  calc |∫ y in S, (h y₀ - h y) * (η₁ y.1 * η₂ y.2)|
      ≤ ∫ y in S, |(h y₀ - h y) * (η₁ y.1 * η₂ y.2)| := abs_integral_le_integral_abs
    _ ≤ ∫ y in S, K * (η₁ y.1 * η₂ y.2) :=
        setIntegral_mono_on (hint _ ((continuous_const.sub hh).mul hc1).abs)
          ((hint _ hc1).const_mul _) hSm hpt
    _ = K := by rw [integral_const_mul, hprod, mul_one]

/-- A smooth nonnegative bump of mass `1` supported in `[c - r, c + r]`. -/
theorem exists_normed_bump (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) η ∧ (∀ t, 0 ≤ η t) ∧ (∀ t, r ≤ |t - c| → η t = 0) ∧
      ∫ t, η t = 1 := by
  let f : ContDiffBump c := ⟨r / 2, r, by positivity, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, fun t => f.nonneg_normed t, fun t ht => ?_,
    f.integral_normed⟩
  have : t ∉ Function.support (f.normed volume) := by
    rw [f.support_normed_eq, Metric.mem_ball, Real.dist_eq, not_lt]; exact ht
  simpa using this

/-- A bump supported inside `(a, b]` has mass `1` there too. -/
theorem setIntegral_Ioc_bump {η : ℝ → ℝ} {a b c r : ℝ} (hr : 0 ≤ r)
    (hη : ∀ t, r ≤ |t - c| → η t = 0)
    (ha : a < c - r) (hb : c + r ≤ b) (h1 : ∫ t, η t = 1) : ∫ t in Set.Ioc a b, η t = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hη t ?_, h1]
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

/-! ## Explicit scaled bump for link 3b -/

/-- The fixed unit bump on `ℝ`: the normalised `ContDiffBump` with radii `1/2`, `1` at `0`. -/
noncomputable def unitBumpData : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩

/-- `unitBump` has mass `1`, values in `[0, 1]`, support in `(-1, 1)`. -/
noncomputable def unitBump : ℝ → ℝ := unitBumpData.normed volume

/-- The scaled bump `η_{r,y}(t) = r⁻¹ ψ((t - y)/r)`: mass `1`, support in `|t - y| < r`,
`0 ≤ η ≤ 1/r`, `|η'| ≤ K/r²` (`K` the slope bound of `unitBump`). -/
noncomputable def bumpTest (r y : ℝ) (t : ℝ) : ℝ := r⁻¹ * unitBump (r⁻¹ * (t - y))

theorem contDiff_unitBump : ContDiff ℝ (⊤ : ℕ∞) unitBump :=
  unitBumpData.contDiff_normed

theorem unitBump_nonneg (x : ℝ) : 0 ≤ unitBump x :=
  ContDiffBump.nonneg_normed _ _

theorem unitBump_le_one (x : ℝ) : unitBump x ≤ 1 := by
  have h := unitBumpData.normed_le_div_measure_closedBall_rIn (μ := volume) x
  have hm : volume.real (Metric.closedBall (0 : ℝ) unitBumpData.rIn) = 1 := by
    rw [Measure.real, Real.volume_closedBall]
    simp [unitBumpData]
  rw [hm] at h; simpa [unitBump] using h

theorem unitBump_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : unitBump x = 0 := by
  have hs := unitBumpData.support_normed_eq (μ := volume)
  by_contra hne
  have : x ∈ Function.support unitBump := hne
  unfold unitBump at this
  rw [hs, Metric.mem_ball, Real.dist_eq, sub_zero] at this
  simp [unitBumpData] at this
  linarith

theorem integral_unitBump : ∫ x, unitBump x = 1 := unitBumpData.integral_normed

theorem exists_bound_deriv_unitBump : ∃ K, 0 ≤ K ∧ ∀ x, |deriv unitBump x| ≤ K := by
  have hc : Continuous (deriv unitBump) :=
    contDiff_unitBump.continuous_deriv (by norm_num)
  have hcs : HasCompactSupport (deriv unitBump) :=
    unitBumpData.hasCompactSupport_normed.deriv
  obtain ⟨K, hK⟩ := hcs.exists_bound_of_continuous hc
  exact ⟨max K 0, le_max_right _ _, fun x => (hK x).trans (le_max_left _ _)⟩

theorem contDiff_bumpTest (r y : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpTest r y) := by
  unfold bumpTest
  exact contDiff_const.mul
    (contDiff_unitBump.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem bumpTest_nonneg {r : ℝ} (hr : 0 < r) (y t : ℝ) : 0 ≤ bumpTest r y t :=
  mul_nonneg (inv_nonneg.2 hr.le) (unitBump_nonneg _)

theorem bumpTest_le {r : ℝ} (hr : 0 < r) (y t : ℝ) : bumpTest r y t ≤ r⁻¹ := by
  unfold bumpTest
  calc r⁻¹ * unitBump (r⁻¹ * (t - y)) ≤ r⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (unitBump_le_one _) (inv_nonneg.2 hr.le)
    _ = r⁻¹ := mul_one _

theorem bumpTest_eq_zero {r : ℝ} (hr : 0 < r) {y t : ℝ} (ht : r ≤ |t - y|) :
    bumpTest r y t = 0 := by
  unfold bumpTest
  rw [unitBump_eq_zero, mul_zero]
  rw [abs_mul, abs_inv, abs_of_pos hr]
  rw [le_inv_mul_iff₀ hr]; linarith

theorem deriv_bumpTest (r y t : ℝ) :
    deriv (bumpTest r y) t = r⁻¹ * (r⁻¹ * deriv unitBump (r⁻¹ * (t - y))) := by
  have hd : HasDerivAt (fun s => r⁻¹ * (s - y)) r⁻¹ t := by
    simpa using ((hasDerivAt_id t).sub_const y).const_mul r⁻¹
  have hb : HasDerivAt unitBump (deriv unitBump (r⁻¹ * (t - y))) (r⁻¹ * (t - y)) :=
    ((contDiff_unitBump.differentiable (by norm_num)) _).hasDerivAt
  have := (hb.comp t hd).const_mul r⁻¹
  unfold bumpTest
  rw [show (fun t => r⁻¹ * unitBump (r⁻¹ * (t - y))) =
    (fun y_1 => r⁻¹ * (unitBump ∘ fun s => r⁻¹ * (s - y)) y_1) from rfl, this.deriv]; ring

theorem abs_deriv_bumpTest_le {r : ℝ} (hr : 0 < r) {K : ℝ}
    (hK : ∀ x, |deriv unitBump x| ≤ K) (y t : ℝ) :
    |deriv (bumpTest r y) t| ≤ K / r ^ 2 := by
  rw [deriv_bumpTest, abs_mul, abs_mul, abs_inv, abs_of_pos hr]
  calc r⁻¹ * (r⁻¹ * |deriv unitBump (r⁻¹ * (t - y))|) ≤ r⁻¹ * (r⁻¹ * K) := by
        gcongr; exact hK _
    _ = K / r ^ 2 := by field_simp

theorem integral_bumpTest {r : ℝ} (hr : 0 < r) (y : ℝ) : ∫ t, bumpTest r y t = 1 := by
  unfold bumpTest
  rw [integral_const_mul]
  have h1 : ∫ t, unitBump (r⁻¹ * (t - y)) = ∫ t, unitBump (r⁻¹ * t) := by
    simpa using integral_sub_right_eq_self (fun t => unitBump (r⁻¹ * t)) y
  rw [h1, Measure.integral_comp_mul_left, integral_unitBump]
  rw [inv_inv, abs_of_pos hr]; simp [hr.ne']

theorem setIntegral_Ioc_bumpTest {r a b y : ℝ} (hr : 0 < r) (ha : a ≤ y - r) (hb : y + r ≤ b) :
    ∫ t in Set.Ioc a b, bumpTest r y t = 1 := by
  rw [← integral_bumpTest hr y]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_
  apply bumpTest_eq_zero hr
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
  rcases ht with h | h
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith


/-! ## `c_bump`: the `H¹(Q_L)` norm of the product bump test -/

/-- Volume of the cube `Q_L` (a copy of the private `NonVacuousPartialDataCalderon3D` lemma). -/
theorem volume_boxSetND_b3_slab {L : ℝ} (hL : 0 < L) :
    volume (boxSetND b3 L) = ENNReal.ofReal (L ^ 3) := by
  have hmp := measurePreserving_boxCoordEquiv b3
  have hpre : volume (boxSetND b3 L) = volume (boxCube 3 L) := by
    rw [← preimage_boxCoordEquiv_boxSetND b3 L]
    exact (hmp.measure_preimage (measurableSet_boxSetND b3 L).nullMeasurableSet).symm
  rw [hpre, volume_boxCube 3 hL.le]

/-- Crude `H¹` bound from pointwise bounds of the value and of every partial derivative. -/
theorem norm_embH1_sq_le {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) {M G : ℝ}
    (hM : ∀ x, |u x| ≤ M) (hG : ∀ x i, |gradVec u x i| ≤ G) :
    ‖embH1 L hL u hu‖ ^ 2 ≤ L ^ 3 * (M ^ 2 + 3 * G ^ 2) := by
  have hfin : volume (boxSetND b3 L) ≠ ⊤ := by
    rw [volume_boxSetND_b3_slab hL]; exact ENNReal.ofReal_ne_top
  have hgc : ∀ i, Continuous fun x => gradVec u x i := fun i =>
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint : ∀ (f : R3 → ℝ), Continuous f → ∀ B : ℝ, (∀ x, |f x| ≤ B) →
      IntegrableOn f (boxSetND b3 L) := fun f hf B hB =>
    (integrableOn_const hfin (C := B)).mono' hf.aestronglyMeasurable
      (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hB x)
  have hsq : ∀ (a B : ℝ), |a| ≤ B → a ^ 2 ≤ B ^ 2 := fun a B h => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hpt : ∀ x, (u x) ^ 2 + ∑ i : Fin 3, (gradVec u x i) ^ 2 ≤ M ^ 2 + 3 * G ^ 2 := fun x => by
    have h0 := hsq _ _ (hM x)
    have hs : ∑ i : Fin 3, (gradVec u x i) ^ 2 ≤ ∑ _i : Fin 3, G ^ 2 :=
      Finset.sum_le_sum fun i _ => hsq _ _ (hG x i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    push_cast at hs; linarith
  have hiu : IntegrableOn (fun x => (u x) ^ 2) (boxSetND b3 L) :=
    hint _ (hu.continuous.pow 2) (M ^ 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact hsq _ _ (hM x)
  have hig : IntegrableOn (fun x => ∑ i : Fin 3, (gradVec u x i) ^ 2) (boxSetND b3 L) :=
    hint _ (continuous_finsetSum _ fun i _ => (hgc i).pow 2) (M ^ 2 + 3 * G ^ 2) fun x => by
      rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have := hpt x; nlinarith [sq_nonneg (u x)]
  rw [h1_norm_sq_eq, h1ValNormSq_embH1 hL hu, h1GradNormSq_embH1 hL hu,
    ← integral_add hiu hig]
  calc ∫ x in boxSetND b3 L, ((u x) ^ 2 + ∑ i : Fin 3, (gradVec u x i) ^ 2)
      ≤ ∫ _x in boxSetND b3 L, (M ^ 2 + 3 * G ^ 2) :=
        setIntegral_mono_on (hiu.add hig) (integrableOn_const hfin)
          (measurableSet_boxSetND b3 L) fun x _ => hpt x
    _ = L ^ 3 * (M ^ 2 + 3 * G ^ 2) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_boxSetND_b3_slab hL,
          ENNReal.toReal_ofReal (by positivity)]

private theorem hasFDerivAt_coord_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) (k : Fin 3)
    (x : R3) :
    HasFDerivAt (fun p : R3 => f (p k))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (x k))).comp
        (EuclideanSpace.proj k)) x :=
  (hf (x k)).hasDerivAt.hasFDerivAt.comp x (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).hasFDerivAt

/-- Partial derivatives of a separable product `χ(x 0) η₁(x 1) η₂(x 2)`. -/
theorem gradVec_sepProd {χ η₁ η₂ : ℝ → ℝ} (hχ : Differentiable ℝ χ) (h1 : Differentiable ℝ η₁)
    (h2 : Differentiable ℝ η₂) (x : R3) (i : Fin 3) :
    gradVec (fun p : R3 => χ (p 0) * η₁ (p 1) * η₂ (p 2)) x i =
      (if i = 0 then deriv χ (x 0) else χ (x 0)) *
      (if i = 1 then deriv η₁ (x 1) else η₁ (x 1)) *
      (if i = 2 then deriv η₂ (x 2) else η₂ (x 2)) := by
  have hd := ((hasFDerivAt_coord_comp hχ 0 x).mul (hasFDerivAt_coord_comp h1 1 x)).mul
    (hasFDerivAt_coord_comp h2 2 x)
  unfold gradVec
  rw [show (fun p : R3 => χ (p 0) * η₁ (p 1) * η₂ (p 2)) =
    ((fun p : R3 => χ (p 0)) * fun p => η₁ (p 1)) * fun p => η₂ (p 2) from rfl, hd.fderiv]
  fin_cases i <;> simp <;> ring

/-- **`c_bump`.** For the product bump test `φ = χ(x 0) η_{r,y₁}(x 1) η_{r,y₂}(x 2)` with
`|χ|, |χ'| ≤ M_χ` and `|ψ'| ≤ K` for the unit bump:
`‖φ‖²_{H¹(Q_L)} ≤ L³ ((M_χ r⁻²)² + 3 (M_χ r⁻¹ (r⁻¹ + K r⁻²))²)`. -/
theorem norm_embH1_bumpTest_sq_le {L : ℝ} (hL : 0 < L) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    {Mχ : ℝ} (hχM : ∀ t, |χ t| ≤ Mχ) (hχM' : ∀ t, |deriv χ t| ≤ Mχ)
    {K : ℝ} (hK : ∀ x, |deriv unitBump x| ≤ K) {r : ℝ} (hr : 0 < r) (y₁ y₂ : ℝ)
    (hφ : ContDiff ℝ 1 (fun p : R3 => χ (p 0) * bumpTest r y₁ (p 1) * bumpTest r y₂ (p 2))) :
    ‖embH1 L hL (fun p : R3 => χ (p 0) * bumpTest r y₁ (p 1) * bumpTest r y₂ (p 2)) hφ‖ ^ 2 ≤
      L ^ 3 * ((Mχ * (r⁻¹ * r⁻¹)) ^ 2 + 3 * (Mχ * (r⁻¹ * (r⁻¹ + K / r ^ 2))) ^ 2) := by
  have hMχ : 0 ≤ Mχ := (abs_nonneg _).trans (hχM 0)
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hri : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  have hKr : 0 ≤ K / r ^ 2 := by positivity
  have hb : ∀ y t, |bumpTest r y t| ≤ r⁻¹ := fun y t => by
    rw [abs_of_nonneg (bumpTest_nonneg hr y t)]; exact bumpTest_le hr y t
  have hb' : ∀ y t, |bumpTest r y t| ≤ r⁻¹ + K / r ^ 2 := fun y t => (hb y t).trans (by linarith)
  have hd' : ∀ y t, |deriv (bumpTest r y) t| ≤ r⁻¹ + K / r ^ 2 := fun y t =>
    (abs_deriv_bumpTest_le hr hK y t).trans (by linarith)
  have hdb : ∀ y, Differentiable ℝ (bumpTest r y) := fun y =>
    (contDiff_bumpTest r y).differentiable (by simp)
  refine norm_embH1_sq_le hL hφ (fun x => ?_) (fun x i => ?_)
  · rw [abs_mul, abs_mul]
    calc |χ (x 0)| * |bumpTest r y₁ (x 1)| * |bumpTest r y₂ (x 2)| ≤ Mχ * r⁻¹ * r⁻¹ := by
          gcongr
          · exact hχM _
          · exact hb _ _
          · exact hb _ _
      _ = Mχ * (r⁻¹ * r⁻¹) := by ring
  · rw [gradVec_sepProd (hχ.differentiable one_ne_zero) (hdb y₁) (hdb y₂)]
    rw [abs_mul, abs_mul]
    have hA : |(if i = 0 then deriv χ (x 0) else χ (x 0))| ≤ Mχ := by
      split_ifs
      · exact hχM' _
      · exact hχM _
    have hB : ∀ (j : Fin 3) (y : ℝ) (s : ℝ), (j = 1 ∨ j = 2) →
        |(if i = j then deriv (bumpTest r y) s else bumpTest r y s)| ≤ r⁻¹ + K / r ^ 2 := by
      intro j y s _; split_ifs
      · exact hd' _ _
      · exact hb' _ _
    have hC : ∀ (j : Fin 3) (y : ℝ) (s : ℝ), i ≠ j →
        |(if i = j then deriv (bumpTest r y) s else bumpTest r y s)| ≤ r⁻¹ := by
      intro j y s hij; split_ifs with h
      · exact absurd h hij
      · exact hb _ _
    have hr1 : 0 ≤ r⁻¹ + K / r ^ 2 := by positivity
    by_cases hi1 : i = 1
    · calc _ ≤ Mχ * (r⁻¹ + K / r ^ 2) * r⁻¹ := by
            gcongr
            · exact hB 1 y₁ _ (Or.inl rfl)
            · exact hC 2 y₂ _ (by rw [hi1]; decide)
        _ = Mχ * (r⁻¹ * (r⁻¹ + K / r ^ 2)) := by ring
    · calc _ ≤ Mχ * r⁻¹ * (r⁻¹ + K / r ^ 2) := by
            gcongr
            · exact hC 1 y₁ _ hi1
            · exact hB 2 y₂ _ (Or.inr rfl)
        _ = Mχ * (r⁻¹ * (r⁻¹ + K / r ^ 2)) := by ring

end MathlibExt.Analysis.Scattering.SlabFacePairing3D
