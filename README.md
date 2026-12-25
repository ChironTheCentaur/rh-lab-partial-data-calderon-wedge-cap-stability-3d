# Partial-Data 3D Calderón: Disjoint Tiny Patches, Plane+Cap Geometry, Log-Log Stability & Spherical Isakov (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of four 3D partial-data Calderón milestones:

1. **`tiny_patch_two_face_no_collar_calderon_3D_H1`** — Uniqueness on `closedBox3 L` from arbitrarily tiny (possibly disjoint) open Dirichlet and Neumann patches `ΓD, ΓN` meeting `OpenFrontFace3D L` via weak `H¹` DtN pairings. The two adjacent hidden faces `{x₁ = -L/2}` and `{x₂ = -L/2}` (and their edge) are exempt from the prescribed collar; both `C²` conductivities (`0 < c_min ≤ γᵢ ≤ C_max`) satisfy zero normal derivatives `∂₁γᵢ = 0` on `{x₁ = -L/2}` and `∂₂γᵢ = 0` on `{x₂ = -L/2}` and equal `1` on the remaining four-face `δ`-collar `HasWedgeCollar L δ γᵢ`.
2. **`plane_cap_tiny_patch_calderon_3D_interior`** — Uniqueness on the Kelvin-inverted curvilinear cube `capDomain (-s) r L b₀ ⊆ B(0, s)` from equal variational DtN pairings `capVarPair` on two arbitrarily tiny open patches `ΓD, ΓN` meeting `capFrontFace`. Positive `C²` conductivities `γ₁, γ₂` satisfy (a) zero planar normal derivative `∂₁γᵢ = 0` on `capNbhd ∩ {x₁ = 0}`, (b) spherical Robin condition `x · ∇γᵢ = -γᵢ` on `capNbhd ∩ {‖x‖ = s}`, and (c) prescribed `γᵢ = invFactor` on the Kelvin-transformed four-face `δ`-collar.
3. **`single_face_loglog_stability_3D_H1`** — **Heck–Wang (2006)** unconditional log-log stability `‖γ₁ - γ₂‖_{L²(Q_L)} ≤ C (log log (1/ε))^{-2α/(2α+3)}` for positive `C²` conductivities whose deviations `γᵢ - 1` have `tsupport (γᵢ - 1) ⊆ X ⊆ closedBall 0 R` (`2R < L`), under uniform a priori bounds `0 < c_min ≤ γᵢ ≤ C_max`, `|∂_j γᵢ| ≤ M₁` on `Q_L`, `‖liouvillePotentialReal γᵢ‖ ≤ M`, and Fourier `H^α` energy `≤ S_H²`. The data error quantifies over all Dirichlet inputs `G ∈ H1Box3 L` and all `C²` Neumann tests `φ` (jet `Φ`) vanishing on `∂Q_L \ OpenFrontFace3D L`, with `|B(γ₁; U₁, Φ) - B(γ₂; U₂, Φ)| ≤ ε ‖G‖ ‖Φ‖` scaled by ambient `L²(Q_L; ℝ⁴)` jet norms.
4. **`spherical_isakov_partial_data_uniqueness_3D`** — **Isakov (2007)** partial-data uniqueness (`q₁ =ᵐ q₂` on `Ω`) for bounded measurable potentials with well-posed Schrödinger forms `IsSchrodWellPosedDom Ω qᵢ` on any bounded measurable set `Ω ⊆ B(c, ρ)` with `c, p ∉ closure Ω` and `p ∈ sphere c ρ` (with no openness assumption on `Ω` and no requirement that `closure Ω` meet `sphere c ρ`). Formulated directly in `L²(Ω; ℝ⁴)` jet spaces rather than via a boundary trace operator, with both data arguments `G, H` in the closed jet span `H10DomOffSet Ω (sphere c ρ)` and interior test space `H10DomSet Ω` (which collapses to `{0}` when `Ω` has empty interior).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
