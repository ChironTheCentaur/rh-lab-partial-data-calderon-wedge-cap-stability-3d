# Partial-Data 3D Calderón: Disjoint Tiny Patches, Plane+Cap Geometry, Log-Log Stability & Spherical Isakov (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of four 3D partial-data Calderón milestones:

1. **`tiny_patch_two_face_no_collar_calderon_3D_H1`** — Uniqueness from arbitrarily tiny (even disjoint!) open Dirichlet and Neumann patches on the front face, with zero collar on two adjacent hidden faces `{x₁ = -L/2}` and `{x₂ = -L/2}` and their edge.
2. **`plane_cap_tiny_patch_calderon_3D_interior`** — Curved hidden plane (`x₁ = 0`) plus hidden spherical cap (`‖x‖ = s`) uniqueness via Kelvin inversion from two arbitrarily tiny disjoint patches.
3. **`single_face_loglog_stability_3D_H1`** — **Heck–Wang (2006)** unconditional log-log stability `‖γ₁ - γ₂‖_{L²(Q_L)} ≤ C (log log (1/ε))^{-2α/(2α+3)}` from single-face weak `H¹` DtN operator-norm error.
4. **`spherical_isakov_partial_data_uniqueness_3D`** — **Isakov (2007)** partial-data uniqueness for bounded measurable potentials on `Ω ⊆ B(c, ρ)` with inaccessible spherical boundary `sphere c ρ`.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
