# Gyron field equations in Lean 4

Formal statements that the field equations of physics follow from the cold choral gyron fluid, given explicitly stated assumptions.

| File | Main theorem | Content |
|---|---|---|
| `Gyron/Maxwell.lean` | `maxwell` | Transverse spin waves of the linearized `ℓ=1` hierarchy satisfy all four source-free Maxwell equations under the dictionary `B = S/I₂`, `E = -(ε:W)/I₂`; longitudinal spin waves have no restoring force; `ω² = c²k²`. |
| `Gyron/Madelung.lean` | `madelung_jet`, `korteweg_is_bohm_iff` | Schrödinger ⇔ continuity + quantum Hamilton–Jacobi. A Korteweg energy gives the Bohm term iff `κ(ρ) = ħ²/4mρ`; constant `κ` never does. |
| `Gyron/LinearGR.lean` | `gordon_linearizes_to_GR`, `boost_invariant_iff` | A Fresnel-dragged index `1-2Φ` (Gordon metric) gives exactly linearized GR for any source 4-velocity (`k = 4`, `α₁ = 0`); the counterflow wave operator is Lorentz-invariant iff `c_g = c`. |

## Assumptions not formalized
- Mean-field, cold, single-stream equations (`operational-equations.md`), linearized; `ℓ=1` truncation with isotropic closure.
- Madelung: pointwise (jet) form; lifting to functions via the chain rule is still to do. Circulation quantization is not addressed.
- Gravity: preferred-frame conditions 2 (Lorentz-scalar source) and 3 (push transformed to the body frame); that the counterflow index is `1-2Φ`.

## Build
Pinned to Lean v4.15.0 and the matching Mathlib tag. GitHub Actions builds every push (`.github/workflows/lean.yml`). Locally, with elan:

    lake exe cache get     # prebuilt Mathlib
    lake build
