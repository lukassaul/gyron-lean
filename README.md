# Gyron field equations in Lean 4

Formal statements that the field equations of physics follow from the cold choral gyron fluid, given explicitly stated assumptions.

| File | Main theorem | Content |
|---|---|---|
| `Gyron/Brackets.lean` | `generates_iff`, `newton`, `third_law` | The single-gyron brackets $\{x_i,v_j\}=\delta_{ij}/m$, $\{s_i,s_j\}=\epsilon_{ijk}s_k$ generate exactly $m\dot{\mathbf v}=-\nabla\varepsilon$ and $\dot{\mathbf s}=\mathbf h\times\mathbf s$. They also give energy conservation and the spin Casimir. A translation-invariant pair interaction gives Newton's third law. |
| `Gyron/Equivalence.lean` | `universal_free_fall_constituents`, `inertia_of_energy`, `strong_equivalence_iff` | The equivalence principle in three steps. (1) A composite of gyrons obeys centre-of-mass Newton, and a mass-proportional push gives universal free fall. (2) The soliton dispersion $\omega^2=c^2k^2+\mu^2$ gives $p=(E/c^2)v_g$, so a push $\propto E$ makes free fall universal for every form of energy. (3) The strong principle holds if and only if the Nordtvedt term $\eta\Omega$ vanishes. |
| `Gyron/Maxwell.lean` | `maxwell` | Transverse spin waves of the linearized `ℓ=1` hierarchy satisfy all four source-free Maxwell equations under the dictionary `B = S/I₂`, `E = -(ε:W)/I₂`; longitudinal spin waves have no restoring force; `ω² = c²k²`. |
| `Gyron/Madelung.lean` | `madelung_jet`, `korteweg_is_bohm_iff` | Schrödinger ⇔ continuity + quantum Hamilton–Jacobi. A Korteweg energy gives the Bohm term iff `κ(ρ) = ħ²/4mρ`; constant `κ` never does. |
| `Gyron/Sources.lean` | `ampere`, `spin_E_is_potential_E`, `franklin_fixed_by_spin` | With weight conservation, the weight-sector potentials satisfy the inhomogeneous Maxwell equations, and charge conservation follows. The spin-flux electric field is forced to be the transverse part of $-\nabla\Phi-\partial_t\mathbf A$. Once $\mathbf S/I_2=\nabla\times\mathbf A$, Franklin's sign is tied to spin handedness, so charge conjugation acts as a mirror on spin. |
| `Gyron/LinearGR.lean` | `gordon_linearizes_to_GR`, `boost_invariant_iff` | A Fresnel-dragged index `1-2Φ` (Gordon metric) gives exactly linearized GR for any source 4-velocity (`k = 4`, `α₁ = 0`); the counterflow wave operator is Lorentz-invariant iff `c_g = c`. |

## Assumptions not formalized
- Mean-field, cold, single-stream equations (`operational-equations.md`), linearized; `ℓ=1` truncation with isotropic closure.
- Madelung: pointwise (jet) form; lifting to functions via the chain rule is still to do. Circulation quantization is not addressed.
- Gravity: preferred-frame conditions 2 (Lorentz-scalar source) and 3 (push transformed to the body frame); that the counterflow index is `1-2Φ`.

## Build
Pinned to Lean v4.15.0 and the matching Mathlib tag. GitHub Actions builds every push (`.github/workflows/lean.yml`). Locally, with elan:

    lake exe cache get     # prebuilt Mathlib
    lake build
