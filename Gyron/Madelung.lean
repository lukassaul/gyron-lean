import Mathlib

/-!
# Schrödinger ⇔ Madelung fluid, and which gradient energy gives the Bohm term

Write `ψ = R e^{iθ}` with `R > 0`, density `ρ = R²`, velocity `u = (ħ/m) ∂ₓθ`.
After the common factor `e^{iθ}` is removed, the derivatives of `ψ` are
determined by the jets of `R` and `θ`:

  `e^{-iθ} ∂ₜψ  = Rₜ + i R θₜ`
  `e^{-iθ} ∂ₓ²ψ = (Rₓₓ - R θₓ²) + i (2 Rₓ θₓ + R θₓₓ)`

(the chain-rule expansion; lifting the pointwise statement to functions is the
next step). One space dimension; 3D is the same algebra componentwise.

## Results
* `madelung_jet`: Schrödinger holds at a point iff continuity and the
  quantum Hamilton–Jacobi equation (with the Bohm potential) hold there.
* `bohm_in_rho`: the Bohm potential written in `ρ`.
* `korteweg_is_bohm_iff`: a capillary (Korteweg) energy `∫ κ(ρ) ρₓ²/2` gives
  the Bohm term iff `κ(ρ) = ħ²/(4mρ)`, the Fisher-information form.
* `constant_korteweg_not_bohm`: constant `κ` (the gradient energy of the current
  mean-field Hamiltonian, `∝ |∇H|²`) never gives the Bohm term. The Bohm form has
  to come from elsewhere (in the gyron programme: the odd part of the swerve).

Quantization of circulation (single-valued `ψ`, Wallstrom's objection) is not
addressed here; in the gyron model it is meant to come from clinon winding.
-/

open Complex

noncomputable section

namespace Gyron.Madelung

/-- `e^{-iθ} ∂ₜψ` in terms of jets. -/
noncomputable def ψt (R Rt θt : ℝ) : ℂ := (Rt : ℂ) + I * ((R * θt : ℝ) : ℂ)

/-- `e^{-iθ} ∂ₓ²ψ` in terms of jets. -/
noncomputable def ψxx (R Rx Rxx θx θxx : ℝ) : ℂ :=
  ((Rxx - R * θx ^ 2 : ℝ) : ℂ) + I * ((2 * Rx * θx + R * θxx : ℝ) : ℂ)

/-- The Schrödinger equation `iħ ∂ₜψ = -(ħ²/2m) ∂ₓ²ψ + Vψ`, divided by `e^{iθ}`. -/
def Schrodinger (hb m V R Rt Rx Rxx θt θx θxx : ℝ) : Prop :=
  (hb : ℂ) * (I * ψt R Rt θt) =
    ((-(hb ^ 2 / (2 * m)) : ℝ) : ℂ) * ψxx R Rx Rxx θx θxx + ((V * R : ℝ) : ℂ)

/-- Continuity `∂ₜρ + ∂ₓ(ρu) = 0` with `ρ = R²`, `u = (ħ/m)θₓ`. -/
def Continuity (hb m R Rt Rx θx θxx : ℝ) : Prop :=
  2 * R * Rt + hb / m * (2 * R * Rx * θx + R ^ 2 * θxx) = 0

/-- Quantum Hamilton–Jacobi for `S = ħθ`, with the Bohm potential `-(ħ²/2m) Rₓₓ/R`. -/
def QHJ (hb m V R Rxx θt θx : ℝ) : Prop :=
  hb * θt + (hb * θx) ^ 2 / (2 * m) + V - hb ^ 2 / (2 * m) * (Rxx / R) = 0

section parts
variable (hb m V R Rt Rx Rxx θt θx θxx : ℝ)

theorem lhs_re : ((hb : ℂ) * (I * ψt R Rt θt)).re = -(hb * (R * θt)) := by
  simp [ψt]

theorem lhs_im : ((hb : ℂ) * (I * ψt R Rt θt)).im = hb * Rt := by
  simp [ψt]

theorem rhs_re :
    (((-(hb ^ 2 / (2 * m)) : ℝ) : ℂ) * ψxx R Rx Rxx θx θxx + ((V * R : ℝ) : ℂ)).re =
      -(hb ^ 2 / (2 * m)) * (Rxx - R * θx ^ 2) + V * R := by
  rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  simp only [ψxx, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im,
    neg_zero, add_zero]

theorem rhs_im :
    (((-(hb ^ 2 / (2 * m)) : ℝ) : ℂ) * ψxx R Rx Rxx θx θxx + ((V * R : ℝ) : ℂ)).im =
      -(hb ^ 2 / (2 * m)) * (2 * Rx * θx + R * θxx) := by
  rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
  simp only [ψxx, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re,
    zero_add]

end parts

/-- **Madelung.** At any point where `R ≠ 0`, the Schrödinger equation holds iff
the continuity equation and the quantum Hamilton–Jacobi equation hold. -/
theorem madelung_jet (hb m V R Rt Rx Rxx θt θx θxx : ℝ)
    (hhb : hb ≠ 0) (hm : m ≠ 0) (hR : R ≠ 0) :
    Schrodinger hb m V R Rt Rx Rxx θt θx θxx ↔
      Continuity hb m R Rt Rx θx θxx ∧ QHJ hb m V R Rxx θt θx := by
  unfold Schrodinger Continuity QHJ
  rw [Complex.ext_iff, lhs_re, lhs_im, rhs_re, rhs_im]
  constructor
  · rintro ⟨hre, him⟩
    refine ⟨?_, ?_⟩
    · linear_combination (norm := (field_simp; try ring)) (2 * R / hb) * him
    · linear_combination (norm := (field_simp; try ring)) (-1 / R) * hre
  · rintro ⟨hc, hh⟩
    refine ⟨?_, ?_⟩
    · linear_combination (norm := (field_simp; try ring)) (-R) * hh
    · linear_combination (norm := (field_simp; try ring)) (hb / (2 * R)) * hc

/-- The Bohm potential in terms of `ρ = R²`: with `ρₓ = 2RRₓ`, `ρₓₓ = 2Rₓ² + 2RRₓₓ`,
`-(ħ²/2m) Rₓₓ/R = -(ħ²/4mρ) ρₓₓ + (ħ²/8mρ²) ρₓ²`. -/
theorem bohm_in_rho (hb m R Rx Rxx : ℝ) (hm : m ≠ 0) (hR : R ≠ 0) :
    -(hb ^ 2 / (2 * m)) * (Rxx / R) =
      -(hb ^ 2 / (4 * m * R ^ 2)) * (2 * Rx ^ 2 + 2 * R * Rxx) +
        hb ^ 2 / (8 * m * (R ^ 2) ^ 2) * (2 * R * Rx) ^ 2 := by
  field_simp
  ring

/-- Chemical potential `δE/δρ` of the capillary energy `E = ∫ κ(ρ) ρₓ²/2`, at a
point, given `κ = κ(ρ)` and `κ' = κ'(ρ)`: `μ = -κ' ρₓ²/2 - κ ρₓₓ`. -/
def kortewegMu (κ κ' ρx ρxx : ℝ) : ℝ := -(κ' * ρx ^ 2 / 2) - κ * ρxx

/-- Bohm potential in `ρ`-jets. -/
noncomputable def bohmQ (hb m ρ ρx ρxx : ℝ) : ℝ :=
  -(hb ^ 2 / (4 * m * ρ)) * ρxx + hb ^ 2 / (8 * m * ρ ^ 2) * ρx ^ 2

/-- **Which gradient energy is quantum.** A Korteweg energy reproduces the Bohm
potential for every flow iff `κ = ħ²/(4mρ)` and `κ' = -ħ²/(4mρ²)`, i.e.
`κ(ρ) = ħ²/(4mρ)`: the Fisher-information energy `(ħ²/8m) ∫ ρₓ²/ρ`. -/
theorem korteweg_is_bohm_iff (hb m ρ κ κ' : ℝ) (hm : m ≠ 0) (hρ : ρ ≠ 0) :
    (∀ ρx ρxx : ℝ, kortewegMu κ κ' ρx ρxx = bohmQ hb m ρ ρx ρxx) ↔
      (κ = hb ^ 2 / (4 * m * ρ) ∧ κ' = -(hb ^ 2 / (4 * m * ρ ^ 2))) := by
  constructor
  · intro h
    have h01 := h 0 1
    have h10 := h 1 0
    simp only [kortewegMu, bohmQ] at h01 h10
    refine ⟨?_, ?_⟩
    · linear_combination (norm := (field_simp; try ring)) (-1) * h01
    · linear_combination (norm := (field_simp; try ring)) (-2) * h10
  · rintro ⟨rfl, rfl⟩ ρx ρxx
    simp only [kortewegMu, bohmQ]
    field_simp
    ring

/-- A constant-coefficient Korteweg energy (`κ' = 0`) never gives the Bohm term. -/
theorem constant_korteweg_not_bohm (hb m ρ κ : ℝ) (hhb : hb ≠ 0) (hm : m ≠ 0) (hρ : ρ ≠ 0) :
    ¬ (∀ ρx ρxx : ℝ, kortewegMu κ 0 ρx ρxx = bohmQ hb m ρ ρx ρxx) := by
  intro h
  have h2 := ((korteweg_is_bohm_iff hb m ρ κ 0 hm hρ).mp h).2
  have h3 : hb ^ 2 / (4 * m * ρ ^ 2) = 0 := by linarith
  simp [hhb, hm, hρ] at h3

end Gyron.Madelung
