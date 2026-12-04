import Mathlib
import Gyron.Maxwell

/-!
# Maxwell with sources from the weight sector, and the sign of the electric field

Dictionary (Paper I, Table "fluid-moment dictionary"):
* electric potential `Φ = g K`, with `K` the weight density and `g = g_Φ`;
* vector potential `A = (g/c²) F`, with `F` the weight current;
* magnetic field `B = ∇ × A`, which Paper I identifies with the spin density, `S/I₂`;
* weight is conserved: `∂ₜK + ∇·F = 0`.

Plane waves `∝ exp(i(k·x - ωt))`. As in `Maxwell.lean`, the common factor `i` is
removed from the field amplitudes: `E = i·Ef` and `B = i·Bf`, with
`Ef = ωA - Φk` and `Bf = k × A`. Maxwell's equations then read
`k·Ef = -ρ/ε₀`, `k·Bf = 0`, `k × Ef = ω Bf`, `k × Bf = -μ₀J - (ω/c²) Ef`,
and charge conservation reads `ωρ = k·J`.

## Results
* `lorenz`: weight conservation puts the potentials in Lorenz gauge.
* `gauss_E`, `gauss_B`, `faraday`, `ampere`, `charge_conservation`: the weight
  sector satisfies the full inhomogeneous Maxwell equations, with
  `ρ = ε₀ □Φ`, `J = □A / μ₀`. Charge conservation follows from weight conservation.
* `charge_conjugation`: `g ↦ -g` flips `E, B, ρ, J` together (Franklin's freedom).
* `spin_E_is_potential_E`: a transverse spin-sector field obeying Faraday with
  `B_spin = ∇×A` is exactly the transverse part of `-∇Φ - ∂ₜA`. Its sign
  relative to the Coulomb part is therefore not a convention.
* `franklin_fixed_by_spin`: once `S/I₂ = ∇ × A`, the sign of `g` is determined.
  `franklin_flip_is_mirror`: flipping Franklin's convention requires reversing
  the spin, `S ↦ -S`.
-/

open Matrix

macro "fs" : tactic => `(tactic| first | (field_simp; done) | (field_simp; ring))

noncomputable section

namespace Gyron.Sources

open Gyron.Maxwell (V3 PT cross_cross_self dot_PT dot_cross_self)

/-- A plane wave of the weight sector, obeying weight conservation `ω K = k·F`. -/
structure WeightWave where
  k : V3
  ω : ℝ
  K : ℝ
  F : V3
  cont : ω * K = k ⬝ᵥ F

variable (g g' c ε₀ μ₀ : ℝ) (w : WeightWave)

def Phi : ℝ := g * w.K
def A : V3 := (g / c ^ 2) • w.F
def Ef : V3 := w.ω • A g c w - Phi g w • w.k
def Bf : V3 := w.k ×₃ A g c w
def rho : ℝ := ε₀ * (w.k ⬝ᵥ w.k - w.ω ^ 2 / c ^ 2) * Phi g w
def J : V3 := ((w.k ⬝ᵥ w.k - w.ω ^ 2 / c ^ 2) / μ₀) • A g c w

/-- Weight conservation gives the Lorenz gauge, `k·A = ωΦ/c²`. -/
theorem lorenz : w.k ⬝ᵥ A g c w = w.ω * Phi g w / c ^ 2 := by
  simp only [A, Phi, dotProduct_smul, smul_eq_mul, ← w.cont]
  ring

theorem gauss_E (hε : ε₀ ≠ 0) : w.k ⬝ᵥ Ef g c w = -(rho g c ε₀ w / ε₀) := by
  rw [Ef, dotProduct_sub, dotProduct_smul, dotProduct_smul, lorenz, rho]
  simp only [smul_eq_mul]
  fs

theorem gauss_B : w.k ⬝ᵥ Bf g c w = 0 := dot_cross_self w.k _

theorem faraday : w.k ×₃ Ef g c w = w.ω • Bf g c w := by
  rw [Ef, _root_.map_sub, _root_.map_smul, _root_.map_smul, cross_self, smul_zero,
    sub_zero, Bf]

theorem ampere (hμ : μ₀ ≠ 0) (hc : c ≠ 0) :
    w.k ×₃ Bf g c w = -(μ₀ • J g c μ₀ w) - (w.ω / c ^ 2) • Ef g c w := by
  rw [Bf, cross_cross_self, lorenz]
  ext i
  simp only [Ef, J, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  fs

theorem charge_conservation (hμ : μ₀ ≠ 0) (hc : c ≠ 0) (hem : ε₀ * μ₀ * c ^ 2 = 1) :
    w.ω * rho g c ε₀ w = w.k ⬝ᵥ J g c μ₀ w := by
  rw [J, dotProduct_smul, lorenz, rho, smul_eq_mul]
  have hε : ε₀ = 1 / (μ₀ * c ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hμ (pow_ne_zero 2 hc))]
    linear_combination hem
  rw [hε]
  fs

/-- Franklin's freedom: `g ↦ -g` flips all fields and sources together. -/
theorem charge_conjugation :
    Ef (-g) c w = -Ef g c w ∧ Bf (-g) c w = -Bf g c w ∧
      rho (-g) c ε₀ w = -rho g c ε₀ w ∧ J (-g) c μ₀ w = -J g c μ₀ w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i; simp [Ef, A, Phi] <;> ring
  · simp only [Bf, A, neg_div, neg_smul, _root_.map_neg]
  · simp [rho, Phi] <;> ring
  · ext i; simp [J, A] <;> ring

/-- A transverse field is determined by its curl. -/
theorem transverse_unique (k E₁ E₂ : V3) (hk : k ⬝ᵥ k ≠ 0)
    (h1 : k ⬝ᵥ E₁ = 0) (h2 : k ⬝ᵥ E₂ = 0) (hc : k ×₃ E₁ = k ×₃ E₂) : E₁ = E₂ := by
  have hD : k ⬝ᵥ (E₁ - E₂) = 0 := by rw [dotProduct_sub, h1, h2, sub_self]
  have h3 := cross_cross_self k (E₁ - E₂)
  rw [_root_.map_sub, hc, sub_self, _root_.map_zero, hD, zero_smul, zero_sub] at h3
  have h4 : (k ⬝ᵥ k) • (E₁ - E₂) = 0 := by rw [← neg_eq_zero, ← h3]
  rcases smul_eq_zero.mp h4 with h | h
  · exact absurd h hk
  · exact sub_eq_zero.mp h

/-- **The spin-flux field is the potential field.** If the spin sector's magnetic
field equals `∇ × A`, any transverse spin-sector electric field that obeys
Faraday's law is exactly the transverse part of `-∇Φ - ∂ₜA`. -/
theorem spin_E_is_potential_E (hk : w.k ⬝ᵥ w.k ≠ 0) (Es Bs : V3)
    (hB : Bs = Bf g c w) (hT : w.k ⬝ᵥ Es = 0) (hF : w.k ×₃ Es = w.ω • Bs) :
    Es = PT w.k (Ef g c w) := by
  apply transverse_unique w.k _ _ hk hT (dot_PT w.k _ hk)
  rw [hF, hB, PT, _root_.map_sub, _root_.map_smul, cross_self, smul_zero, sub_zero, faraday]

/-- **Franklin's sign is fixed by spin handedness.** If the spin density is the
magnetic field, `S/I₂ = ∇ × A`, for two values of `g`, and the weight current
has a curl, the two values agree. -/
theorem franklin_fixed_by_spin (hc : c ≠ 0) (S : V3) (I₂ : ℝ) (hX : w.k ×₃ w.F ≠ 0)
    (h1 : I₂⁻¹ • S = Bf g c w) (h2 : I₂⁻¹ • S = Bf g' c w) : g = g' := by
  rw [h1, Bf, Bf, A, A, _root_.map_smul, _root_.map_smul] at h2
  have h3 := smul_left_injective ℝ hX h2
  exact (div_left_inj' (pow_ne_zero 2 hc)).mp h3

/-- Flipping Franklin's convention (`g ↦ -g`) keeps `S/I₂ = ∇ × A` only if the
spin is reversed: charge conjugation is a mirror of the spin. -/
theorem franklin_flip_is_mirror (S : V3) (I₂ : ℝ) (h : I₂⁻¹ • S = Bf g c w) :
    I₂⁻¹ • (-S) = Bf (-g) c w := by
  rw [smul_neg, h, (charge_conjugation g c 0 0 w).2.1]

end Gyron.Sources
