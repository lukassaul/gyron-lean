import Mathlib

/-!
# Linearized general relativity from the counterflow index

Source: `preferred-frame-gravity.md`. The counterflow region around a mass acts
on light as a refractive medium of index `n = 1 - 2Φ`. The note lists four
conditions under which every effect of motion through the vacuum cancels at
`O(w²)`:

1. hand-off speed `c_g = c`;
2. the source is a Lorentz scalar (conversion ∝ rest energy, per proper time);
3. the push is the counterflow transformed into the body's frame;
4. a moving source's index pattern is Fresnel-dragged (a moving dielectric).

Conditions 2 and 3 are physical hypotheses about the transport problem and are
not formalized. This file proves what 1 and 4 deliver.

## Results
* `boost_invariant_iff`: the counterflow wave operator `ω²/c_g² - k²` is invariant
  under Lorentz boosts with light speed `c` iff `c_g = c` (condition 1).
* `gordon_linearizes_to_GR`: the Gordon optical metric of a medium of index
  `1 - 2Φ` moving with any 4-velocity `u`, conformally rescaled, has first-order
  part `-2Φ(η + 2u⊗u)`. That is exactly the linearized metric of a mass moving
  with 4-velocity `u` (`h̄ = -4Φ u⊗u`). (Condition 4 ⇒ linearized GR.)
* `gravitomagnetic_coefficient`, `alpha1_vanishes`: in particular `g₀ᵢ = 4Φwᵢ`,
  GR's coefficient `k = 4`, hence PPN `α₁ = 2k - 8 = 0`.
* `newtonian_limit`: static sources give the Poisson equation.
-/

namespace Gyron.LinearGR

/-! ## Condition 1: the hand-off speed -/

/-- Fourier symbol of the counterflow wave operator with hand-off speed `cg`. -/
noncomputable def waveSymbol (cg ω k : ℝ) : ℝ := ω ^ 2 / cg ^ 2 - k ^ 2

/-- Boost of `(ω, k)` with velocity `v`, Lorentz factor `γ`, light speed `c`. -/
def boostω (v γ ω k : ℝ) : ℝ := γ * (ω - v * k)
noncomputable def boostk (c v γ ω k : ℝ) : ℝ := γ * (k - v * ω / c ^ 2)

/-- The counterflow wave operator is invariant under all Lorentz boosts (with the
light speed `c` of rods, clocks and light) iff the hand-off speed equals `c`. -/
theorem boost_invariant_iff (c cg : ℝ) (hc : 0 < c) (hcg : 0 < cg) :
    (∀ v γ ω k : ℝ, γ ^ 2 * (1 - v ^ 2 / c ^ 2) = 1 →
      waveSymbol cg (boostω v γ ω k) (boostk c v γ ω k) = waveSymbol cg ω k) ↔
      cg = c := by
  have hc0 : c ≠ 0 := hc.ne'
  have hcg0 : cg ≠ 0 := hcg.ne'
  constructor
  · intro h
    -- test boost: v = 3c/5, γ = 5/4, wave (ω, k) = (1, 0)
    have h1 := h (3 * c / 5) (5 / 4) 1 0 (by field_simp; ring)
    simp only [waveSymbol, boostω, boostk] at h1
    field_simp at h1
    have h3 : (3600 * c ^ 2 * cg ^ 2) * (c ^ 2 - cg ^ 2) = 0 := by linear_combination h1
    have h5 : c ^ 2 - cg ^ 2 = 0 := by
      rcases mul_eq_zero.mp h3 with h | h
      · exfalso
        have : (0 : ℝ) < 3600 * c ^ 2 * cg ^ 2 := by positivity
        linarith
      · exact h
    have h4 : (cg - c) * (cg + c) = 0 := by linear_combination -h5
    rcases mul_eq_zero.mp h4 with h | h <;> linarith
  · intro heq v γ ω k hγ
    rw [heq]
    simp only [waveSymbol, boostω, boostk]
    linear_combination (ω ^ 2 / c ^ 2 - k ^ 2) * hγ

/-! ## Condition 4: Fresnel-dragged index ⇒ linearized GR -/

abbrev V4 := Fin 4 → ℝ

/-- Minkowski metric, signature `(-,+,+,+)`, `c = 1`. -/
def η (μ ν : Fin 4) : ℝ := if μ = ν then (if μ = 0 then -1 else 1) else 0

/-- Index of the counterflow region (`Φ < 0` near a mass). -/
def n (Φ : ℝ) : ℝ := 1 - 2 * Φ

/-- Gordon optical metric `η + (1 - n⁻²) u⊗u` of a medium with 4-velocity `u`
(lower index), times the conformal factor `1 - 2Φ` (which light doesn't see). -/
noncomputable def gordon (u : V4) (Φ : ℝ) (μ ν : Fin 4) : ℝ :=
  (1 - 2 * Φ) * (η μ ν + (1 - ((n Φ) ^ 2)⁻¹) * (u μ * u ν))

/-- Linearized GR around a mass moving with 4-velocity `u`:
`h_{μν} = -2Φ (η_{μν} + 2 u_μ u_ν)`, i.e. trace-reversed `h̄ = -4Φ u⊗u`. -/
def hGR (u : V4) (Φ : ℝ) (μ ν : Fin 4) : ℝ := -2 * Φ * (η μ ν + 2 * (u μ * u ν))

theorem gordon_zero (u : V4) (μ ν : Fin 4) : gordon u 0 μ ν = η μ ν := by
  simp [gordon, n]

/-- **Linearized GR from a moving dielectric.** The first-order part of the
(rescaled) Gordon metric equals the linearized GR metric `hGR`, for any `u`. -/
theorem gordon_linearizes_to_GR (u : V4) (μ ν : Fin 4) :
    HasDerivAt (fun Φ => gordon u Φ μ ν) (hGR u 1 μ ν) 0 := by
  have h1 : HasDerivAt (fun Φ : ℝ => 1 - 2 * Φ) (-2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_sub 1
  have h2 : HasDerivAt (fun Φ : ℝ => (1 - 2 * Φ) ^ 2) (-4) 0 := by
    convert h1.pow 2 using 1; norm_num
  have h3 : HasDerivAt (fun Φ : ℝ => ((1 - 2 * Φ) ^ 2)⁻¹) 4 0 := by
    convert h2.inv (by norm_num) using 1; norm_num
  have h4 := h1.mul ((hasDerivAt_const (0 : ℝ) (η μ ν)).add
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h3).mul_const (u μ * u ν)))
  convert h4 using 1
  norm_num [hGR] <;> ring

/-- The gravitomagnetic part. For a source moving slowly with velocity `w`
(`u = (-1, w)` to first order), the `0i` component is `4 wᵢ` per unit `Φ`:
`g₀ᵢ = -4U wᵢ` with `U = -Φ`, GR's coefficient `k = 4`. -/
theorem gravitomagnetic_coefficient (w : Fin 3 → ℝ) (i : Fin 3) :
    hGR (Fin.cons (-1) w) 1 0 i.succ = 4 * w i := by
  simp [hGR, η, (Fin.succ_ne_zero i).symm]
  ring

/-- PPN `α₁` in terms of the gravitomagnetic coefficient `k` (γ = 1). -/
def alpha1 (k : ℝ) : ℝ := 2 * k - 8

theorem alpha1_vanishes : alpha1 4 = 0 := by norm_num [alpha1]

/-! ## Newtonian limit -/

/-- Static limit of `(c_g⁻² ∂ₜ² - ∇²) χ = κ δe` in Fourier space: with `ω = 0`
the counterflow potential obeys the Poisson equation `k² χ = κ δe`. -/
theorem newtonian_limit (cg k2 χ κ δe : ℝ)
    (h : (0 : ℝ) ^ 2 / cg ^ 2 * χ + k2 * χ = κ * δe) : k2 * χ = κ * δe := by
  simpa using h

end Gyron.LinearGR
