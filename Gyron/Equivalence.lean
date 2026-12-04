import Mathlib

/-!
# The equivalence principle: three masses, one ladder

* **Inertial mass** comes from the brackets: `{Xᵢ, Pⱼ} = δᵢⱼ`, `P = M Ẋ`.
* **Passive gravitational mass** is the response to the counterflow push, `F ∝ E`.
* **Active gravitational mass** is the conversion rate sourcing the counterflow,
  `∝ δe` (rest energy per proper time; condition 2 of `preferred-frame-gravity.md`).

## The ladder
1. `com_newton`, `universal_free_fall_constituents`: for `N` gyrons with
   pairwise equal-and-opposite internal forces (`Brackets.third_law`), the centre
   of mass obeys `M Ẍ = Σ Fᵉˣᵗ`. If the push on each constituent is proportional
   to its mass, every composite falls with the same acceleration, whatever its
   internal state. This is the weak equivalence principle for constituents.
   Microscopic mass is a count here, so binding energy carries no inertia yet.
2. `inertia_of_energy`, `einstein_equivalence`: solitons are waves with
   `ω² = c²k² + μ²`. Then `ħk = (ħω/c²) v_g` exactly, so inertial mass is
   `E/c²` for every form of internal energy, binding included. With the push `∝ E`,
   free fall is universal for all non-gravitational energy.
3. `strong_equivalence_iff`: the strong principle needs gravitational
   self-energy `Ω` to enter inertia and push equally. With a Nordtvedt parameter
   `η` (passive energy `E + ηΩ`), free fall is universal iff `ηΩ = 0`.
   `η = 0` is the named hypothesis the model must deliver (bound `|η| ≲ 10⁻⁴`
   from lunar laser ranging).
-/

open Finset

namespace Gyron.Equivalence

abbrev V3 := Fin 3 → ℝ

/-! ## Step 1: composites of gyrons -/

variable {N : ℕ} (m : Fin N → ℝ) (a : Fin N → V3) (f : Fin N → Fin N → V3)
  (Fext : Fin N → V3)

/-- Internal forces that come in equal-and-opposite pairs sum to zero. -/
theorem internal_cancel (antisym : ∀ i j, f i j = -f j i) :
    (∑ i, ∑ j, f i j) = 0 := by
  have h1 : (∑ i, ∑ j, f i j) = -(∑ i, ∑ j, f i j) := by
    calc (∑ i, ∑ j, f i j) = ∑ j, ∑ i, f i j := Finset.sum_comm
      _ = ∑ j, ∑ i, -f j i :=
          Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => antisym i j))
      _ = -(∑ j, ∑ i, f j i) := by simp [Finset.sum_neg_distrib]
  ext k
  have := congrFun h1 k
  simp only [Pi.neg_apply] at this
  simp only [Pi.zero_apply]
  linarith

/-- **Centre-of-mass Newton.** If each gyron obeys `mᵢ aᵢ = Σⱼ fᵢⱼ + Fᵢᵉˣᵗ`
(from the brackets, `Brackets.newton`) with `fᵢⱼ = -fⱼᵢ` (`Brackets.third_law`),
then `Σ mᵢ aᵢ = Σ Fᵢᵉˣᵗ`. -/
theorem com_newton (newton : ∀ i, m i • a i = (∑ j, f i j) + Fext i)
    (antisym : ∀ i j, f i j = -f j i) :
    (∑ i, m i • a i) = ∑ i, Fext i := by
  rw [Finset.sum_congr rfl (fun i _ => newton i), Finset.sum_add_distrib,
    internal_cancel f antisym, zero_add]

/-- **Universality of free fall for constituents.** If the external push on each
gyron is `mᵢ g`, the centre of mass accelerates at `g` for every composition and
every internal state. -/
theorem universal_free_fall_constituents (g : V3)
    (newton : ∀ i, m i • a i = (∑ j, f i j) + Fext i)
    (antisym : ∀ i j, f i j = -f j i) (hext : ∀ i, Fext i = m i • g)
    (hM : (∑ i, m i) ≠ 0) :
    (∑ i, m i)⁻¹ • (∑ i, m i • a i) = g := by
  rw [com_newton m a f Fext newton antisym, Finset.sum_congr rfl (fun i _ => hext i),
    ← Finset.sum_smul, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-! ## Step 2: the inertia of energy -/

/-- Soliton dispersion `ω(k) = √(c²k² + μ²)` (`μ`: rest frequency). -/
noncomputable def omega (c μ k : ℝ) : ℝ := Real.sqrt (c ^ 2 * k ^ 2 + μ ^ 2)

/-- **Inertia of energy.** The group velocity is `v_g = c²k/ω`, and the packet
momentum `p = ħk` equals `(E/c²) v_g` with `E = ħω`, exactly. -/
theorem inertia_of_energy (c μ hb k : ℝ) (hc : c ≠ 0) (hpos : 0 < c ^ 2 * k ^ 2 + μ ^ 2) :
    HasDerivAt (omega c μ) (c ^ 2 * k / omega c μ k) k ∧
      hb * k = (hb * omega c μ k / c ^ 2) * (c ^ 2 * k / omega c μ k) := by
  have hω : omega c μ k ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  constructor
  · have hf : HasDerivAt (fun k => c ^ 2 * k ^ 2 + μ ^ 2) (c ^ 2 * (2 * k)) k := by
      convert ((hasDerivAt_pow 2 k).const_mul (c ^ 2)).add_const (μ ^ 2) using 1
      norm_num
    convert hf.sqrt hpos.ne' using 1
    unfold omega at hω ⊢
    field_simp
    ring
  · field_simp
    ring

/-- **Einstein's equivalence principle (non-gravitational energy).** A body of
total energy `E` (rest, kinetic, binding — any split) has inertia `E/c²` and feels
the push `Λ E g`. Its acceleration `Λ c² g` is independent of `E` and of how `E`
is made up. -/
theorem einstein_equivalence (E Λ c g acc : ℝ) (hE : E ≠ 0) (hc : c ≠ 0)
    (eom : (E / c ^ 2) * acc = Λ * E * g) : acc = Λ * c ^ 2 * g := by
  field_simp at eom
  have : E * (acc - Λ * c ^ 2 * g) = 0 := by linear_combination eom
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hE
  · linarith

/-- Composite form: energies `Eᵢ` of the parts plus binding energy `B` all
contribute to inertia and push alike, so the composite falls at `Λ c² g`. -/
theorem einstein_equivalence_composite {n : ℕ} (E : Fin n → ℝ) (B Λ c g acc : ℝ)
    (hE : (∑ i, E i) + B ≠ 0) (hc : c ≠ 0)
    (eom : (((∑ i, E i) + B) / c ^ 2) * acc = Λ * ((∑ i, E i) + B) * g) :
    acc = Λ * c ^ 2 * g :=
  einstein_equivalence _ Λ c g acc hE hc eom

/-! ## Step 3: the strong principle -/

/-- **Strong equivalence ⇔ Nordtvedt condition.** Let `E` include gravitational
self-energy `Ω` in its inertia, while the push acts on `E + ηΩ`. Then the body
falls at the universal rate `Λ c² g` iff `η Ω = 0` (given `Λ g ≠ 0`). -/
theorem strong_equivalence_iff (E Ω η Λ c g acc : ℝ) (hE : E ≠ 0) (hc : c ≠ 0)
    (hΛg : Λ * g ≠ 0) (eom : (E / c ^ 2) * acc = Λ * (E + η * Ω) * g) :
    acc = Λ * c ^ 2 * g ↔ η * Ω = 0 := by
  have hacc : acc = Λ * c ^ 2 * g * (E + η * Ω) / E := by
    field_simp
    field_simp at eom
    linear_combination eom
  rw [hacc]
  constructor
  · intro h
    have h2 : Λ * c ^ 2 * g * (η * Ω) = 0 := by
      rw [div_eq_iff hE] at h
      linear_combination h
    have hcg : Λ * c ^ 2 * g ≠ 0 := by
      have : Λ * c ^ 2 * g = (Λ * g) * c ^ 2 := by ring
      rw [this]; exact mul_ne_zero hΛg (pow_ne_zero 2 hc)
    exact (mul_eq_zero.mp h2).resolve_left hcg
  · intro h
    rw [h, add_zero]
    field_simp

end Gyron.Equivalence
