import Mathlib

/-!
# Vacuum Maxwell equations from the linearized cold gyron fluid

Source: `operational-equations.md` (§3, §6, §8). Linearize the cold choral gyron
fluid about the isotropic vacuum and keep the `ℓ = 1` spin moments: the spin
density `S` and the spin flux `W_ij = ⟨v_i s_j⟩`. For plane waves
`∝ exp(i(k·x - ωt))` (common factor `i` removed) the hierarchy is

  `ω S = k·W`,        `ω W = c² k ⊗ P_T S`,

with `c² = n J₀ ⟨s²⟩ / 3m` and `P_T` the transverse projector of the choral spin
coupling.

## Assumptions (hypotheses here, derived on paper)
* the mean-field, cold, single-stream equations of `operational-equations.md`;
* linearization about the isotropic vacuum;
* the `ℓ = 1` truncation with isotropic `ℓ = 2` closure, `⟨ŝᵢŝⱼ⟩ = δᵢⱼ/3`
  (exact for linear waves); `c` is defined to absorb it.

## Results
* `mode`: `ω² S = c² k² P_T S`.
* `longitudinal_no_restoring`: a spin wave with `S ∥ k` doesn't oscillate.
* `transverse_dispersion`: a transverse spin wave has `ω² = c² k²`.
* `maxwell`: under the dictionary `B = S / I₂`, `E = -(ε : W) / I₂`, a transverse
  spin wave satisfies all four source-free Maxwell equations.
-/

open Matrix

namespace Gyron.Maxwell

abbrev V3 := Fin 3 → ℝ
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Transverse projector in Fourier space: `P_T S = S - (k·S)/(k·k) k`. -/
noncomputable def PT (k S : V3) : V3 := S - ((k ⬝ᵥ S) / (k ⬝ᵥ k)) • k

/-- Outer product `(k ⊗ v)ᵢⱼ = kᵢ vⱼ`. -/
def outer (k v : V3) : M3 := fun i j => k i * v j

/-- Levi-Civita contraction `(ε : W)ₖ = εₖᵢⱼ Wᵢⱼ` (antisymmetric part of `W`). -/
def epsContract (W : M3) : V3 := ![W 1 2 - W 2 1, W 2 0 - W 0 2, W 0 1 - W 1 0]

/-- Tensor divergence in Fourier space, `(k·W)ⱼ = kᵢ Wᵢⱼ`. -/
def kdot (k : V3) (W : M3) : V3 := fun j => ∑ i, k i * W i j

section lemmas
variable (k S v : V3) (W : M3) (a : ℝ)

theorem PT_self (hk : k ⬝ᵥ k ≠ 0) : PT k k = 0 := by
  rw [PT, div_self hk, one_smul, sub_self]

theorem dot_PT (hk : k ⬝ᵥ k ≠ 0) : k ⬝ᵥ PT k S = 0 := by
  simp only [PT, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [div_mul_cancel₀ _ hk, sub_self]

theorem PT_of_transverse (h : k ⬝ᵥ S = 0) : PT k S = S := by
  simp [PT, h]

theorem epsContract_outer : epsContract (outer k v) = k ×₃ v := by
  ext i; fin_cases i <;> simp [epsContract, outer, cross_apply]

theorem epsContract_smul : epsContract (a • W) = a • epsContract W := by
  ext i; fin_cases i <;> simp [epsContract] <;> ring

theorem kdot_outer : kdot k (outer k v) = (k ⬝ᵥ k) • v := by
  ext j; simp [kdot, outer, dotProduct, Fin.sum_univ_three] <;> ring

theorem kdot_smul : kdot k (a • W) = a • kdot k W := by
  ext j; simp [kdot, Fin.sum_univ_three] <;> ring

theorem cross_cross_self : k ×₃ (k ×₃ S) = (k ⬝ᵥ S) • k - (k ⬝ᵥ k) • S := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

theorem dot_cross_self : k ⬝ᵥ (k ×₃ S) = 0 := by
  simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

end lemmas

/-- A plane-wave solution of the linearized `ℓ = 1` hierarchy:
`∂ₜSⱼ = -∂ᵢWᵢⱼ` and `∂ₜWᵢⱼ = -c² ∂ᵢ(P_T S)ⱼ`, in Fourier amplitudes. -/
structure SpinWave (c : ℝ) where
  k : V3
  ω : ℝ
  S : V3
  W : M3
  spin_eq : ω • S = kdot k W
  flux_eq : ω • W = c ^ 2 • outer k (PT k S)

variable {c : ℝ}

/-- The mode equation `ω² S = c² k² P_T S`. -/
theorem mode (w : SpinWave c) :
    w.ω ^ 2 • w.S = (c ^ 2 * (w.k ⬝ᵥ w.k)) • PT w.k w.S := by
  calc w.ω ^ 2 • w.S = w.ω • (w.ω • w.S) := by rw [smul_smul, sq]
    _ = w.ω • kdot w.k w.W := by rw [w.spin_eq]
    _ = kdot w.k (w.ω • w.W) := by rw [kdot_smul]
    _ = kdot w.k (c ^ 2 • outer w.k (PT w.k w.S)) := by rw [w.flux_eq]
    _ = (c ^ 2 * (w.k ⬝ᵥ w.k)) • PT w.k w.S := by rw [kdot_smul, kdot_outer, smul_smul]

/-- Longitudinal spin waves (`P_T S = 0`) have no restoring force: `ω = 0`. -/
theorem longitudinal_no_restoring (w : SpinWave c) (hL : PT w.k w.S = 0) :
    w.ω = 0 ∨ w.S = 0 := by
  have h := mode w
  rw [hL, smul_zero] at h
  rcases smul_eq_zero.mp h with h | h
  · exact Or.inl (pow_eq_zero_iff two_ne_zero |>.mp h)
  · exact Or.inr h

/-- Transverse spin waves propagate at `c`: `ω² = c² k²`. -/
theorem transverse_dispersion (w : SpinWave c) (hT : w.k ⬝ᵥ w.S = 0) (hS : w.S ≠ 0) :
    w.ω ^ 2 = c ^ 2 * (w.k ⬝ᵥ w.k) := by
  have h := mode w
  rw [PT_of_transverse w.k w.S hT] at h
  exact smul_left_injective ℝ hS h

/-- Dictionary: magnetic field = transverse spin density / I₂. -/
noncomputable def B (I₂ : ℝ) (w : SpinWave c) : V3 := I₂⁻¹ • w.S

/-- Dictionary: electric field = minus the antisymmetric spin flux / I₂. -/
noncomputable def E (I₂ : ℝ) (w : SpinWave c) : V3 := -(I₂⁻¹ • epsContract w.W)

/-- **Maxwell from gyrons.** Every transverse spin wave of the linearized cold gyron
fluid satisfies the source-free Maxwell equations in Fourier form
(`∇· → ik`, `∂ₜ → -iω`):
`k·B = 0`, `k·E = 0`, `k × E = ω B` (Faraday), `k × B = -(ω/c²) E` (Ampère–Maxwell). -/
theorem maxwell (w : SpinWave c) (I₂ : ℝ) (hc : c ≠ 0) (hI : I₂ ≠ 0)
    (hω : w.ω ≠ 0) (hT : w.k ⬝ᵥ w.S = 0) :
    w.k ⬝ᵥ B I₂ w = 0 ∧ w.k ⬝ᵥ E I₂ w = 0 ∧
    w.k ×₃ E I₂ w = w.ω • B I₂ w ∧
    w.k ×₃ B I₂ w = -(w.ω / c ^ 2) • E I₂ w := by
  -- the spin flux of a transverse wave is c²/ω · k ⊗ S
  have hW : epsContract w.W = (c ^ 2 / w.ω) • (w.k ×₃ w.S) := by
    have h := congrArg epsContract w.flux_eq
    rw [epsContract_smul, epsContract_smul, PT_of_transverse w.k w.S hT,
      epsContract_outer] at h
    rw [div_eq_inv_mul, MulAction.mul_smul, ← h, smul_smul, inv_mul_cancel₀ hω, one_smul]
  have hm := mode w
  rw [PT_of_transverse w.k w.S hT] at hm
  have key : (c ^ 2 * (w.k ⬝ᵥ w.k) / w.ω) • w.S = w.ω • w.S := by
    rw [div_eq_inv_mul, MulAction.mul_smul, ← hm, smul_smul, sq, ← mul_assoc,
      inv_mul_cancel₀ hω, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [B, dotProduct_smul, hT]
  · simp [E, hW, dotProduct_neg, dotProduct_smul, dot_cross_self]
  · have h1 : w.k ×₃ E I₂ w = I₂⁻¹ • ((c ^ 2 * (w.k ⬝ᵥ w.k) / w.ω) • w.S) := by
      simp only [E, hW, _root_.map_neg, _root_.map_smul, cross_cross_self, hT, zero_smul, zero_sub,
        smul_neg, neg_neg, smul_smul]
      congr 1; ring
    rw [h1, key, B, smul_comm]
  · have hA : -(w.ω / c ^ 2) • E I₂ w = I₂⁻¹ • (w.k ×₃ w.S) := by
      rw [E, hW, smul_neg, neg_smul, neg_neg, smul_smul, smul_smul]
      congr 1
      first | (field_simp; done) | (field_simp; ring)
    rw [hA, B, _root_.map_smul]

end Gyron.Maxwell
