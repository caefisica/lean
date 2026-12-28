module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination

/-!
# Measuring a spin 1/2 along any axis

The spin along a unit vector `n` is `(ħ/2) n · σ`, with the Pauli matrices `σ`.
Its square is `(ħ/2)²`, so a measurement gives only `ħ/2` or `-ħ/2`. A spin that
points up along `z` gives `ħ/2` along an axis tilted by `θ` with probability
`cos² (θ/2)`.
-/

@[expose] public section

namespace QuantumMechanics

open Complex Matrix

/-- `n · σ`, the spin along `n` in units of `ħ/2`. -/
noncomputable def pauli (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(n 2 : ℂ), n 0 - n 1 * I; n 0 + n 1 * I, -n 2]

/-- `(n · σ)² = |n|²`. -/
theorem pauli_mul_self (n : Fin 3 → ℝ) :
    pauli n * pauli n = ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 : ℝ) : ℂ) • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | ring1 | linear_combination (-(n 1 : ℂ) ^ 2) * I_sq

/-- **Only two results are possible.** The spin along a unit vector has no
eigenvalues but `1` and `-1`, in units of `ħ/2`. -/
theorem eigenvalue_pauli {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {s : ℂ}
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (h : pauli n *ᵥ v = s • v) : s = 1 ∨ s = -1 := by
  have htwice : pauli n *ᵥ (pauli n *ᵥ v) = v := by
    rw [mulVec_mulVec, pauli_mul_self, hn, ofReal_one, one_smul, one_mulVec]
  rw [h, mulVec_smul, h, smul_smul] at htwice
  have hzero : (s * s - 1) • v = 0 := by rw [sub_smul, one_smul, htwice, sub_self]
  exact mul_self_eq_one_iff.mp (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hv))

/-- The direction with polar angle `θ` and azimuth `φ`. -/
noncomputable def direction (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

/-- The state that points up along `direction θ φ`. -/
noncomputable def spinUp (θ φ : ℝ) : Fin 2 → ℂ :=
  ![cos (θ / 2), exp (φ * I) * sin (θ / 2)]

/-- `spinUp θ φ` has the value `ħ/2` along its own direction. -/
theorem pauli_mulVec_spinUp (θ φ : ℝ) :
    pauli (direction θ φ) *ᵥ spinUp θ φ = spinUp θ φ := by
  have hs : sin (θ : ℂ) = 2 * sin (θ / 2) * cos (θ / 2) := by
    rw [← sin_two_mul, mul_div_cancel₀ _ two_ne_zero]
  have hc : cos (θ : ℂ) = cos (θ / 2) ^ 2 - sin (θ / 2) ^ 2 := by
    rw [← cos_two_mul', mul_div_cancel₀ _ two_ne_zero]
  have hθ := sin_sq_add_cos_sq (θ / 2 : ℂ)
  have hφ := sin_sq_add_cos_sq (φ : ℂ)
  ext i
  fin_cases i
  · simp [pauli, direction, spinUp, mulVec, dotProduct, Fin.sum_univ_two, exp_mul_I, hs, hc]
    linear_combination cos (θ / 2 : ℂ) * hθ + 2 * sin (θ / 2 : ℂ) ^ 2 * cos (θ / 2 : ℂ) * hφ
      - 2 * sin (θ / 2 : ℂ) ^ 2 * cos (θ / 2 : ℂ) * sin (φ : ℂ) ^ 2 * I_sq
  · simp [pauli, direction, spinUp, mulVec, dotProduct, Fin.sum_univ_two, exp_mul_I, hs, hc]
    linear_combination sin (θ / 2 : ℂ) * (cos (φ : ℂ) + sin (φ : ℂ) * I) * hθ

/-- **A tilted axis.** A spin up along `z` gives `ħ/2` along an axis at an angle
`θ` with probability `cos² (θ/2)`. -/
theorem probability_spinUp (θ φ : ℝ) :
    ‖star (spinUp θ φ) ⬝ᵥ spinUp 0 0‖ ^ 2 = Real.cos (θ / 2) ^ 2 := by
  have h : star (spinUp θ φ) ⬝ᵥ spinUp 0 0 = (Real.cos (θ / 2) : ℝ) := by
    simp [spinUp, dotProduct, Fin.sum_univ_two, ← cos_conj, conj_ofNat]
  rw [h, norm_real, Real.norm_eq_abs, sq_abs]

end QuantumMechanics
