module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# The reciprocal lattice

The vectors `b₁ = 2π (a₂ × a₃) / V`, and the other two in cyclic order, satisfy
`aᵢ · bⱼ = 2π δᵢⱼ`. Here `V = a₁ · (a₂ × a₃)` is the volume of the cell, up to
its sign.
-/

@[expose] public section

namespace SolidState

open Matrix Real

/-- The signed volume of the primitive cell. -/
def cellVolume (a : Fin 3 → Fin 3 → ℝ) : ℝ := a 0 ⬝ᵥ (a 1 ⨯₃ a 2)

/-- The primitive vectors of the reciprocal lattice. In `Fin 3`, `2 + 1 = 0`, so
`i + 1` and `i + 2` are the other two vectors in cyclic order. -/
noncomputable def reciprocal (a : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  (2 * π / cellVolume a) • (a (i + 1) ⨯₃ a (i + 2))

/-- **The defining relation of the reciprocal lattice**, `aᵢ · bⱼ = 2π δᵢⱼ`. -/
theorem dotProduct_reciprocal {a : Fin 3 → Fin 3 → ℝ} (hV : cellVolume a ≠ 0)
    (i j : Fin 3) : a i ⬝ᵥ reciprocal a j = if i = j then 2 * π else 0 := by
  have key : a i ⬝ᵥ (a (j + 1) ⨯₃ a (j + 2)) = if i = j then cellVolume a else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [cellVolume, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [reciprocal, dotProduct_smul, key]
  split_ifs
  · rw [smul_eq_mul, div_mul_cancel₀ _ hV]
  · simp

end SolidState
