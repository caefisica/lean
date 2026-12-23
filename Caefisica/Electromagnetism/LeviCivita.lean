module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Levi-Civita tensor

* A product of two of these tensors is a determinant of Kronecker deltas.
* Summing over a shared index leaves `δ i p * δ j q - δ i q * δ j p`.
* The tensor gives the components of the cross product, and from them
  `A × (B × C) = B (A · C) - C (A · B)`.
-/

@[expose] public section

namespace Electromagnetism

open Matrix

/-- The Levi-Civita tensor: `1` for the cyclic permutations of the three axes, `-1`
for the others and `0` if an index repeats. -/
def leviCivita (i j k : Fin 3) : ℤ :=
  if (i, j, k) ∈ [(0, 1, 2), (1, 2, 0), (2, 0, 1)] then 1
  else if (i, j, k) ∈ [(0, 2, 1), (2, 1, 0), (1, 0, 2)] then -1
  else 0

/-- The Kronecker delta. -/
def delta (i j : Fin 3) : ℤ := if i = j then 1 else 0

/-- The formula of the tensor, `(i - j) (j - k) (k - i) / 2`. -/
theorem two_mul_leviCivita (i j k : Fin 3) :
    2 * leviCivita i j k = ((i : ℤ) - j) * ((j : ℤ) - k) * ((k : ℤ) - i) := by
  decide +revert

/-- **A product of two tensors is a determinant of deltas.** -/
theorem leviCivita_mul_leviCivita (i j k p q r : Fin 3) :
    leviCivita i j k * leviCivita p q r =
      !![delta i p, delta i q, delta i r;
         delta j p, delta j q, delta j r;
         delta k p, delta k q, delta k r].det := by
  rw [det_fin_three]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
  decide +revert

/-- **Contraction of one index.** -/
theorem sum_leviCivita_mul_leviCivita (i j p q : Fin 3) :
    ∑ k, leviCivita i j k * leviCivita p q k =
      delta i p * delta j q - delta i q * delta j p := by
  decide +revert

/-- **The components of the cross product.** -/
theorem crossProduct_apply (A B : Fin 3 → ℝ) (i : Fin 3) :
    (A ⨯₃ B) i = ∑ j, ∑ k, leviCivita i j k * A j * B k := by
  fin_cases i <;> simp [cross_apply, Fin.sum_univ_three, leviCivita] <;> ring

/-- **The triple cross product.** -/
theorem crossProduct_crossProduct (A B C : Fin 3 → ℝ) :
    A ⨯₃ (B ⨯₃ C) = (A ⬝ᵥ C) • B - (A ⬝ᵥ B) • C := by
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

end Electromagnetism
