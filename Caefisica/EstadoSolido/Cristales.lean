module

public import Mathlib

/-!
# La red recíproca

Los vectores `b₁ = 2π (a₂ × a₃) / V`, y los otros dos por turnos, cumplen
`aᵢ · bⱼ = 2π δᵢⱼ`. Aquí `V = a₁ · (a₂ × a₃)` es el volumen de la celda.

Es la relación que define la red recíproca en las notas de Cristales.
-/

@[expose] public section

namespace EstadoSolido

open Matrix Real

/-- Los vectores se cuentan en `Fin 3`, donde `2 + 1 = 0`. Por eso `i + 1` e
`i + 2` recorren los otros dos vectores en orden cíclico. -/
def volumen (a : Fin 3 → Fin 3 → ℝ) : ℝ := a 0 ⬝ᵥ (a 1 ⨯₃ a 2)

/-- Los vectores primitivos de la red recíproca. -/
noncomputable def reciproca (a : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : Fin 3 → ℝ :=
  (2 * π / volumen a) • (a (i + 1) ⨯₃ a (i + 2))

theorem directa_por_reciproca {a : Fin 3 → Fin 3 → ℝ} (hV : volumen a ≠ 0)
    (i j : Fin 3) : a i ⬝ᵥ reciproca a j = if i = j then 2 * π else 0 := by
  have key : a i ⬝ᵥ (a (j + 1) ⨯₃ a (j + 2)) = if i = j then volumen a else 0 := by
    fin_cases i <;> fin_cases j <;>
      simp [volumen, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring
  rw [reciproca, dotProduct_smul, key]
  split_ifs
  · rw [smul_eq_mul, div_mul_cancel₀ _ hV]
  · simp

end EstadoSolido
