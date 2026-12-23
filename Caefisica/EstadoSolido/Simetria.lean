module

public import Mathlib

/-!
# Los ejes de giro de un cristal

Un giro que deja igual una red lleva cada vector primitivo a otro vector de la
red. Escrito en la base de los vectores primitivos, es una matriz de enteros.
Aquí se demuestra que entonces `cos φ` solo puede valer `0`, `±1/2` o `±1`.

Es la ecuación (1) de las notas de Simetría.
-/

@[expose] public section

namespace EstadoSolido

open Matrix Real

/-- El giro de ángulo `φ` alrededor del eje `z`, en ejes ortogonales. -/
noncomputable def giro (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos φ, -sin φ, 0; sin φ, cos φ, 0; 0, 0, 1]

theorem traza_giro (φ : ℝ) : (giro φ).trace = 1 + 2 * cos φ := by
  simp [giro, Matrix.trace_fin_three]
  ring

/-- `A` tiene por columnas los vectores primitivos. `M` es el giro en esa base:
la igualdad `giro φ * A = A * M` dice que cada vector primitivo va a una
combinación entera de los tres. -/
theorem traza_entera {φ : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hA : IsUnit A.det)
    (h : giro φ * A = A * M.map (Int.cast : ℤ → ℝ)) :
    1 + 2 * cos φ = (M.trace : ℝ) := by
  have hM : (M.map (Int.cast : ℤ → ℝ)).trace = (M.trace : ℝ) := by
    simp [Matrix.trace]
  rw [← traza_giro, ← hM]
  calc (giro φ).trace = (giro φ * A * A⁻¹).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = (A⁻¹ * (A * M.map (Int.cast : ℤ → ℝ))).trace := by
        rw [h, Matrix.trace_mul_comm]
    _ = (M.map (Int.cast : ℤ → ℝ)).trace := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- **Restricción cristalográfica.** Un giro que conserva una red solo puede ser
de 60°, 90°, 120°, 180° o 360°. -/
theorem restriccion_cristalografica {φ : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hA : IsUnit A.det)
    (h : giro φ * A = A * M.map (Int.cast : ℤ → ℝ)) :
    cos φ = -1 ∨ cos φ = -1 / 2 ∨ cos φ = 0 ∨ cos φ = 1 / 2 ∨ cos φ = 1 := by
  have ht := traza_entera hA h
  have h₁ : (-1 : ℤ) ≤ M.trace := by
    have : (-1 : ℝ) ≤ M.trace := by linarith [neg_one_le_cos φ]
    exact_mod_cast this
  have h₂ : M.trace ≤ (3 : ℤ) := by
    have : (M.trace : ℝ) ≤ 3 := by linarith [cos_le_one φ]
    exact_mod_cast this
  generalize M.trace = t at ht h₁ h₂
  interval_cases t <;> norm_num at ht
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

/-- Ninguna red tiene un eje de orden 5. -/
theorem sin_eje_de_orden_cinco {A : Matrix (Fin 3) (Fin 3) ℝ}
    {M : Matrix (Fin 3) (Fin 3) ℤ} (hA : IsUnit A.det) :
    giro (2 * (π / 5)) * A ≠ A * M.map (Int.cast : ℤ → ℝ) := by
  intro h
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg 5
  have hc : cos (2 * (π / 5)) = (√5 - 1) / 4 := by
    rw [cos_two_mul, cos_pi_div_five]
    nlinarith
  rcases restriccion_cristalografica hA h with h | h | h | h | h <;>
    rw [hc] at h <;> nlinarith

end EstadoSolido
