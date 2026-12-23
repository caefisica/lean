module

public import Mathlib

/-!
# La cadena de enlace fuerte

Un electrón vive en una cadena de átomos separados una distancia `a`. En cada
átomo tiene la energía `E₀`, y salta a los dos vecinos con amplitud `-B`. Las
ondas de Bloch son estados propios, con energía `E₀ - 2B cos(ka)`.

Es la versión en una dimensión de la ecuación (7) de las notas de Bandas de
energía. En tres dimensiones hay un coseno por cada eje.
-/

@[expose] public section

namespace EstadoSolido

open Complex

/-- La cadena: `E₀` es la energía del átomo, `B` la amplitud de salto y `a` la
distancia entre átomos. -/
structure Cadena where
  E₀ : ℝ
  B : ℝ
  a : ℝ

namespace Cadena

variable (c : Cadena)

/-- El hamiltoniano, sobre la amplitud `ψ n` de cada átomo `n`. -/
noncomputable def hamiltoniano (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  c.E₀ * ψ n - c.B * (ψ (n + 1) + ψ (n - 1))

/-- La onda de Bloch de número de onda `k`. -/
noncomputable def onda (k : ℝ) (n : ℤ) : ℂ := exp (k * c.a * n * I)

/-- La energía de la banda. -/
noncomputable def energia (k : ℝ) : ℝ := c.E₀ - 2 * c.B * Real.cos (k * c.a)

/-- Avanzar un átomo multiplica la onda por la fase `e^{ika}`. -/
theorem onda_siguiente (k : ℝ) (n : ℤ) :
    c.onda k (n + 1) = exp (k * c.a * I) * c.onda k n := by
  rw [onda, onda, ← exp_add]
  push_cast
  ring_nf

theorem onda_anterior (k : ℝ) (n : ℤ) :
    c.onda k (n - 1) = exp (-(k * c.a) * I) * c.onda k n := by
  rw [onda, onda, ← exp_add]
  push_cast
  ring_nf

/-- **La onda de Bloch es un estado propio** del hamiltoniano. -/
theorem hamiltoniano_onda (k : ℝ) (n : ℤ) :
    c.hamiltoniano (c.onda k) n = c.energia k * c.onda k n := by
  have h : exp (k * c.a * I) + exp (-(k * c.a) * I) = 2 * cos (k * c.a) :=
    (two_cos _).symm
  rw [hamiltoniano, onda_siguiente, onda_anterior, ← add_mul, h, energia]
  push_cast
  ring

/-- Dos valores de `k` separados por `2π/a` tienen la misma energía. Por eso
basta con la primera zona de Brillouin. -/
theorem energia_periodica (ha : c.a ≠ 0) (k : ℝ) :
    c.energia (k + 2 * Real.pi / c.a) = c.energia k := by
  rw [energia, energia, add_mul, div_mul_cancel₀ _ ha, Real.cos_add_two_pi]

/-- La banda va de `E₀ - 2B` a `E₀ + 2B`: su ancho es `4B`. -/
theorem energia_en_la_banda (hB : 0 ≤ c.B) (k : ℝ) :
    c.energia k ∈ Set.Icc (c.E₀ - 2 * c.B) (c.E₀ + 2 * c.B) := by
  constructor <;> rw [energia] <;>
    nlinarith [Real.neg_one_le_cos (k * c.a), Real.cos_le_one (k * c.a)]

theorem energia_minima : c.energia 0 = c.E₀ - 2 * c.B := by
  simp [energia]

theorem energia_maxima (ha : c.a ≠ 0) :
    c.energia (Real.pi / c.a) = c.E₀ + 2 * c.B := by
  rw [energia, div_mul_cancel₀ _ ha, Real.cos_pi]
  ring

end Cadena

end EstadoSolido
