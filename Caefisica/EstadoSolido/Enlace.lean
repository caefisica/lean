module

public import Mathlib

/-!
# El potencial de Lennard-Jones

Para dos átomos, `u(R) = 4ε[(σ/R)¹² - (σ/R)⁶]`. La energía nunca baja de `-ε`, y
llega a ese valor solo cuando `(R/σ)⁶ = 2`, es decir, en `R = 2^{1/6} σ`.

Es la ecuación (10) de las notas de Enlace químico.
-/

@[expose] public section

namespace EstadoSolido

/-- El potencial de Lennard-Jones. -/
noncomputable def lennardJones (ε σ R : ℝ) : ℝ :=
  4 * ε * ((σ / R) ^ 12 - (σ / R) ^ 6)

/-- La energía sobre el fondo del pozo es un cuadrado perfecto. -/
theorem lennardJones_eq (ε σ R : ℝ) :
    lennardJones ε σ R = -ε + ε * (2 * (σ / R) ^ 6 - 1) ^ 2 := by
  rw [lennardJones]
  ring

/-- El pozo tiene profundidad `ε`. -/
theorem lennardJones_ge {ε : ℝ} (hε : 0 ≤ ε) (σ R : ℝ) :
    -ε ≤ lennardJones ε σ R := by
  rw [lennardJones_eq]
  nlinarith [mul_nonneg hε (sq_nonneg (2 * (σ / R) ^ 6 - 1))]

/-- **El mínimo está en `R = 2^{1/6} σ`**, y en ninguna otra distancia. -/
theorem lennardJones_eq_neg_iff {ε σ R : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hR : 0 < R) :
    lennardJones ε σ R = -ε ↔ R = 2 ^ (1 / 6 : ℝ) * σ := by
  have h2 : ((2 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2pos : (0 : ℝ) < 2 ^ (1 / 6 : ℝ) := by positivity
  have h6 : lennardJones ε σ R = -ε ↔ R ^ 6 = 2 * σ ^ 6 := by
    have hR6 : R ^ 6 ≠ 0 := by positivity
    rw [lennardJones_eq, add_eq_left, mul_eq_zero, or_iff_right hε.ne',
      sq_eq_zero_iff, sub_eq_zero, div_pow, ← mul_div_assoc, div_eq_one_iff_eq hR6]
    exact eq_comm
  rw [h6, ← pow_left_inj₀ hR.le (by positivity) (by norm_num : (6 : ℕ) ≠ 0),
    mul_pow, h2]

end EstadoSolido
