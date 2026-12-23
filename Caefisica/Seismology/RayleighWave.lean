module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The speed of the Rayleigh wave

A P wave and an SV wave that fade with depth, of amplitudes `A` and `B`, leave the
surface free of traction only if their speed `c` satisfies Rayleigh's equation. In
a Poisson solid, where `α² = 3β²`, that equation has a single solution slower than
the S wave, `c = √(2 - 2/√3) β`, about `0.919 β`.

1. The two conditions of the free surface have a solution other than zero exactly
   when Rayleigh's equation holds.
2. In a Poisson solid, the square of that equation factors, with `ξ = c² / β²`.
3. Only one of its roots lies between `0` and `1`.
-/

@[expose] public section

namespace Seismology

open Complex in
/-- **Rayleigh's equation**: the two conditions of the free surface have a solution
other than zero exactly when `(1 + s²)² = 4 q s`. -/
theorem free_surface_iff (q s : ℝ) :
    (∃ A B : ℂ, (A, B) ≠ 0 ∧ 2 * I * q * A - (1 + s ^ 2) * B = 0 ∧
      (1 + s ^ 2) * A + 2 * I * s * B = 0) ↔ (1 + s ^ 2) ^ 2 = 4 * q * s := by
  have hs : (1 + s ^ 2 : ℂ) ≠ 0 := by
    have : (1 + s ^ 2 : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  constructor
  · rintro ⟨A, B, hne, h₁, h₂⟩
    have hA : A ≠ 0 := by
      rintro rfl
      have : B = 0 := by simpa [hs] using h₁
      exact hne (by simp [this])
    have : ((1 + s ^ 2) ^ 2 : ℂ) = 4 * q * s := mul_right_cancel₀ hA (by
      linear_combination (1 + s ^ 2 : ℂ) * h₂ + 2 * I * s * h₁ - 4 * q * s * A * I_sq)
    exact_mod_cast this
  · intro h
    have h' : ((1 + s ^ 2) ^ 2 : ℂ) = 4 * q * s := by exact_mod_cast h
    refine ⟨1 + s ^ 2, 2 * I * q, fun h0 => hs (congrArg Prod.fst h0), by ring, ?_⟩
    linear_combination h' + 4 * q * s * I_sq

open Real

/-- Squaring Rayleigh's equation for a Poisson solid leaves a cubic in
`ξ = c² / β²`, with roots `4` and `2 ± 2/√3`. -/
theorem rayleigh_cubic (ξ : ℝ) :
    (2 - ξ) ^ 4 - 16 * (1 - ξ / 3) * (1 - ξ) =
      ξ * (ξ - 4) * (ξ - (2 - 2 / √3)) * (ξ - (2 + 2 / √3)) := by
  have h3 : (2 / √3) ^ 2 = 4 / 3 := by
    rw [div_pow, sq_sqrt (by norm_num)]
    norm_num
  linear_combination ξ * (ξ - 4) * h3

/-- **A single root is slower than the S wave.** -/
theorem rayleigh_poisson_iff {ξ : ℝ} (h0 : 0 < ξ) (h1 : ξ < 1) :
    (2 - ξ) ^ 2 = 4 * √(1 - ξ / 3) * √(1 - ξ) ↔ ξ = 2 - 2 / √3 := by
  have hsq : (4 * √(1 - ξ / 3) * √(1 - ξ)) ^ 2 = 16 * (1 - ξ / 3) * (1 - ξ) := by
    rw [mul_pow, mul_pow, sq_sqrt (by linarith), sq_sqrt (by linarith)]
    norm_num
  have hpos : 0 < 2 / √3 := by positivity
  rw [← sq_eq_sq₀ (by positivity) (by positivity), hsq, ← pow_mul, ← sub_eq_zero,
    rayleigh_cubic, mul_eq_zero, or_iff_left (by linarith), mul_eq_zero,
    or_iff_right (mul_ne_zero h0.ne' (by linarith)), sub_eq_zero]

/-- **The Rayleigh wave of a Poisson solid** travels at `√(2 - 2/√3) β`. -/
theorem rayleigh_speed {α β c : ℝ} (hβ : 0 < β) (hα : α ^ 2 = 3 * β ^ 2) (hc : 0 < c)
    (hcβ : c < β) :
    (2 - c ^ 2 / β ^ 2) ^ 2 = 4 * √(1 - c ^ 2 / α ^ 2) * √(1 - c ^ 2 / β ^ 2) ↔
      c = √(2 - 2 / √3) * β := by
  have hξ : c ^ 2 / α ^ 2 = c ^ 2 / β ^ 2 / 3 := by
    rw [hα, div_div, mul_comm]
  have hlt : c ^ 2 / β ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    gcongr
  have hroot : 0 ≤ 2 - 2 / √3 := by
    have : 1 ≤ √3 := one_le_sqrt.mpr (by norm_num)
    have : 2 / √3 ≤ 2 := div_le_self (by norm_num) this
    linarith
  rw [hξ, rayleigh_poisson_iff (by positivity) hlt, ← div_eq_iff hβ.ne',
    eq_comm (a := c / β), sqrt_eq_iff_eq_sq hroot (by positivity), div_pow, eq_comm]

end Seismology
