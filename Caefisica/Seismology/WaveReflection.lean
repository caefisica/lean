module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Reflection and transmission of a wave

A wave of amplitude `A` reaches the contact between two media of impedances `Z₁`
and `Z₂`. The reflected and transmitted amplitudes, `B` and `C`, follow from the
continuity of the displacement and of the force. The energy that arrives is the
energy that leaves.

The same equations hold for a string, with `Z = ρ v`, and for an SH wave, with
`Z = ρ β cos j`. Beyond the critical angle the second impedance is imaginary, and
all the energy is reflected.
-/

@[expose] public section

namespace Seismology

variable {K : Type*} [Field K]

/-- The reflection coefficient. -/
def reflection (Z₁ Z₂ : K) : K := (Z₁ - Z₂) / (Z₁ + Z₂)

/-- The transmission coefficient. -/
def transmission (Z₁ Z₂ : K) : K := 2 * Z₁ / (Z₁ + Z₂)

variable {Z₁ Z₂ : K}

/-- **The two continuity conditions determine both amplitudes.** -/
theorem continuity_iff (hZ : Z₁ + Z₂ ≠ 0) (A B C : K) :
    A + B = C ∧ Z₁ * (A - B) = Z₂ * C ↔
      B = reflection Z₁ Z₂ * A ∧ C = transmission Z₁ Z₂ * A := by
  rw [reflection, transmission, div_mul_eq_mul_div, div_mul_eq_mul_div,
    eq_div_iff hZ, eq_div_iff hZ]
  constructor
  · rintro ⟨h₁, h₂⟩
    constructor
    · linear_combination Z₂ * h₁ - h₂
    · linear_combination -Z₁ * h₁ - h₂
  · rintro ⟨h₁, h₂⟩
    constructor <;> apply mul_right_cancel₀ hZ
    · linear_combination h₁ - h₂
    · linear_combination -Z₁ * h₁ - Z₂ * h₂

/-- `T = 1 + R`. -/
theorem transmission_eq (hZ : Z₁ + Z₂ ≠ 0) :
    transmission Z₁ Z₂ = 1 + reflection Z₁ Z₂ := by
  rw [reflection, transmission]
  field_simp
  ring

/-- **The energy is conserved**: `R² + (Z₂ / Z₁) T² = 1`. -/
theorem reflection_sq_add (hZ : Z₁ + Z₂ ≠ 0) :
    reflection Z₁ Z₂ ^ 2 + Z₂ / Z₁ * transmission Z₁ Z₂ ^ 2 = 1 := by
  rw [reflection, transmission]
  field_simp
  ring

/-- **Total reflection**: if the second impedance is `-i b`, then `|R| = 1`. -/
theorem norm_reflection_eq_one {a : ℝ} (ha : a ≠ 0) (b : ℝ) :
    ‖reflection (a : ℂ) (-(Complex.I * b))‖ = 1 := by
  have hconj : (a : ℂ) - -(Complex.I * b) = star ((a : ℂ) + -(Complex.I * b)) := by
    simp
  have hne : (a : ℂ) + -(Complex.I * b) ≠ 0 := fun h => ha (by simpa using congrArg Complex.re h)
  rw [reflection, norm_div, hconj, norm_star, div_self (norm_ne_zero_iff.mpr hne)]

end Seismology
