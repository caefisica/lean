module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The type of a second-order equation

A change of coordinates multiplies the discriminant of
`a u_xx + 2 b u_xy + c u_yy + ⋯ = 0` by the square of its Jacobian, so a
hyperbolic, elliptic or parabolic equation keeps its type. Coordinates that solve
the characteristic equation bring it to its canonical form.

The new coordinates enter through their derivatives at a point: `ξ` stands for
`(ξ_x, ξ_y)` and `η` for `(η_x, η_y)`.
-/

@[expose] public section

namespace MathematicalPhysics

variable {R : Type*} [CommRing R]

/-- The discriminant `Δ = b² - a c`. -/
def discriminant (a b c : R) : R := b ^ 2 - a * c

/-- The coefficient of the new equation for the directions `ξ` and `η`. -/
def coeff (a b c : R) (ξ η : R × R) : R :=
  a * ξ.1 * η.1 + b * (ξ.1 * η.2 + ξ.2 * η.1) + c * ξ.2 * η.2

/-- The Jacobian `ξ_x η_y - ξ_y η_x`. -/
def jacobian (ξ η : R × R) : R := ξ.1 * η.2 - ξ.2 * η.1

/-- The new discriminant is `J² Δ`. -/
theorem discriminant_coeff (a b c : R) (ξ η : R × R) :
    discriminant (coeff a b c ξ ξ) (coeff a b c ξ η) (coeff a b c η η) =
      jacobian ξ η ^ 2 * discriminant a b c := by
  simp only [discriminant, coeff, jacobian]
  ring

variable {a b c : ℝ} {ξ η : ℝ × ℝ}

/-- **The type does not change**: the discriminant keeps its sign. -/
theorem sign_discriminant (hJ : jacobian ξ η ≠ 0) :
    SignType.sign (discriminant (coeff a b c ξ ξ) (coeff a b c ξ η) (coeff a b c η η)) =
      SignType.sign (discriminant a b c) := by
  rw [discriminant_coeff, sign_mul, sign_pos (by positivity), one_mul]

/-- **Hyperbolic**: characteristic coordinates leave only `V_ξη`. -/
theorem hyperbolic (hΔ : 0 < discriminant a b c) (hJ : jacobian ξ η ≠ 0)
    (hξ : coeff a b c ξ ξ = 0) : coeff a b c ξ η ≠ 0 := by
  intro h
  have hzero : jacobian ξ η ^ 2 * discriminant a b c = 0 := by
    rw [← discriminant_coeff, hξ, h]
    simp [discriminant]
  exact (mul_pos (by positivity) hΔ).ne' hzero

/-- **Parabolic**: one characteristic coordinate leaves only `V_ηη`. -/
theorem parabolic (hΔ : discriminant a b c = 0) (hJ : jacobian ξ η ≠ 0)
    (hne : (a, b, c) ≠ 0) (hξ : coeff a b c ξ ξ = 0) :
    coeff a b c ξ η = 0 ∧ coeff a b c η η ≠ 0 := by
  have h₁ : coeff a b c ξ η = 0 := by
    have := discriminant_coeff a b c ξ η
    rw [hΔ, hξ] at this
    simpa [discriminant] using this
  refine ⟨h₁, fun h₂ => hne ?_⟩
  have hJ2 := pow_ne_zero 2 hJ
  simp only [coeff, jacobian] at *
  have ha : a = 0 := (mul_eq_zero_iff_left hJ2).mp (by
    linear_combination η.2 ^ 2 * hξ - 2 * ξ.2 * η.2 * h₁ + ξ.2 ^ 2 * h₂)
  have hb : b = 0 := (mul_eq_zero_iff_left hJ2).mp (by
    linear_combination -η.1 * η.2 * hξ + (ξ.1 * η.2 + ξ.2 * η.1) * h₁ - ξ.1 * ξ.2 * h₂)
  have hc : c = 0 := (mul_eq_zero_iff_left hJ2).mp (by
    linear_combination η.1 ^ 2 * hξ - 2 * ξ.1 * η.1 * h₁ + ξ.1 ^ 2 * h₂)
  simp [ha, hb, hc]

/-- **Elliptic**: the real and imaginary parts of a complex solution `ξ + i η` of
the characteristic equation leave `V_ξξ + V_ηη`, with the same coefficient. -/
theorem elliptic (hΔ : discriminant a b c < 0) (hJ : jacobian ξ η ≠ 0)
    (h : coeff (a : ℂ) b c (ξ.1 + Complex.I * η.1, ξ.2 + Complex.I * η.2)
      (ξ.1 + Complex.I * η.1, ξ.2 + Complex.I * η.2) = 0) :
    coeff a b c ξ ξ = coeff a b c η η ∧ coeff a b c ξ η = 0 ∧ coeff a b c ξ ξ ≠ 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [coeff] at hre him
  have h₁ : coeff a b c ξ ξ = coeff a b c η η := by
    simp only [coeff]
    linear_combination hre
  have h₂ : coeff a b c ξ η = 0 := by
    simp only [coeff]
    linear_combination him / 2
  refine ⟨h₁, h₂, fun h₀ => ?_⟩
  have := discriminant_coeff a b c ξ η
  rw [← h₁, h₂, h₀] at this
  have hneg := mul_neg_of_pos_of_neg (pow_pos (abs_pos.mpr hJ) 2) hΔ
  rw [sq_abs, ← this] at hneg
  simp [discriminant] at hneg

end MathematicalPhysics
