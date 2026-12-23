module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Snell's law from Fermat's principle

A ray goes from a height `a` above a contact to a depth `c` below it, a horizontal
distance `b` away, and crosses the contact at `x`. Its speed is `v₁` above and `v₂`
below. The travel time is least exactly where `sin i₁ / v₁ = sin i₂ / v₂`, and only
one crossing point is that fast.

1. The length of each leg, as a function of `x`, lies above its tangent line, whose
   slope is the sine of the angle.
2. Adding the two legs, the slopes cancel where Snell's law holds. So any other
   crossing point takes longer.
3. Conversely, at the least time the derivative is zero, and that is Snell's law.
-/

@[expose] public section

namespace Seismology

open Real

/-- The travel time of the path that crosses the contact at `x`. -/
noncomputable def travelTime (a b c v₁ v₂ x : ℝ) : ℝ :=
  √(a ^ 2 + x ^ 2) / v₁ + √(c ^ 2 + (b - x) ^ 2) / v₂

/-- The sine of the angle between the vertical and a leg of height `a` that covers
a horizontal distance `x`. -/
noncomputable def sinAngle (a x : ℝ) : ℝ := x / √(a ^ 2 + x ^ 2)

variable {a b c v₁ v₂ x y : ℝ}

/-- The Cauchy–Schwarz inequality for the legs `(a, x)` and `(a, y)`. -/
theorem sq_add_mul_lt (ha : 0 < a) (hxy : y ≠ x) :
    a ^ 2 + x * y < √(a ^ 2 + x ^ 2) * √(a ^ 2 + y ^ 2) := by
  rw [← sqrt_mul (by positivity)]
  apply lt_sqrt_of_sq_lt
  have : 0 < (a * (y - x)) ^ 2 := by
    have := sub_ne_zero.mpr hxy
    positivity
  linear_combination this

/-- The value at `y` of the tangent line at `x`. -/
theorem sqrt_add_mul_eq (ha : 0 < a) (x y : ℝ) :
    √(a ^ 2 + x ^ 2) + (y - x) * sinAngle a x = (a ^ 2 + x * y) / √(a ^ 2 + x ^ 2) := by
  have hsq : √(a ^ 2 + x ^ 2) ^ 2 = a ^ 2 + x ^ 2 := sq_sqrt (by positivity)
  rw [sinAngle]
  field_simp
  linear_combination hsq

/-- Step 1: the length of a leg lies above its tangent line. -/
theorem sqrt_add_mul_lt (ha : 0 < a) (hxy : y ≠ x) :
    √(a ^ 2 + x ^ 2) + (y - x) * sinAngle a x < √(a ^ 2 + y ^ 2) := by
  rw [sqrt_add_mul_eq ha, div_lt_iff₀ (by positivity), mul_comm (√_)]
  exact sq_add_mul_lt ha hxy

/-- The derivative of the travel time is the difference between the two sides of
Snell's law. -/
theorem hasDerivAt_travelTime (ha : 0 < a) (hc : 0 < c) (x : ℝ) :
    HasDerivAt (travelTime a b c v₁ v₂) (sinAngle a x / v₁ - sinAngle c (b - x) / v₂) x := by
  have h₁ : HasDerivAt (fun x => a ^ 2 + x ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (a ^ 2)
  have h₂ : HasDerivAt (fun x => c ^ 2 + (b - x) ^ 2) (-(2 * (b - x))) x := by
    simpa using (((hasDerivAt_id x).const_sub b).pow 2).const_add (c ^ 2)
  refine (((h₁.sqrt (by positivity)).div_const v₁).add
    ((h₂.sqrt (by positivity)).div_const v₂)).congr_deriv ?_
  rw [sinAngle, sinAngle]
  ring

/-- **Snell's law gives the single fastest path.** -/
theorem travelTime_lt (ha : 0 < a) (hc : 0 < c) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (snell : sinAngle a x / v₁ = sinAngle c (b - x) / v₂) (hxy : y ≠ x) :
    travelTime a b c v₁ v₂ x < travelTime a b c v₁ v₂ y := by
  have h₁ := div_lt_div_of_pos_right (sqrt_add_mul_lt ha hxy) hv₁
  have h₂ := div_lt_div_of_pos_right
    (sqrt_add_mul_lt (x := b - x) (y := b - y) hc fun h => hxy (by linarith)) hv₂
  rw [travelTime, travelTime]
  linear_combination h₁ + h₂ - (y - x) * snell

/-- **Fermat's principle**: the time is least exactly where Snell's law holds. -/
theorem forall_travelTime_le_iff (ha : 0 < a) (hc : 0 < c) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    (∀ y, travelTime a b c v₁ v₂ x ≤ travelTime a b c v₁ v₂ y) ↔
      sinAngle a x / v₁ = sinAngle c (b - x) / v₂ := by
  constructor
  · intro h
    have hmin : IsLocalMin (travelTime a b c v₁ v₂) x := .of_forall h
    exact sub_eq_zero.mp (hmin.hasDerivAt_eq_zero (hasDerivAt_travelTime ha hc x))
  · intro snell y
    rcases eq_or_ne y x with rfl | hxy
    · rfl
    · exact (travelTime_lt ha hc hv₁ hv₂ snell hxy).le

end Seismology
