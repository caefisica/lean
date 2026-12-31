module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Entropy and work when bodies exchange heat

A body of constant heat capacity `C` that goes from the temperature `T` to `T'`
gains the entropy `C log (T' / T)`, the integral of `C dT / T`.

* Contact with a reservoir at another temperature always increases the total
  entropy, whether the body is heated or cooled.
* Two equal bodies in contact end at the mean temperature, and their total
  entropy increases.
* An engine that works between the two bodies until they share a temperature
  gives at most `C (√T₁ - √T₂)²`. It gives exactly that when the total entropy
  does not change.
-/

@[expose] public section

namespace Thermodynamics

variable {C T T₁ T₂ : ℝ}

/-- The entropy that a body of heat capacity `C` gains from `T` to `T'`. -/
noncomputable def entropyGain (C T T' : ℝ) : ℝ := C * Real.log (T' / T)

/-- **A body and a reservoir.** The body goes from `T₁` to the temperature `T₂` of
the reservoir, which gives it the heat `C (T₂ - T₁)`. -/
theorem entropyGain_reservoir_pos (hC : 0 < C) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hne : T₁ ≠ T₂) :
    0 < entropyGain C T₁ T₂ - C * (T₂ - T₁) / T₂ := by
  have hlog := Real.log_lt_sub_one_of_pos (div_pos h₁ h₂) (by rwa [Ne, div_eq_one_iff_eq h₂.ne'])
  have hsplit : entropyGain C T₁ T₂ - C * (T₂ - T₁) / T₂ =
      C * (T₁ / T₂ - 1 - Real.log (T₁ / T₂)) := by
    rw [entropyGain, ← inv_div T₁ T₂, Real.log_inv]
    field_simp
    ring
  rw [hsplit]
  exact mul_pos hC (sub_pos.mpr hlog)

/-- The entropy that two equal bodies gain when both end at `T`. -/
theorem entropyGain_add (h₁ : 0 < T₁) (h₂ : 0 < T₂) (h : 0 < T) :
    entropyGain C T₁ T + entropyGain C T₂ T = C * Real.log (T ^ 2 / (T₁ * T₂)) := by
  rw [entropyGain, entropyGain, ← mul_add,
    ← Real.log_mul (div_pos h h₁).ne' (div_pos h h₂).ne', div_mul_div_comm, ← sq]

/-- **Two equal bodies in contact** end at the mean temperature, and the total
entropy increases. -/
theorem entropyGain_contact_pos (hC : 0 < C) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (hne : T₁ ≠ T₂) :
    0 < entropyGain C T₁ ((T₁ + T₂) / 2) + entropyGain C T₂ ((T₁ + T₂) / 2) := by
  rw [entropyGain_add h₁ h₂ (by positivity)]
  refine mul_pos hC (Real.log_pos ?_)
  rw [one_lt_div (mul_pos h₁ h₂)]
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

/-- **The largest work.** Two equal bodies end at a common temperature `T`, and the
energy that they lose, `C (T₁ + T₂ - 2 T)`, is the work. If the total entropy does
not decrease, the work is at most `C (√T₁ - √T₂)²`. -/
theorem work_le (hC : 0 < C) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (h : 0 < T)
    (hS : 0 ≤ entropyGain C T₁ T + entropyGain C T₂ T) :
    C * (T₁ + T₂ - 2 * T) ≤ C * (√T₁ - √T₂) ^ 2 := by
  rw [entropyGain_add h₁ h₂ h, mul_nonneg_iff_of_pos_left hC,
    Real.log_nonneg_iff (by positivity), one_le_div (mul_pos h₁ h₂)] at hS
  have hT : √T₁ * √T₂ ≤ T := by
    rw [← Real.sqrt_mul h₁.le]
    exact Real.sqrt_le_iff.mpr ⟨h.le, hS⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  nlinarith [Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le]

/-- **The reversible engine** leaves both bodies at `√(T₁ T₂)`. The total entropy
does not change, and the work is the largest. -/
theorem reversible_work (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    entropyGain C T₁ √(T₁ * T₂) + entropyGain C T₂ √(T₁ * T₂) = 0 ∧
      C * (T₁ + T₂ - 2 * √(T₁ * T₂)) = C * (√T₁ - √T₂) ^ 2 := by
  have hpos := mul_pos h₁ h₂
  constructor
  · rw [entropyGain_add h₁ h₂ (Real.sqrt_pos.mpr hpos), Real.sq_sqrt hpos.le,
      div_self hpos.ne', Real.log_one, mul_zero]
  · rw [Real.sqrt_mul h₁.le, sub_sq, Real.sq_sqrt h₁.le, Real.sq_sqrt h₂.le]
    ring

end Thermodynamics
