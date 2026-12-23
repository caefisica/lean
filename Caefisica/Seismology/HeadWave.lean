module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The head wave

A layer of thickness `h` and speed `v₀` lies on a faster medium of speed `v₁`. The
head wave goes down at the critical angle, runs along the contact and comes back
up. It overtakes the direct wave beyond the crossover distance, which gives the
thickness of the layer.
-/

@[expose] public section

namespace Seismology

open Real

/-- The arrival time of the direct wave. -/
noncomputable def directTime (v₀ x : ℝ) : ℝ := x / v₀

/-- The arrival time of the head wave. -/
noncomputable def headTime (h v₀ v₁ x : ℝ) : ℝ :=
  x / v₁ + 2 * h * √(1 / v₀ ^ 2 - 1 / v₁ ^ 2)

/-- The crossover distance. -/
noncomputable def crossover (h v₀ v₁ : ℝ) : ℝ := 2 * h * √((v₁ + v₀) / (v₁ - v₀))

variable {h v₀ v₁ x i : ℝ}

/-- **The time along the path**: two legs at the critical angle, `sin i = v₀ / v₁`,
and the stretch between them at the speed `v₁`. -/
theorem headTime_eq (hv₀ : 0 < v₀) (hv : v₀ < v₁) (hi : i ∈ Set.Ioo 0 (π / 2))
    (critical : sin i = v₀ / v₁) :
    2 * h / (v₀ * cos i) + (x - 2 * h * tan i) / v₁ = headTime h v₀ v₁ x := by
  have hv₁ : 0 < v₁ := hv₀.trans hv
  have hcos : 0 < cos i := cos_pos_of_mem_Ioo ⟨by linarith [hi.1, pi_pos], hi.2⟩
  have hroot : √(1 / v₀ ^ 2 - 1 / v₁ ^ 2) = cos i / v₀ := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    have hsq := sin_sq_add_cos_sq i
    rw [critical] at hsq
    field_simp at hsq ⊢
    linear_combination hsq
  have hinv : 1 / v₁ = sin i / v₀ := by
    rw [critical]
    field_simp
  rw [headTime, hroot, tan_eq_sin_div_cos, div_eq_mul_one_div (x - _), div_eq_mul_one_div x, hinv]
  field_simp
  linear_combination -2 * h * sin_sq_add_cos_sq i

/-- **The head wave arrives first exactly beyond the crossover distance.** -/
theorem headTime_lt_directTime_iff (hv₀ : 0 < v₀) (hv : v₀ < v₁) :
    headTime h v₀ v₁ x < directTime v₀ x ↔ crossover h v₀ v₁ < x := by
  have hv₁ : 0 < v₁ := hv₀.trans hv
  have hsub : 0 < v₁ - v₀ := sub_pos.mpr hv
  have hd : 0 < 1 / v₀ - 1 / v₁ := sub_pos.mpr (one_div_lt_one_div_of_lt hv₀ hv)
  have hroot : √(1 / v₀ ^ 2 - 1 / v₁ ^ 2) =
      √((v₁ + v₀) / (v₁ - v₀)) * (1 / v₀ - 1 / v₁) := by
    rw [← sqrt_sq hd.le, ← sqrt_mul (by positivity)]
    congr 1
    field_simp
    ring
  have key : directTime v₀ x - headTime h v₀ v₁ x =
      (1 / v₀ - 1 / v₁) * (x - crossover h v₀ v₁) := by
    rw [headTime, directTime, crossover, hroot]
    ring
  rw [← sub_pos, key, mul_pos_iff_of_pos_left hd, sub_pos]

/-- **The crossover is `1 + v₁ / v₀` times the critical distance** `2 h tan i`, the
first point that the head wave reaches. -/
theorem crossover_eq (hv₀ : 0 < v₀) (hv : v₀ < v₁) (hi : i ∈ Set.Ioo 0 (π / 2))
    (critical : sin i = v₀ / v₁) :
    crossover h v₀ v₁ = (1 + v₁ / v₀) * (2 * h * tan i) := by
  have hv₁ : 0 < v₁ := hv₀.trans hv
  have hsub : 0 < v₁ - v₀ := sub_pos.mpr hv
  have hcos : 0 < cos i := cos_pos_of_mem_Ioo ⟨by linarith [hi.1, pi_pos], hi.2⟩
  have hsin : 0 < sin i := by rw [critical]; positivity
  have hroot : √((v₁ + v₀) / (v₁ - v₀)) = (1 + v₁ / v₀) * tan i := by
    rw [tan_eq_sin_div_cos, sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    have hsq : cos i ^ 2 = 1 - (v₀ / v₁) ^ 2 := by rw [← critical, cos_sq']
    have hne : 1 - (v₀ / v₁) ^ 2 ≠ 0 := hsq ▸ (by positivity)
    rw [critical]
    calc _ = (1 + v₁ / v₀) ^ 2 * (v₀ / v₁) ^ 2 / cos i ^ 2 := by ring
      _ = _ := by
        rw [hsq, div_eq_div_iff hne hsub.ne']
        field_simp
        ring
  rw [crossover, hroot]
  ring

end Seismology
