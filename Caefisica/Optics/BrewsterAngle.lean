module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Brewster's angle

Light goes from a medium of index `n₁` to one of index `n₂`. Fresnel's equation
gives the reflected fraction of the field in the plane of incidence. It vanishes
exactly when the reflected and the refracted rays are perpendicular, and then
`tan θ₁ = n₂ / n₁`.

Fresnel's equation and Snell's law are assumed, not derived.
-/

@[expose] public section

namespace Optics

open Real

/-- Fresnel's reflection coefficient for the field in the plane of incidence. -/
noncomputable def reflectionParallel (n₁ n₂ θ₁ θ₂ : ℝ) : ℝ :=
  (n₂ * cos θ₁ - n₁ * cos θ₂) / (n₂ * cos θ₁ + n₁ * cos θ₂)

variable {n₁ n₂ θ₁ θ₂ : ℝ}

/-- **Nothing is reflected exactly when the two rays are perpendicular.** -/
theorem reflectionParallel_eq_zero_iff (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hn : n₁ ≠ n₂)
    (h₁ : θ₁ ∈ Set.Ioo 0 (π / 2)) (h₂ : θ₂ ∈ Set.Ioo 0 (π / 2))
    (snell : n₁ * sin θ₁ = n₂ * sin θ₂) :
    reflectionParallel n₁ n₂ θ₁ θ₂ = 0 ↔ θ₁ + θ₂ = π / 2 := by
  obtain ⟨h₁0, h₁π⟩ := h₁
  obtain ⟨h₂0, h₂π⟩ := h₂
  have hc₁ : 0 < cos θ₁ := cos_pos_of_mem_Ioo ⟨by linarith, h₁π⟩
  have hc₂ : 0 < cos θ₂ := cos_pos_of_mem_Ioo ⟨by linarith, h₂π⟩
  have hs₁ : 0 < sin θ₁ := sin_pos_of_pos_of_lt_pi h₁0 (by linarith)
  have hden : n₂ * cos θ₁ + n₁ * cos θ₂ ≠ 0 := by positivity
  rw [reflectionParallel, div_eq_zero_iff, or_iff_left hden, sub_eq_zero]
  constructor
  · intro h
    have hprod : sin (θ₁ - θ₂) * cos (θ₁ + θ₂) = 0 := by
      have key : sin θ₁ * cos θ₁ = sin θ₂ * cos θ₂ := by
        apply mul_left_cancel₀ (mul_pos hn₁ hn₂).ne'
        linear_combination n₂ * cos θ₁ * snell + n₂ * sin θ₂ * h
      rw [sin_sub, cos_add]
      linear_combination key + sin θ₁ * cos θ₁ * sin_sq_add_cos_sq θ₂
        - sin θ₂ * cos θ₂ * sin_sq_add_cos_sq θ₁
    rcases mul_eq_zero.mp hprod with h0 | h0
    · have : θ₁ = θ₂ := by
        have := (sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).mp h0
        linarith
      subst this
      exact absurd (mul_right_cancel₀ hs₁.ne' snell) hn
    · refine injOn_cos ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
      rw [h0, cos_pi_div_two]
  · intro h
    obtain rfl : θ₂ = π / 2 - θ₁ := by linarith
    rw [sin_pi_div_two_sub] at snell
    rw [cos_pi_div_two_sub, snell]

/-- **Brewster's law**, `tan θ₁ = n₂ / n₁`. -/
theorem tan_eq_div (hn₁ : 0 < n₁) (h₁ : θ₁ ∈ Set.Ioo 0 (π / 2))
    (snell : n₁ * sin θ₁ = n₂ * sin θ₂) (h : θ₁ + θ₂ = π / 2) :
    tan θ₁ = n₂ / n₁ := by
  have hc : 0 < cos θ₁ := cos_pos_of_mem_Ioo ⟨by linarith [h₁.1, pi_pos], h₁.2⟩
  obtain rfl : θ₂ = π / 2 - θ₁ := by linarith
  rw [sin_pi_div_two_sub] at snell
  rw [tan_eq_sin_div_cos, div_eq_div_iff hc.ne' hn₁.ne']
  linarith

end Optics
