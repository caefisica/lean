module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The diffraction grating

The waves from `N` slits arrive with phases `0, δ, 2δ, …`, where
`δ = 2π d sin θ / λ`. Their sum has the size `|sin(Nδ/2) / sin(δ/2)|`. It is as
large as it can be, `N`, exactly when `δ` is a multiple of `2π`, that is, when
`d sin θ = mλ`.
-/

@[expose] public section

namespace Optics

open Complex Finset

/-- The sum of the waves from `N` slits, each a phase `δ` behind the last. -/
noncomputable def gratingAmplitude (N : ℕ) (δ : ℝ) : ℂ :=
  ∑ j ∈ range N, exp (δ * I) ^ j

theorem norm_exp_sub_one (x : ℝ) : ‖exp (x * I) - 1‖ = 2 * |Real.sin (x / 2)| := by
  have h : ‖exp (x * I) - 1‖ ^ 2 = (2 * |Real.sin (x / 2)|) ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_apply, mul_pow, sq_abs, Real.sin_sq_eq_half_sub,
      show 2 * (x / 2) = x by ring]
    simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im]
    linear_combination Real.sin_sq_add_cos_sq x
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h

/-- **The pattern of `N` slits**, `|A| |sin(δ/2)| = |sin(Nδ/2)|`. -/
theorem norm_gratingAmplitude_mul (N : ℕ) (δ : ℝ) :
    ‖gratingAmplitude N δ‖ * |Real.sin (δ / 2)| = |Real.sin (N * δ / 2)| := by
  have h := congrArg norm (geom_sum_mul (exp (δ * I)) N)
  have hN : exp (δ * I) ^ N = exp ((N * δ : ℝ) * I) := by
    rw [← exp_natCast_mul]
    push_cast
    ring_nf
  rw [norm_mul, hN, norm_exp_sub_one, norm_exp_sub_one] at h
  rw [gratingAmplitude]
  linarith

theorem norm_gratingAmplitude_le (n : ℕ) (δ : ℝ) :
    ‖gratingAmplitude (n + 2) δ‖ ≤ ‖1 + exp (δ * I)‖ + n := by
  induction n with
  | zero => simp [gratingAmplitude, sum_range_succ]
  | succ n ih =>
    rw [gratingAmplitude, sum_range_succ]
    refine (norm_add_le _ _).trans ?_
    rw [norm_pow, norm_exp_ofReal_mul_I, one_pow]
    rw [gratingAmplitude] at ih
    push_cast
    linarith

/-- **The principal maxima.** Two or more slits add up completely only when the
phase between neighbors is a multiple of `2π`. -/
theorem norm_gratingAmplitude_eq_iff {N : ℕ} (hN : 2 ≤ N) (δ : ℝ) :
    ‖gratingAmplitude N δ‖ = N ↔ ∃ m : ℤ, m * (2 * Real.pi) = δ := by
  rw [← Real.cos_eq_one_iff]
  constructor
  · intro h
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hN
    have hle := norm_gratingAmplitude_le n δ
    rw [h] at hle
    push_cast at hle
    have hsq : ‖1 + exp (δ * I)‖ ^ 2 = 2 + 2 * Real.cos δ := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, add_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im]
      linear_combination Real.sin_sq_add_cos_sq δ
    nlinarith [Real.cos_le_one δ]
  · intro h
    have hs : Real.sin δ = 0 := by
      have := Real.sin_sq_add_cos_sq δ
      rw [h] at this
      exact pow_eq_zero_iff two_ne_zero |>.mp (by linarith)
    have he : exp (δ * I) = 1 := by
      apply Complex.ext <;> simp [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, h, hs]
    simp [gratingAmplitude, he]

/-- The phase is a multiple of `2π` exactly when `d sin θ = mλ`. -/
theorem phase_eq_iff {d wavelength θ : ℝ} (hl : wavelength ≠ 0) (m : ℤ) :
    m * (2 * Real.pi) = 2 * Real.pi * (d * Real.sin θ) / wavelength ↔
      d * Real.sin θ = m * wavelength := by
  rw [eq_div_iff hl]
  constructor <;> intro h
  · apply mul_left_cancel₀ Real.two_pi_pos.ne'
    linarith
  · rw [h]
    ring

end Optics
