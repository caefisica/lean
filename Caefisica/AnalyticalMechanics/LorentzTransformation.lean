module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.LinearCombination

/-!
# The Lorentz transformation

A linear change of the coordinates `x` and `t` that preserves the interval
`c² t² - x²`, and reverses neither axis, is a Lorentz transformation with a speed
below `c`. Adding two speeds below `c` gives another speed below `c`.
-/

@[expose] public section

namespace AnalyticalMechanics

open Real

/-- The factor `γ = 1 / √(1 - V² / c²)`. -/
noncomputable def gamma (c V : ℝ) : ℝ := 1 / √(1 - V ^ 2 / c ^ 2)

/-- The velocity in `K` of something that moves with velocity `u` in `K'`, when
`K'` moves with velocity `V`. -/
noncomputable def addVelocity (c u V : ℝ) : ℝ := (u + V) / (1 + V * u / c ^ 2)

variable {c u V : ℝ}

/-- The Lorentz transformation preserves the interval. -/
theorem interval_eq (hc : 0 < c) (hV : |V| < c) (x t : ℝ) :
    c ^ 2 * (gamma c V * (t + V * x / c ^ 2)) ^ 2 - (gamma c V * (x + V * t)) ^ 2 =
      c ^ 2 * t ^ 2 - x ^ 2 := by
  have hlt : V ^ 2 < c ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hc])
  have hpos : 0 < 1 - V ^ 2 / c ^ 2 := sub_pos.mpr ((div_lt_one (by positivity)).mpr hlt)
  have hg : gamma c V ^ 2 = c ^ 2 / (c ^ 2 - V ^ 2) := by
    rw [gamma, div_pow, sq_sqrt hpos.le]
    field_simp
  have hne : c ^ 2 - V ^ 2 ≠ 0 := (sub_pos.mpr hlt).ne'
  rw [mul_pow, mul_pow, hg]
  field_simp
  ring

/-- **Preserving the interval leaves only the Lorentz transformation.** The new
coordinates are `x = a x' + b t'` and `t = p x' + q t'`. The signs of `a` and `q`
say that neither axis is reversed. -/
theorem exists_eq_gamma {a b p q : ℝ} (hc : 0 < c) (ha : 0 < a) (hq : 0 < q)
    (h : ∀ x t, c ^ 2 * (p * x + q * t) ^ 2 - (a * x + b * t) ^ 2 = c ^ 2 * t ^ 2 - x ^ 2) :
    ∃ V, |V| < c ∧ a = gamma c V ∧ b = gamma c V * V ∧
      p = gamma c V * V / c ^ 2 ∧ q = gamma c V := by
  have hx : c ^ 2 * p ^ 2 - a ^ 2 = -1 := by linear_combination h 1 0
  have ht : c ^ 2 * q ^ 2 - b ^ 2 = c ^ 2 := by linear_combination h 0 1
  have hxt : c ^ 2 * (p * q) = a * b := by
    linear_combination (h 1 1 - h 1 0 - h 0 1) / 2
  have haq : a = q := by
    refine (sq_eq_sq₀ ha.le hq.le).mp (mul_left_cancel₀ (pow_pos hc 2).ne' ?_)
    linear_combination (-a ^ 2) * ht - c ^ 2 * q ^ 2 * hx
      + (c ^ 2 * (p * q) + a * b) * hxt
  have hg : gamma c (b / q) = q := by
    have : 1 - (b / q) ^ 2 / c ^ 2 = (1 / q) ^ 2 := by
      field_simp
      linear_combination ht
    rw [gamma, this, sqrt_sq (by positivity), one_div_one_div]
  refine ⟨b / q, ?_, by rw [hg, haq], by rw [hg]; field_simp, ?_, hg.symm⟩
  · rw [abs_div, abs_of_pos hq, div_lt_iff₀ hq, ← abs_of_pos (mul_pos hc hq), ← sq_lt_sq]
    linarith [pow_pos hc 2, mul_pow c q 2]
  · rw [hg, mul_div_cancel₀ _ hq.ne', eq_div_iff (pow_pos hc 2).ne']
    refine mul_right_cancel₀ hq.ne' ?_
    rw [← haq] at hxt ⊢
    linear_combination hxt

/-- **Speeds below `c` add up to a speed below `c`.** -/
theorem abs_addVelocity_lt (hu : |u| < c) (hV : |V| < c) : |addVelocity c u V| < c := by
  have hc : 0 < c := (abs_nonneg u).trans_lt hu
  obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hu
  obtain ⟨hV₁, hV₂⟩ := abs_lt.mp hV
  have hden : 0 < c ^ 2 + V * u := by
    nlinarith [mul_pos (sub_pos.mpr hu₂) (sub_pos.mpr hV₂),
      mul_pos (neg_lt_iff_pos_add.mp hu₁) (neg_lt_iff_pos_add.mp hV₁)]
  have heq : addVelocity c u V = c ^ 2 * (u + V) / (c ^ 2 + V * u) := by
    rw [addVelocity]
    field_simp
  rw [heq, abs_lt, lt_div_iff₀ hden, div_lt_iff₀ hden]
  constructor
  · nlinarith [mul_pos hc (mul_pos (neg_lt_iff_pos_add.mp hu₁) (neg_lt_iff_pos_add.mp hV₁))]
  · nlinarith [mul_pos hc (mul_pos (sub_pos.mpr hu₂) (sub_pos.mpr hV₂))]

/-- **Rapidities add up.** The rapidity of a velocity `V` is the `φ` with
`V = c tanh φ`. -/
theorem addVelocity_tanh (hc : c ≠ 0) (φ₁ φ₂ : ℝ) :
    addVelocity c (c * tanh φ₁) (c * tanh φ₂) = c * tanh (φ₁ + φ₂) := by
  have h₁ := (cosh_pos φ₁).ne'
  have h₂ := (cosh_pos φ₂).ne'
  have h := (cosh_pos (φ₁ + φ₂)).ne'
  rw [cosh_add] at h
  have hden : 1 + c * tanh φ₂ * (c * tanh φ₁) / c ^ 2 =
      (cosh φ₁ * cosh φ₂ + sinh φ₁ * sinh φ₂) / (cosh φ₁ * cosh φ₂) := by
    rw [tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    field_simp
  rw [addVelocity, hden, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh,
    tanh_eq_sinh_div_cosh, sinh_add, cosh_add]
  field_simp

end AnalyticalMechanics
