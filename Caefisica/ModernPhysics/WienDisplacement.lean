module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Wien's displacement law

The wavelength at which a black body shines the most is inversely proportional
to its temperature. The constant comes from the only positive solution of
`5 (1 - exp (-x)) = x`, which is close to `4.965`.
-/

@[expose] public section

namespace ModernPhysics

open Real Set

/-- Planck's distribution of the energy density by wavelength. -/
noncomputable def planck (h c k T l : ℝ) : ℝ :=
  8 * π * h * c / l ^ 5 * (1 / (exp (h * c / (l * k * T)) - 1))

/-- The function `(1 - exp (-x)) / x` decreases. -/
theorem mul_one_sub_exp_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x * (1 - exp (-y)) < y * (1 - exp (-x)) := by
  have hy := hx.trans hxy
  have h := strictConvexOn_exp.2 (mem_univ (-y)) (mem_univ 0) (by linarith : -y ≠ 0)
    (div_pos hx hy) (sub_pos.mpr ((div_lt_one hy).mpr hxy)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
  rw [show x / y * -y = -x by field_simp] at h
  have h' := mul_lt_mul_of_pos_left h hy
  rw [show y * (x / y * exp (-y) + (1 - x / y)) = x * exp (-y) + (y - x) by field_simp] at h'
  linarith

/-- **Wien's equation has a single positive solution.** -/
theorem existsUnique_wien : ∃! x : ℝ, 0 < x ∧ 5 * (1 - exp (-x)) = x := by
  have hcont : ContinuousOn (fun x : ℝ => 5 * (1 - exp (-x)) - x) (Icc 1 5) := by fun_prop
  have h1 : 0 ≤ 5 * (1 - exp (-1)) - (1 : ℝ) := by
    linarith [exp_neg_one_lt_d9]
  have h5 : 5 * (1 - exp (-5)) - (5 : ℝ) ≤ 0 := by linarith [exp_pos (-5)]
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨h5, h1⟩
  have hx0 : 0 < x := by linarith [hx.1]
  refine ⟨x, ⟨hx0, by linarith⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  rcases lt_trichotomy y x with hlt | heq | hlt
  · nlinarith [mul_one_sub_exp_lt hy hlt]
  · exact heq
  · nlinarith [mul_one_sub_exp_lt hx0 hlt]

/-- The solution lies between 4.965 and 4.966. -/
theorem wien_bounds {x : ℝ} (hx : 0 < x) (h : 5 * (1 - exp (-x)) = x) :
    4.965 < x ∧ x < 4.966 := by
  have he : exp 5 = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
  have hlo : (148.41 : ℝ) < exp 5 := by
    rw [he]
    exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 5)
  have hhi : exp 5 < (148.42 : ℝ) := by
    rw [he]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5) (by norm_num)
  constructor
  · by_contra hle
    -- At 4.965 the left side is still larger, and before the solution it always is.
    have hexp : exp (-4.965) < 0.007 := by
      have h1 : exp (-4.965) * exp 5 = exp 0.035 := by rw [← exp_add]; norm_num
      have h2 : exp 0.035 * exp (-0.035) = 1 := by rw [← exp_add]; norm_num
      have h3 := add_one_le_exp (-0.035 : ℝ)
      nlinarith [exp_pos (-4.965), exp_pos 0.035]
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · nlinarith [mul_one_sub_exp_lt hx hlt]
    · rw [heq] at h
      linarith
  · by_contra hle
    have hexp : 0.0068 < exp (-4.966) := by
      have h1 : exp (-4.966) * exp 5 = exp 0.034 := by rw [← exp_add]; norm_num
      have h3 := add_one_le_exp (0.034 : ℝ)
      nlinarith [exp_pos (-4.966)]
    rcases (not_lt.mp hle).lt_or_eq with hlt | heq
    · nlinarith [mul_one_sub_exp_lt (by norm_num : (0 : ℝ) < 4.966) hlt]
    · rw [← heq] at h
      linarith

theorem hasDerivAt_pow_div_exp {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x => x ^ 5 / (exp x - 1))
      (x ^ 4 * exp x * (5 * (1 - exp (-x)) - x) / (exp x - 1) ^ 2) x := by
  have hne : exp x - 1 ≠ 0 := (sub_pos.mpr (one_lt_exp_iff.mpr hx)).ne'
  refine ((hasDerivAt_pow 5 x).div ((hasDerivAt_exp x).sub_const 1) hne).congr_deriv ?_
  have : exp x * exp (-x) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  congr 1
  push_cast
  linear_combination 5 * x ^ 4 * this

/-- The function `x ^ 5 / (exp x - 1)` is largest at the solution of Wien's equation. -/
theorem pow_div_exp_lt {x y : ℝ} (hx : 0 < x) (h : 5 * (1 - exp (-x)) = x) (hy : 0 < y)
    (hyx : y ≠ x) : y ^ 5 / (exp y - 1) < x ^ 5 / (exp x - 1) := by
  have hx' : 1 - exp (-x) = x / 5 := by linarith
  have hden : ∀ {z : ℝ}, 0 < z → 0 < (exp z - 1) ^ 2 := fun hz =>
    pow_pos (sub_pos.mpr (one_lt_exp_iff.mpr hz)) 2
  rcases hyx.lt_or_gt with hlt | hlt
  · refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x)
      (fun z hz => (hasDerivAt_pow_div_exp hz.1).continuousAt.continuousWithinAt) ?_
      ⟨hy, hlt.le⟩ ⟨hx, le_rfl⟩ hlt
    intro z hz
    rw [interior_Ioc] at hz
    rw [(hasDerivAt_pow_div_exp hz.1).deriv]
    have hpos : 0 < 5 * (1 - exp (-z)) - z := by
      have hlt := mul_one_sub_exp_lt hz.1 hz.2
      rw [hx'] at hlt
      exact sub_pos.mpr (lt_of_mul_lt_mul_left (by linarith) hx.le)
    exact div_pos (mul_pos (mul_pos (pow_pos hz.1 4) (exp_pos z)) hpos) (hden hz.1)
  · refine strictAntiOn_of_deriv_neg (convex_Ici x)
      (fun z hz => (hasDerivAt_pow_div_exp (hx.trans_le hz)).continuousAt.continuousWithinAt) ?_
      self_mem_Ici hlt.le hlt
    intro z hz
    rw [interior_Ici] at hz
    have hz0 : 0 < z := hx.trans hz
    rw [(hasDerivAt_pow_div_exp hz0).deriv]
    have hneg : 5 * (1 - exp (-z)) - z < 0 := by
      have hlt := mul_one_sub_exp_lt hx hz
      rw [hx'] at hlt
      exact sub_neg.mpr (lt_of_mul_lt_mul_left (by linarith) hx.le)
    exact div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (mul_pos (pow_pos hz0 4) (exp_pos z)) hneg) (hden hz0)

/-- **Wien's displacement law.** Planck's distribution has a single maximum, at the
wavelength `lmax` with `lmax T = h c / (x k)`, where `x` solves Wien's equation. -/
theorem planck_lt {h c k T x l : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hx : 0 < x) (hwien : 5 * (1 - exp (-x)) = x) (hl : 0 < l) (hne : l ≠ h * c / (x * k * T)) :
    planck h c k T l < planck h c k T (h * c / (x * k * T)) := by
  -- In terms of `y = h c / (l k T)`, the distribution is a constant times `y ^ 5 / (exp y - 1)`.
  have key : ∀ {l : ℝ}, 0 < l → planck h c k T l =
      8 * π * (k * T) ^ 5 / (h * c) ^ 4 *
        ((h * c / (l * k * T)) ^ 5 / (exp (h * c / (l * k * T)) - 1)) := by
    intro l hl
    rw [planck]
    generalize exp (h * c / (l * k * T)) - 1 = d
    field_simp
  have hmax : 0 < h * c / (x * k * T) := by positivity
  have hxe : h * c / (h * c / (x * k * T) * k * T) = x := by field_simp
  rw [key hl, key hmax, hxe]
  refine mul_lt_mul_of_pos_left (pow_div_exp_lt hx hwien (by positivity) fun H => hne ?_)
    (by positivity)
  rw [← H]
  field_simp

end ModernPhysics
