module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Wien's displacement law

The wavelength at which a black body shines the most is inversely proportional
to its temperature. The constant comes from the only positive solution of Wien's
equation, `5 (1 - exp (-x)) = x`, which is close to `4.965`.

The proof has three steps.

1. `(1 - exp (-x)) / x` decreases. So `5 (1 - exp (-z))` is larger than `z` before
   the solution of Wien's equation, and smaller after it.
2. The derivative of `x⁵ / (exp x - 1)` has the sign of `5 (1 - exp (-x)) - x`. So
   this function increases up to the solution and decreases after it.
3. Planck's distribution is a constant times that function of
   `x = h c / (l k T)`.
-/

@[expose] public section

namespace ModernPhysics

open Real Set

/-- Planck's distribution of the energy density by wavelength. -/
noncomputable def planck (h c k T l : ℝ) : ℝ :=
  8 * π * h * c / l ^ 5 * (1 / (exp (h * c / (l * k * T)) - 1))

variable {x y z : ℝ}

/-! ### Step 1: Wien's equation -/

/-- The function `(1 - exp (-x)) / x` decreases. The exponential is convex, so at
`-x` it lies below its chord between `-y` and `0`. -/
theorem mul_one_sub_exp_lt (hx : 0 < x) (hxy : x < y) :
    x * (1 - exp (-y)) < y * (1 - exp (-x)) := by
  have hy : 0 < y := hx.trans hxy
  have hchord : exp (-x) < x / y * exp (-y) + (1 - x / y) := by
    have h := strictConvexOn_exp.2 (mem_univ (-y)) (mem_univ 0) (by linarith : -y ≠ 0)
      (div_pos hx hy) (sub_pos.mpr ((div_lt_one hy).mpr hxy)) (add_sub_cancel _ 1)
    have hpoint : x / y * -y = -x := by field_simp
    simpa [hpoint] using h
  calc x * (1 - exp (-y)) = y * (1 - (x / y * exp (-y) + (1 - x / y))) := by
        field_simp
        ring
    _ < y * (1 - exp (-x)) := by gcongr

/-- Before the solution `x`, the left side of Wien's equation is the larger one. -/
theorem lt_wien_of_lt (hwien : 5 * (1 - exp (-x)) = x) (hz : 0 < z) (hzx : z < x) :
    z < 5 * (1 - exp (-z)) := by
  have h := mul_one_sub_exp_lt hz hzx
  refine lt_of_mul_lt_mul_left ?_ (hz.trans hzx).le
  linear_combination 5 * h - z * hwien

/-- After the solution `x`, the left side of Wien's equation is the smaller one. -/
theorem wien_lt_of_gt (hx : 0 < x) (hwien : 5 * (1 - exp (-x)) = x) (hxz : x < z) :
    5 * (1 - exp (-z)) < z := by
  have h := mul_one_sub_exp_lt hx hxz
  refine lt_of_mul_lt_mul_left ?_ hx.le
  linear_combination 5 * h + z * hwien

/-- **Wien's equation has a single positive solution.** -/
theorem existsUnique_wien : ∃! x : ℝ, 0 < x ∧ 5 * (1 - exp (-x)) = x := by
  have hcont : ContinuousOn (fun x : ℝ => 5 * (1 - exp (-x)) - x) (Icc 1 5) := by fun_prop
  have hone : 0 ≤ 5 * (1 - exp (-1)) - (1 : ℝ) := by linarith [exp_neg_one_lt_d9]
  have hfive : 5 * (1 - exp (-5)) - (5 : ℝ) ≤ 0 := by linarith [exp_pos (-5)]
  obtain ⟨x, hx, hzero⟩ := intermediate_value_Icc' (by norm_num) hcont ⟨hfive, hone⟩
  have hx0 : 0 < x := one_pos.trans_le hx.1
  have hwien : 5 * (1 - exp (-x)) = x := sub_eq_zero.mp hzero
  refine ⟨x, ⟨hx0, hwien⟩, fun y ⟨hy, hy'⟩ => ?_⟩
  rcases lt_trichotomy y x with hlt | heq | hgt
  · exact absurd hy' (lt_wien_of_lt hwien hy hlt).ne'
  · exact heq
  · exact absurd hy' (wien_lt_of_gt hx0 hwien hgt).ne

theorem exp_five_bounds : 148.41 < exp 5 ∧ exp 5 < 148.42 := by
  have hpow : exp 5 = exp 1 ^ 5 := by rw [← exp_natCast_mul]; norm_num
  rw [hpow]
  constructor
  · calc (148.41 : ℝ) < 2.7182818283 ^ 5 := by norm_num
      _ ≤ exp 1 ^ 5 := by gcongr; exact exp_one_gt_d9.le
  · calc exp 1 ^ 5 ≤ 2.7182818286 ^ 5 := by gcongr; exact exp_one_lt_d9.le
      _ < 148.42 := by norm_num

theorem exp_neg_4965_lt : exp (-4.965) < 0.007 := by
  have hsplit : exp (-4.965) * (exp 5 * exp (-0.035)) = 1 := by
    rw [← exp_add, ← exp_add]
    norm_num
  have hlow : 0.965 ≤ exp (-0.035) := by linarith [add_one_le_exp (-0.035 : ℝ)]
  have hprod : 148.41 * 0.965 ≤ exp 5 * exp (-0.035) := by
    gcongr
    exact exp_five_bounds.1.le
  nlinarith [exp_pos (-4.965)]

theorem lt_exp_neg_4966 : 0.0068 < exp (-4.966) := by
  have hsplit : exp (-4.966) * exp 5 = exp 0.034 := by
    rw [← exp_add]
    norm_num
  have hlow : 1.034 ≤ exp 0.034 := by linarith [add_one_le_exp (0.034 : ℝ)]
  nlinarith [exp_pos (-4.966), exp_five_bounds.2]

/-- The solution lies between 4.965 and 4.966. -/
theorem wien_bounds (hx : 0 < x) (hwien : 5 * (1 - exp (-x)) = x) : 4.965 < x ∧ x < 4.966 := by
  constructor
  · by_contra! hle
    rcases hle.lt_or_eq with hlt | rfl
    · linarith [wien_lt_of_gt hx hwien hlt, exp_neg_4965_lt]
    · linarith [exp_neg_4965_lt]
  · by_contra! hle
    rcases hle.lt_or_eq with hlt | rfl
    · linarith [lt_wien_of_lt hwien (by norm_num) hlt, lt_exp_neg_4966]
    · linarith [lt_exp_neg_4966]

/-! ### Step 2: the maximum of `x⁵ / (exp x - 1)` -/

theorem exp_sub_one_pos (hx : 0 < x) : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)

theorem hasDerivAt_pow_div_exp (hx : 0 < x) :
    HasDerivAt (fun x => x ^ 5 / (exp x - 1))
      (x ^ 4 * exp x / (exp x - 1) ^ 2 * (5 * (1 - exp (-x)) - x)) x := by
  have hne : exp x - 1 ≠ 0 := (exp_sub_one_pos hx).ne'
  refine ((hasDerivAt_pow 5 x).div ((hasDerivAt_exp x).sub_const 1) hne).congr_deriv ?_
  rw [exp_neg]
  field_simp
  push_cast
  ring

/-- The function `x⁵ / (exp x - 1)` is largest at the solution of Wien's equation. -/
theorem pow_div_exp_lt (hx : 0 < x) (hwien : 5 * (1 - exp (-x)) = x) (hy : 0 < y)
    (hyx : y ≠ x) : y ^ 5 / (exp y - 1) < x ^ 5 / (exp x - 1) := by
  have hcont {s : Set ℝ} (hs : ∀ z ∈ s, 0 < z) :
      ContinuousOn (fun x => x ^ 5 / (exp x - 1)) s := fun z hz =>
    (hasDerivAt_pow_div_exp (hs z hz)).continuousAt.continuousWithinAt
  have hfactor {z : ℝ} (hz : 0 < z) : 0 < z ^ 4 * exp z / (exp z - 1) ^ 2 := by
    have := exp_sub_one_pos hz
    positivity
  rcases hyx.lt_or_gt with hlt | hgt
  · have hincreasing : StrictMonoOn (fun x => x ^ 5 / (exp x - 1)) (Ioc 0 x) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x) (hcont fun z hz => hz.1) fun z hz => ?_
      rw [interior_Ioc] at hz
      rw [(hasDerivAt_pow_div_exp hz.1).deriv]
      exact mul_pos (hfactor hz.1) (sub_pos.mpr (lt_wien_of_lt hwien hz.1 hz.2))
    exact hincreasing ⟨hy, hlt.le⟩ ⟨hx, le_rfl⟩ hlt
  · have hdecreasing : StrictAntiOn (fun x => x ^ 5 / (exp x - 1)) (Ici x) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici x) (hcont fun z hz => hx.trans_le hz)
        fun z hz => ?_
      rw [interior_Ici] at hz
      rw [(hasDerivAt_pow_div_exp (hx.trans hz)).deriv]
      exact mul_neg_of_pos_of_neg (hfactor (hx.trans hz))
        (sub_neg.mpr (wien_lt_of_gt hx hwien hz))
    exact hdecreasing self_mem_Ici hgt.le hgt

/-! ### Step 3: the law -/

/-- In terms of `x = h c / (l k T)`, Planck's distribution is a constant times
`x⁵ / (exp x - 1)`. -/
theorem planck_eq {h c k T l : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hl : 0 < l) : planck h c k T l = 8 * π * (k * T) ^ 5 / (h * c) ^ 4 *
      ((h * c / (l * k * T)) ^ 5 / (exp (h * c / (l * k * T)) - 1)) := by
  rw [planck]
  generalize exp (h * c / (l * k * T)) - 1 = d
  field_simp

/-- **Wien's displacement law.** Planck's distribution has a single maximum, at the
wavelength `lmax` with `lmax T = h c / (x k)`, where `x` solves Wien's equation. -/
theorem planck_lt {h c k T l : ℝ} (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT : 0 < T)
    (hx : 0 < x) (hwien : 5 * (1 - exp (-x)) = x) (hl : 0 < l) (hne : l ≠ h * c / (x * k * T)) :
    planck h c k T l < planck h c k T (h * c / (x * k * T)) := by
  have hmax : h * c / (h * c / (x * k * T) * k * T) = x := by field_simp
  have hother : h * c / (l * k * T) ≠ x := by
    rintro rfl
    exact hne (by field_simp)
  rw [planck_eq hh hc hk hT hl, planck_eq hh hc hk hT (by positivity), hmax]
  gcongr ?_ * ?_
  exact pow_div_exp_lt hx hwien (by positivity) hother

end ModernPhysics
