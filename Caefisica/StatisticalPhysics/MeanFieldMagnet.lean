module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The mean-field magnet

Without an external field, the magnetization of the mean-field Ising model solves
`m = tanh (Tc m / T)`, where `Tc = 2 J d`. Above `Tc`, and at `Tc`, the only
solution is `m = 0`. Below `Tc` there are exactly three: `0`, and two of the same
size and opposite sign.

The solutions are the points where the line `m` meets the curve `tanh (a m)`,
with `a = Tc / T`. The curve bends down for `m > 0`, so it meets the line there
once at most, and only if it starts out steeper, `a > 1`.

The Curie-Weiss equation is assumed, not derived.
-/

@[expose] public section

namespace StatisticalPhysics

open Real Set

/-! ### The hyperbolic tangent -/

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have hquotient : tanh = sinh / cosh := funext tanh_eq_sinh_div_cosh
  rw [hquotient]
  refine ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_deriv ?_
  rw [← cosh_sq_sub_sinh_sq x]
  ring

theorem continuous_tanh : Continuous tanh :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_tanh x).continuousAt

/-- The curve `tanh` bends down for positive arguments: its slope decreases. -/
theorem strictConcaveOn_tanh : StrictConcaveOn ℝ (Ici 0) tanh := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) continuous_tanh.continuousOn ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(hasDerivAt_tanh x).deriv, (hasDerivAt_tanh y).deriv]
  have hcosh : cosh x < cosh y :=
    cosh_strictMonoOn (mem_Ici.mpr (le_of_lt hx)) (mem_Ici.mpr (le_of_lt hy)) hxy
  have := cosh_pos x
  gcongr

theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : tanh x < x := by
  have hd (x : ℝ) : HasDerivAt (fun x => x - tanh x) (1 - 1 / cosh x ^ 2) x :=
    (hasDerivAt_id x).sub (hasDerivAt_tanh x)
  have hincreasing : StrictMonoOn (fun x => x - tanh x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub continuous_tanh).continuousOn fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv, sub_pos, div_lt_one (pow_pos (cosh_pos x) 2)]
    exact one_lt_pow₀ (one_lt_cosh.mpr (ne_of_gt hx)) two_ne_zero
  simpa using hincreasing (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

/-! ### Positive solutions of `m = tanh (a m)` -/

variable {a m n : ℝ}

/-- Between `0` and a solution `n`, the curve is above the line. -/
theorem lt_tanh_of_lt (ha : 0 < a) (hm : 0 < m) (hmn : m < n) (hn : n = tanh (a * n)) :
    m < tanh (a * m) := by
  have hn₀ : 0 < n := hm.trans hmn
  have han : 0 < a * n := mul_pos ha hn₀
  have hchord := strictConcaveOn_tanh.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr han.le) han.ne
    (sub_pos.mpr ((div_lt_one hn₀).mpr hmn)) (div_pos hm hn₀) (sub_add_cancel 1 (m / n))
  have hpoint : m / n * (a * n) = a * m := by field_simp
  simpa [hpoint, ← hn, hn₀.ne'] using hchord

theorem eq_of_solutions (ha : 0 < a) (hm₀ : 0 < m) (hn₀ : 0 < n) (hm : m = tanh (a * m))
    (hn : n = tanh (a * n)) : m = n := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact absurd hm (lt_tanh_of_lt ha hm₀ hlt hn).ne
  · exact heq
  · exact absurd hn (lt_tanh_of_lt ha hn₀ hgt hm).ne

/-- If `a > 1`, the curve is above the line at `m = arcosh a / a` and below it at
`m = 1`, so they meet in between. -/
theorem exists_solution (ha : 1 < a) : ∃ m, 0 < m ∧ m = tanh (a * m) := by
  have ha₀ : 0 < a := one_pos.trans ha
  have hx : 0 < arcosh a := arcosh_pos ha
  have habove : arcosh a / a < tanh (a * (arcosh a / a)) := by
    rw [mul_div_cancel₀ _ ha₀.ne', tanh_eq_sinh_div_cosh, cosh_arcosh ha.le]
    exact div_lt_div_of_pos_right (self_lt_sinh_iff.mpr hx) ha₀
  have hbelow : tanh (a * 1) < 1 := tanh_lt_one _
  have hcont : Continuous fun m => m - tanh (a * m) :=
    continuous_id.sub (continuous_tanh.comp (continuous_const.mul continuous_id))
  obtain ⟨m, hm, hzero⟩ := intermediate_value_Icc (habove.trans (tanh_lt_one _)).le
    hcont.continuousOn ⟨(sub_neg.mpr habove).le, (sub_pos.mpr hbelow).le⟩
  exact ⟨m, (div_pos hx ha₀).trans_le hm.1, sub_eq_zero.mp hzero⟩

/-! ### The magnetization -/

variable {T Tc : ℝ}

/-- The equation does not change if the magnetization changes sign. -/
theorem neg_eq_tanh_iff : -m = tanh (a * -m) ↔ m = tanh (a * m) := by
  rw [mul_neg, tanh_neg, neg_inj]

/-- **At `Tc` and above there is no magnetization.** -/
theorem eq_zero_of_le (hTc : 0 < Tc) (hT : Tc ≤ T) (hm : m = tanh (Tc / T * m)) : m = 0 := by
  have hT₀ : 0 < T := hTc.trans_le hT
  have hbelow (n : ℝ) (hn : 0 < n) : tanh (Tc / T * n) < n := calc
    tanh (Tc / T * n) < Tc / T * n := tanh_lt_self (mul_pos (div_pos hTc hT₀) hn)
    _ ≤ n := mul_le_of_le_one_left hn.le ((div_le_one hT₀).mpr hT)
  rcases lt_trichotomy m 0 with hneg | hzero | hpos
  · exact absurd (neg_eq_tanh_iff.mpr hm) (hbelow (-m) (neg_pos.mpr hneg)).ne'
  · exact hzero
  · exact absurd hm (hbelow m hpos).ne'

/-- **Below `Tc` there is exactly one positive magnetization.** -/
theorem existsUnique_magnetization (hT : 0 < T) (h : T < Tc) :
    ∃! m, 0 < m ∧ m = tanh (Tc / T * m) := by
  have ha : 1 < Tc / T := (one_lt_div hT).mpr h
  obtain ⟨m, hm₀, hm⟩ := exists_solution ha
  exact ⟨m, ⟨hm₀, hm⟩, fun n ⟨hn₀, hn⟩ => eq_of_solutions (one_pos.trans ha) hn₀ hm₀ hn hm⟩

/-- **Below `Tc` the equation has exactly three solutions.** -/
theorem exists_solutions_eq (hT : 0 < T) (h : T < Tc) :
    ∃ m₀, 0 < m₀ ∧ ∀ m, m = tanh (Tc / T * m) ↔ m = -m₀ ∨ m = 0 ∨ m = m₀ := by
  obtain ⟨m₀, ⟨hpos, hm₀⟩, huniq⟩ := existsUnique_magnetization hT h
  refine ⟨m₀, hpos, fun m => ⟨fun hm => ?_, ?_⟩⟩
  · rcases lt_trichotomy m 0 with hneg | hzero | hpos
    · exact Or.inl (neg_eq_iff_eq_neg.mp (huniq (-m) ⟨neg_pos.mpr hneg, neg_eq_tanh_iff.mpr hm⟩))
    · exact Or.inr (Or.inl hzero)
    · exact Or.inr (Or.inr (huniq m ⟨hpos, hm⟩))
  · rintro (rfl | rfl | rfl)
    · exact neg_eq_tanh_iff.mpr hm₀
    · simp
    · exact hm₀

end StatisticalPhysics
