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

The Curie-Weiss equation is assumed, not derived.
-/

@[expose] public section

namespace StatisticalPhysics

open Real Set

theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have h := (hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne'
  have he : tanh = sinh / cosh := funext tanh_eq_sinh_div_cosh
  rw [he]
  refine h.congr_deriv ?_
  rw [← cosh_sq_sub_sinh_sq x]
  ring

/-- The curve `tanh` bends down for positive arguments. -/
theorem strictConcaveOn_tanh : StrictConcaveOn ℝ (Ici 0) tanh := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0)
    (fun x _ => (hasDerivAt_tanh x).continuousAt.continuousWithinAt) ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(hasDerivAt_tanh x).deriv, (hasDerivAt_tanh y).deriv]
  have h : cosh x < cosh y := cosh_strictMonoOn (mem_Ici.mpr (le_of_lt hx))
    (mem_Ici.mpr (le_of_lt hy)) hxy
  have := cosh_pos x
  gcongr

theorem tanh_lt_self {x : ℝ} (hx : 0 < x) : tanh x < x := by
  have hd : ∀ x, HasDerivAt (fun x => x - tanh x) (1 - 1 / cosh x ^ 2) x :=
    fun x => (hasDerivAt_id x).sub (hasDerivAt_tanh x)
  have h : StrictMonoOn (fun x => x - tanh x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) ?_
    rw [interior_Ici]
    intro x hx
    rw [(hd x).deriv, sub_pos, div_lt_one (pow_pos (cosh_pos x) 2)]
    exact one_lt_pow₀ (one_lt_cosh.mpr (ne_of_gt hx)) two_ne_zero
  simpa using h (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx.le) hx

variable {T Tc m : ℝ}

/-- **At `Tc` and above there is no magnetization.** -/
theorem eq_zero_of_le (hTc : 0 < Tc) (hT : Tc ≤ T) (hm : m = tanh (Tc / T * m)) : m = 0 := by
  have hT₀ := hTc.trans_le hT
  have key : ∀ m, 0 < m → m ≠ tanh (Tc / T * m) := fun m hm h => by
    have h₁ := tanh_lt_self (mul_pos (div_pos hTc hT₀) hm)
    have h₂ := mul_le_of_le_one_left hm.le ((div_le_one hT₀).mpr hT)
    linarith
  rcases lt_trichotomy m 0 with h | h | h
  · refine absurd ?_ (key (-m) (neg_pos.mpr h))
    rw [mul_neg, tanh_neg, ← hm]
  · exact h
  · exact absurd hm (key m h)

/-- **Below `Tc` there is exactly one positive magnetization.** -/
theorem existsUnique_magnetization (hT : 0 < T) (h : T < Tc) :
    ∃! m, 0 < m ∧ m = tanh (Tc / T * m) := by
  have ha : 1 < Tc / T := (one_lt_div hT).mpr h
  have ha₀ : 0 < Tc / T := one_pos.trans ha
  obtain ⟨m, ⟨hm₁, -⟩, hm₂⟩ : ∃ m ∈ Icc (arcosh (Tc / T) / (Tc / T)) 1,
      m - tanh (Tc / T * m) = 0 := by
    have hx : 0 < arcosh (Tc / T) := arcosh_pos ha
    have hlt : arcosh (Tc / T) / (Tc / T) < tanh (arcosh (Tc / T)) := by
      rw [tanh_eq_sinh_div_cosh, cosh_arcosh ha.le]
      exact div_lt_div_of_pos_right (self_lt_sinh_iff.mpr hx) ha₀
    have hcont : Continuous fun m => m - tanh (Tc / T * m) :=
      continuous_id.sub ((continuous_iff_continuousAt.mpr
        fun x => (hasDerivAt_tanh x).continuousAt).comp (continuous_const.mul continuous_id))
    refine intermediate_value_Icc (hlt.trans (tanh_lt_one _)).le hcont.continuousOn ⟨?_, ?_⟩
    · rw [mul_div_cancel₀ _ ha₀.ne']
      exact (sub_neg.mpr hlt).le
    · exact (sub_pos.mpr (tanh_lt_one _)).le
  have hm₀ : 0 < m := (div_pos (arcosh_pos ha) ha₀).trans_le hm₁
  -- Between 0 and a solution, the curve lies above the line, so it cannot meet it.
  have key : ∀ m n, 0 < m → m < n → m = tanh (Tc / T * m) → n ≠ tanh (Tc / T * n) := by
    intro m n hm hmn hm' hn'
    have hn := hm.trans hmn
    have hs := strictConcaveOn_tanh.2 (mem_Ici.mpr le_rfl)
      (mem_Ici.mpr (mul_pos ha₀ hn).le) (mul_pos ha₀ hn).ne
      (sub_pos.mpr ((div_lt_one hn).mpr hmn)) (div_pos hm hn) (sub_add_cancel 1 (m / n))
    simp only [smul_eq_mul, mul_zero, tanh_zero, zero_add] at hs
    rw [← hn', div_mul_cancel₀ _ hn.ne',
      show m / n * (Tc / T * n) = Tc / T * m by field_simp, ← hm'] at hs
    exact lt_irrefl _ hs
  refine ⟨m, ⟨hm₀, sub_eq_zero.mp hm₂⟩, fun n ⟨hn₀, hn⟩ => ?_⟩
  rcases lt_trichotomy n m with hlt | heq | hlt
  · exact absurd (sub_eq_zero.mp hm₂) (key n m hn₀ hlt hn)
  · exact heq
  · exact absurd hn (key m n hm₀ hlt (sub_eq_zero.mp hm₂))

/-- **Below `Tc` the equation has exactly three solutions.** -/
theorem exists_solutions_eq (hT : 0 < T) (h : T < Tc) :
    ∃ m₀, 0 < m₀ ∧ {m | m = tanh (Tc / T * m)} = {-m₀, 0, m₀} := by
  obtain ⟨m₀, ⟨hpos, hm₀⟩, huniq⟩ := existsUnique_magnetization hT h
  refine ⟨m₀, hpos, Set.ext fun m => ⟨fun hm => ?_, ?_⟩⟩
  · rw [mem_ofPred_eq] at hm
    rcases lt_trichotomy m 0 with hlt | heq | hlt
    · left
      rw [← huniq (-m) ⟨neg_pos.mpr hlt, by rw [mul_neg, tanh_neg, ← hm]⟩, neg_neg]
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (huniq m ⟨hlt, hm⟩))
  · rintro (rfl | rfl | rfl)
    · rw [mem_ofPred_eq, mul_neg, tanh_neg, ← hm₀]
    · simp
    · exact hm₀

end StatisticalPhysics
