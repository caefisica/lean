module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The infinite well

The even states of a well of width `L` centered at the origin are
`√(2/L) cos (nπx/L)`, with `n` odd. In each of them
`⟨x²⟩ = L²/12 - L²/(2n²π²)`.

When a well suddenly becomes `r` times wider, the wave function does not change.
A particle in the old ground state is then in the new one with probability
`16 r³ cos² (π/2r) / (π² (r² - 1)²)`, which is `(9/4π)²` for `r = 3`.
-/

@[expose] public section

namespace QuantumMechanics

open Real intervalIntegral

/-- The even state `n` of a well of width `L`, inside the well. -/
noncomputable def wellState (L n x : ℝ) : ℝ := √(2 / L) * cos (n * π / L * x)

variable {L : ℝ}

theorem continuous_wellState (n : ℝ) : Continuous (wellState L n) := by
  unfold wellState
  fun_prop

/-! ### The mean square position -/

/-- An odd state vanishes at the walls and `sin (nπ) = 0`, `cos (nπ) = -1`. -/
theorem sin_cos_odd_mul_pi (m : ℕ) :
    sin ((2 * m + 1 : ℕ) * π) = 0 ∧ cos ((2 * m + 1 : ℕ) * π) = -1 := by
  refine ⟨sin_nat_mul_pi _, ?_⟩
  rw [cos_nat_mul_pi]
  exact Odd.neg_one_pow ⟨m, rfl⟩

theorem wellState_sq (hL : 0 < L) (n x : ℝ) :
    wellState L n x ^ 2 = (1 + cos (2 * n * π / L * x)) / L := by
  rw [wellState, mul_pow, sq_sqrt (by positivity), cos_sq,
    show 2 * (n * π / L * x) = 2 * n * π / L * x by ring]
  field_simp

/-- The states are normalized. -/
theorem integral_wellState_sq (hL : 0 < L) (m : ℕ) :
    ∫ x in -(L / 2)..L / 2, wellState L (2 * m + 1 : ℕ) x ^ 2 = 1 := by
  obtain ⟨hsin, -⟩ := sin_cos_odd_mul_pi m
  have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  generalize ((2 * m + 1 : ℕ) : ℝ) = n at *
  have hF (x : ℝ) : HasDerivAt
      (fun x => (x + sin (2 * n * π / L * x) / (2 * n * π / L)) / L)
      (wellState L n x ^ 2) x := by
    have hlin := (hasDerivAt_id' x).const_mul (2 * n * π / L)
    refine (((hasDerivAt_id' x).add (hlin.sin.div_const _)).div_const L).congr_deriv ?_
    rw [wellState_sq hL]
    field_simp
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (((continuous_wellState n).pow 2).intervalIntegrable _ _)]
  have hwall : 2 * n * π / L * (L / 2) = n * π := by field_simp
  rw [mul_neg, hwall, sin_neg, hsin]
  field_simp
  ring

/-- **The mean square position**, `⟨x²⟩ = L²/12 - L²/(2n²π²)`. -/
theorem integral_sq_mul_wellState_sq (hL : 0 < L) (m : ℕ) :
    ∫ x in -(L / 2)..L / 2, x ^ 2 * wellState L (2 * m + 1 : ℕ) x ^ 2 =
      L ^ 2 / 12 - L ^ 2 / (2 * (2 * m + 1 : ℕ) ^ 2 * π ^ 2) := by
  obtain ⟨hsin, hcos⟩ := sin_cos_odd_mul_pi m
  have hn : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  generalize ((2 * m + 1 : ℕ) : ℝ) = n at *
  obtain ⟨k, hkdef⟩ : ∃ k, k = 2 * n * π / L := ⟨_, rfl⟩
  have hk : k ≠ 0 := by rw [hkdef]; positivity
  have hF (x : ℝ) : HasDerivAt
      (fun x => (x ^ 3 / 3 + x ^ 2 * sin (k * x) / k + 2 * x * cos (k * x) / k ^ 2
        - 2 * sin (k * x) / k ^ 3) / L)
      (x ^ 2 * wellState L n x ^ 2) x := by
    have hlin := (hasDerivAt_id' x).const_mul k
    refine (((((hasDerivAt_pow 3 x).div_const 3).add
      (((hasDerivAt_pow 2 x).mul hlin.sin).div_const k)).add
      ((((hasDerivAt_id' x).const_mul 2).mul hlin.cos).div_const (k ^ 2))).sub
      ((hlin.sin.const_mul 2).div_const (k ^ 3)) |>.div_const L).congr_deriv ?_
    rw [wellState_sq hL, ← hkdef]
    field_simp
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (((continuous_pow 2).mul ((continuous_wellState n).pow 2)).intervalIntegrable _ _)]
  have hwall : k * (L / 2) = n * π := by rw [hkdef]; field_simp
  rw [mul_neg, hwall, sin_neg, cos_neg, hsin, hcos, hkdef]
  field_simp
  ring

/-! ### A well that widens suddenly -/

theorem integral_cos_mul_cos {p q : ℝ} (h : p ^ 2 - q ^ 2 ≠ 0) (b : ℝ) :
    ∫ x in -b..b, cos (p * x) * cos (q * x) =
      2 * (p * sin (p * b) * cos (q * b) - q * cos (p * b) * sin (q * b)) / (p ^ 2 - q ^ 2) := by
  have hF (x : ℝ) : HasDerivAt
      (fun x => (p * (sin (p * x) * cos (q * x)) - q * (cos (p * x) * sin (q * x)))
        / (p ^ 2 - q ^ 2))
      (cos (p * x) * cos (q * x)) x := by
    have hp := (hasDerivAt_id' x).const_mul p
    have hq := (hasDerivAt_id' x).const_mul q
    refine ((((hp.sin.mul hq.cos).const_mul p).sub
      ((hp.cos.mul hq.sin).const_mul q)).div_const _).congr_deriv ?_
    rw [div_eq_iff h]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [mul_neg, sin_neg, cos_neg]
  ring

/-- The projection of the old ground state on the new one. Outside the old well
the wave function is zero, so the integral covers only the old well. -/
noncomputable def widenedOverlap (L r : ℝ) : ℝ :=
  ∫ x in -(L / 2)..L / 2, wellState (r * L) 1 x * wellState L 1 x

/-- **The probability of the new ground state** after the well becomes `r` times
wider. It does not depend on the width. -/
theorem widenedOverlap_sq (hL : 0 < L) {r : ℝ} (hr : 1 < r) :
    widenedOverlap L r ^ 2 =
      16 * r ^ 3 * cos (π / (2 * r)) ^ 2 / (π ^ 2 * (r ^ 2 - 1) ^ 2) := by
  have hr0 : 0 < r := by linarith
  have hr2 : r ^ 2 - 1 ≠ 0 := by nlinarith
  have hpq : (π / L) ^ 2 - (π / (r * L)) ^ 2 = π ^ 2 * (r ^ 2 - 1) / (r ^ 2 * L ^ 2) := by
    field_simp
  have hne : (π / L) ^ 2 - (π / (r * L)) ^ 2 ≠ 0 := by
    rw [hpq]
    positivity
  have hfun (x : ℝ) : wellState (r * L) 1 x * wellState L 1 x =
      √(2 / (r * L)) * √(2 / L) * (cos (π / L * x) * cos (π / (r * L) * x)) := by
    simp only [wellState, one_mul]
    ring
  have hold : π / L * (L / 2) = π / 2 := by field_simp
  have hnew : π / (r * L) * (L / 2) = π / (2 * r) := by field_simp
  simp only [widenedOverlap, hfun]
  rw [integral_const_mul, integral_cos_mul_cos hne, hold, hnew, sin_pi_div_two, cos_pi_div_two,
    hpq, mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  field_simp
  ring

/-- For a well three times wider the probability is `(9/4π)²`, about 0.51. -/
theorem widenedOverlap_three_sq (hL : 0 < L) : widenedOverlap L 3 ^ 2 = (9 / (4 * π)) ^ 2 := by
  rw [widenedOverlap_sq hL (by norm_num), show π / (2 * 3) = π / 6 by norm_num, cos_pi_div_six,
    div_pow √3, sq_sqrt (by norm_num)]
  field_simp
  norm_num

end QuantumMechanics
