module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Equilibrium minimizes the free energy

A system has finitely many states, with energies `E n`. A distribution `P` has
free energy `F = ∑ (E n P n + T P n ln P n)`, with the temperature in units of
energy, `k_B = 1`. The Gibbs distribution `exp (-E n / T) / Z` has a lower free
energy than any other, `-T ln Z`.
-/

@[expose] public section

namespace StatisticalPhysics

open Real Finset

variable {ι : Type*} [Fintype ι]

/-- The partition function. -/
noncomputable def partitionFunction (E : ι → ℝ) (T : ℝ) : ℝ := ∑ n, exp (-E n / T)

/-- The Gibbs distribution. -/
noncomputable def gibbs (E : ι → ℝ) (T : ℝ) (n : ι) : ℝ :=
  exp (-E n / T) / partitionFunction E T

/-- The free energy of any distribution `P`. In Mathlib `log 0 = 0`, so a state
with probability zero adds nothing. -/
noncomputable def freeEnergy (E : ι → ℝ) (T : ℝ) (P : ι → ℝ) : ℝ :=
  ∑ n, (E n * P n + T * (P n * log (P n)))

/-- For `0 ≤ p` and `0 < q`, `p ln p - p ln q` is larger than `p - q`, unless
`p = q`. -/
theorem sub_lt_mul_log_sub {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (h : p ≠ q) :
    p - q < p * log p - p * log q := by
  rcases hp.eq_or_lt with rfl | hp
  · simpa using hq
  · have hlog := log_lt_sub_one_of_pos (div_pos hq hp)
      (by rwa [ne_eq, div_eq_one_iff_eq hp.ne', eq_comm])
    rw [log_div hq.ne' hp.ne'] at hlog
    have := mul_lt_mul_of_pos_left hlog hp
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at this
    linarith

variable [Nonempty ι] {E P : ι → ℝ} {T : ℝ}

theorem partitionFunction_pos : 0 < partitionFunction E T :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem gibbs_pos (n : ι) : 0 < gibbs E T n := div_pos (exp_pos _) partitionFunction_pos

theorem sum_gibbs : ∑ n, gibbs E T n = 1 := by
  simp only [gibbs, ← sum_div]
  exact div_self partitionFunction_pos.ne'

/-- The free energy exceeds `-T ln Z` by `T ∑ (P ln P - P ln P_gibbs)`. -/
theorem freeEnergy_eq (hT : 0 < T) (hP : ∑ n, P n = 1) :
    freeEnergy E T P = -T * log (partitionFunction E T) +
      T * ∑ n, (P n * log (P n) - P n * log (gibbs E T n)) := by
  have h : ∀ n, E n * P n + T * (P n * log (P n)) =
      -T * log (partitionFunction E T) * P n +
        T * (P n * log (P n) - P n * log (gibbs E T n)) := by
    intro n
    rw [gibbs, log_div (exp_pos _).ne' partitionFunction_pos.ne', log_exp]
    field_simp
    ring
  rw [freeEnergy, sum_congr rfl fun n _ => h n, sum_add_distrib, ← mul_sum, ← mul_sum, hP,
    mul_one]

/-- The free energy at equilibrium is `-T ln Z`. -/
theorem freeEnergy_gibbs (hT : 0 < T) :
    freeEnergy E T (gibbs E T) = -T * log (partitionFunction E T) := by
  simp [freeEnergy_eq hT sum_gibbs]

/-- **The Gibbs distribution is the only minimum of the free energy.** -/
theorem freeEnergy_gibbs_lt (hT : 0 < T) (hP₀ : ∀ n, 0 ≤ P n) (hP : ∑ n, P n = 1)
    (hne : P ≠ gibbs E T) : freeEnergy E T (gibbs E T) < freeEnergy E T P := by
  rw [freeEnergy_gibbs hT, freeEnergy_eq hT hP]
  refine lt_add_of_pos_right _ (mul_pos hT ?_)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  calc 0 = ∑ n, (P n - gibbs E T n) := by rw [sum_sub_distrib, hP, sum_gibbs, sub_self]
    _ < _ := by
      refine sum_lt_sum (fun n _ => ?_)
        ⟨k, mem_univ k, sub_lt_mul_log_sub (hP₀ k) (gibbs_pos k) hk⟩
      by_cases hn : P n = gibbs E T n
      · simp [hn]
      · exact (sub_lt_mul_log_sub (hP₀ n) (gibbs_pos n) hn).le

end StatisticalPhysics
