module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

/-!
# The quanta shared by independent oscillators

`N` distinguishable oscillators of the same frequency share `k` quanta in
`multichoose N k` ways, which is `(N + k - 1)! / (k! (N - 1)!)`. In thermal
equilibrium an oscillator has `n` quanta with probability `(1 - x) xⁿ`, where
`x = exp (-ħω / k_B T)`. The total is then `k` with probability
`multichoose N k (1 - x)ᴺ xᵏ`.
-/

@[expose] public section

namespace StatisticalPhysics

open Finset

/-- The ways in which `N` oscillators share `k` quanta. -/
noncomputable def configurations (N k : ℕ) : Finset (Fin N →₀ ℕ) := finsuppAntidiag univ k

theorem mem_configurations {N k : ℕ} {n : Fin N →₀ ℕ} :
    n ∈ configurations N k ↔ ∑ i, n i = k := by
  simp [configurations, mem_finsuppAntidiag]

theorem card_configurations (N k : ℕ) : #(configurations N k) = N.multichoose k := by
  simp [configurations, card_finsuppAntidiag_nat_eq_multichoose]

/-- The probability of a configuration, the product of those of its oscillators. -/
noncomputable def configurationProbability {N : ℕ} (x : ℝ) (n : Fin N →₀ ℕ) : ℝ :=
  ∏ i, (1 - x) * x ^ n i

/-- The probability that the oscillators have `k` quanta in total. -/
noncomputable def totalProbability (N : ℕ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ n ∈ configurations N k, configurationProbability x n

/-- **The distribution of the total**, `multichoose N k (1 - x)ᴺ xᵏ`. -/
theorem totalProbability_eq (N : ℕ) (x : ℝ) (k : ℕ) :
    totalProbability N x k = N.multichoose k * ((1 - x) ^ N * x ^ k) := by
  have h (n) (hn : n ∈ configurations N k) :
      configurationProbability x n = (1 - x) ^ N * x ^ k := by
    rw [configurationProbability, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
      prod_pow_eq_pow_sum, mem_configurations.mp hn]
  rw [totalProbability, sum_congr rfl h, sum_const, card_configurations, nsmul_eq_mul]

/-- Three oscillators have fewer than three quanta with probability
`(1 - x)³ (1 + 3x + 6x²)`: two quanta can be shared in six ways. -/
theorem sum_totalProbability_three (x : ℝ) :
    ∑ k ∈ range 3, totalProbability 3 x k = (1 - x) ^ 3 * (1 + 3 * x + 6 * x ^ 2) := by
  have h1 : Nat.multichoose 3 1 = 3 := by rw [Nat.multichoose_eq]; rfl
  have h2 : Nat.multichoose 3 2 = 6 := by rw [Nat.multichoose_eq]; rfl
  simp only [totalProbability_eq, sum_range_succ, range_zero, sum_empty, Nat.multichoose_zero_right,
    h1, h2]
  push_cast
  ring

end StatisticalPhysics
