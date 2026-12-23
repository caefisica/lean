module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The tight-binding chain

An electron lives on a chain of atoms a distance `a` apart. It has energy `E₀` on
each atom and hops to the two neighbors with amplitude `-B`. Bloch waves are
eigenstates, with energy `E₀ - 2B cos(ka)`.

In a simple cubic crystal there is one cosine for each axis.
-/

@[expose] public section

namespace SolidState

open Complex

/-- A chain with on-site energy `E₀`, hopping amplitude `B` and spacing `a`. -/
structure TightBindingChain where
  E₀ : ℝ
  B : ℝ
  a : ℝ

namespace TightBindingChain

variable (c : TightBindingChain)

/-- The Hamiltonian, acting on the amplitude `ψ n` at each atom `n`. -/
noncomputable def hamiltonian (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  c.E₀ * ψ n - c.B * (ψ (n + 1) + ψ (n - 1))

/-- The Bloch wave with wave number `k`. -/
noncomputable def blochWave (k : ℝ) (n : ℤ) : ℂ := exp (k * c.a * n * I)

/-- The energy of the band. -/
noncomputable def energy (k : ℝ) : ℝ := c.E₀ - 2 * c.B * Real.cos (k * c.a)

/-- Moving one atom forward multiplies the wave by the phase `e^{ika}`. -/
theorem blochWave_add_one (k : ℝ) (n : ℤ) :
    c.blochWave k (n + 1) = exp (k * c.a * I) * c.blochWave k n := by
  rw [blochWave, blochWave, ← exp_add]
  push_cast
  ring_nf

theorem blochWave_sub_one (k : ℝ) (n : ℤ) :
    c.blochWave k (n - 1) = exp (-(k * c.a) * I) * c.blochWave k n := by
  rw [blochWave, blochWave, ← exp_add]
  push_cast
  ring_nf

/-- **A Bloch wave is an eigenstate** of the Hamiltonian. -/
theorem hamiltonian_blochWave (k : ℝ) (n : ℤ) :
    c.hamiltonian (c.blochWave k) n = c.energy k * c.blochWave k n := by
  have h : exp (k * c.a * I) + exp (-(k * c.a) * I) = 2 * cos (k * c.a) :=
    (two_cos _).symm
  rw [hamiltonian, blochWave_add_one, blochWave_sub_one, ← add_mul, h, energy]
  push_cast
  ring

/-- Values of `k` that differ by `2π/a` have the same energy, so the first
Brillouin zone is enough. -/
theorem energy_periodic (ha : c.a ≠ 0) : c.energy.Periodic (2 * Real.pi / c.a) := by
  intro k
  rw [energy, energy, add_mul, div_mul_cancel₀ _ ha, Real.cos_add_two_pi]

/-- The band lies between `E₀ - 2B` and `E₀ + 2B`. The next two theorems show
that it reaches both, so its width is `4B`. -/
theorem energy_mem_Icc (hB : 0 ≤ c.B) (k : ℝ) :
    c.energy k ∈ Set.Icc (c.E₀ - 2 * c.B) (c.E₀ + 2 * c.B) := by
  constructor <;> rw [energy] <;>
    nlinarith [Real.neg_one_le_cos (k * c.a), Real.cos_le_one (k * c.a)]

theorem energy_zero : c.energy 0 = c.E₀ - 2 * c.B := by
  simp [energy]

theorem energy_zone_boundary (ha : c.a ≠ 0) :
    c.energy (Real.pi / c.a) = c.E₀ + 2 * c.B := by
  rw [energy, div_mul_cancel₀ _ ha, Real.cos_pi]
  ring

end TightBindingChain

end SolidState
