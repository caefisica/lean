module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The rotation axes of a crystal

A rotation that preserves a lattice takes each primitive vector to another
lattice vector. Written in the basis of primitive vectors, it is a matrix of
integers. Its trace is then an integer, and `cos φ` can only be `0`, `±1/2` or
`±1`.
-/

@[expose] public section

namespace SolidState

open Matrix Real

/-- The rotation by an angle `φ` about the `z` axis, in orthogonal axes. -/
noncomputable def rotation (φ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![cos φ, -sin φ, 0; sin φ, cos φ, 0; 0, 0, 1]

theorem trace_rotation (φ : ℝ) : (rotation φ).trace = 1 + 2 * cos φ := by
  simp [rotation, Matrix.trace_fin_three]
  ring

variable {φ : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} {M : Matrix (Fin 3) (Fin 3) ℤ}

/-- The columns of `A` are the primitive vectors, and `M` is the rotation in that
basis: `rotation φ * A = A * M` says that each primitive vector goes to an
integer combination of the three. -/
theorem one_add_two_mul_cos_eq_trace (hA : IsUnit A.det)
    (h : rotation φ * A = A * M.map (Int.cast : ℤ → ℝ)) :
    1 + 2 * cos φ = (M.trace : ℝ) := by
  have hM : (M.map (Int.cast : ℤ → ℝ)).trace = (M.trace : ℝ) := by
    simp [Matrix.trace]
  rw [← trace_rotation, ← hM]
  calc (rotation φ).trace = (rotation φ * A * A⁻¹).trace := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
    _ = (A⁻¹ * (A * M.map (Int.cast : ℤ → ℝ))).trace := by
        rw [h, Matrix.trace_mul_comm]
    _ = (M.map (Int.cast : ℤ → ℝ)).trace := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA, Matrix.one_mul]

/-- **The crystallographic restriction.** A rotation that preserves a lattice can
only be by 60°, 90°, 120°, 180° or 360°. -/
theorem crystallographic_restriction (hA : IsUnit A.det)
    (h : rotation φ * A = A * M.map (Int.cast : ℤ → ℝ)) :
    cos φ = -1 ∨ cos φ = -1 / 2 ∨ cos φ = 0 ∨ cos φ = 1 / 2 ∨ cos φ = 1 := by
  have ht := one_add_two_mul_cos_eq_trace hA h
  have h₁ : (-1 : ℤ) ≤ M.trace := by
    have : (-1 : ℝ) ≤ M.trace := by linarith [neg_one_le_cos φ]
    exact_mod_cast this
  have h₂ : M.trace ≤ (3 : ℤ) := by
    have : (M.trace : ℝ) ≤ 3 := by linarith [cos_le_one φ]
    exact_mod_cast this
  generalize M.trace = t at ht h₁ h₂
  interval_cases t <;> norm_num at ht
  · left; linarith
  · right; left; linarith
  · right; right; left; linarith
  · right; right; right; left; linarith
  · right; right; right; right; linarith

/-- No lattice has a fivefold axis. -/
theorem no_fivefold_axis (hA : IsUnit A.det) :
    rotation (2 * (π / 5)) * A ≠ A * M.map (Int.cast : ℤ → ℝ) := by
  intro h
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ √(5 : ℝ) := Real.sqrt_nonneg 5
  have hc : cos (2 * (π / 5)) = (√5 - 1) / 4 := by
    rw [cos_two_mul, cos_pi_div_five]
    nlinarith
  rcases crystallographic_restriction hA h with h | h | h | h | h <;>
    rw [hc] at h <;> nlinarith

end SolidState
