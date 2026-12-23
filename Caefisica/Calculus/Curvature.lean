module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.LinearCombination

/-!
# The curvature of a curve

The curvature says how fast the direction of a curve turns: `κ = |T'| / |r'|`,
where `T = r' / |r'|` is the unit tangent. The theorem is a formula that needs
only the derivatives of `r`, `κ = |r' × r''| / |r'|³`.

The proof has three steps.

1. `T` has constant length, so `T'` is perpendicular to `T`.
2. The derivative of `r' = |r'| T` is `r'' = |r'|' T + |r'| T'`. The cross product
   with `r'` removes the first term: `r' × r'' = |r'|² (T × T')`.
3. `T` and `T'` are perpendicular and `|T| = 1`, so `|T × T'| = |T'|`.
-/

@[expose] public section

namespace Calculus

open scoped RealInnerProductSpace

/-- Vectors with three real components and the usual length. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The cross product, from its determinant. -/
def cross (u v : Space) : Space :=
  !₂[u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

@[inherit_doc] infixl:74 " ⨯ " => cross

/-- The unit tangent `T = r' / |r'|`. -/
noncomputable def unitTangent (r : ℝ → Space) (t : ℝ) : Space := ‖deriv r t‖⁻¹ • deriv r t

/-- The curvature `κ = |T'| / |r'|`. -/
noncomputable def curvature (r : ℝ → Space) (t : ℝ) : ℝ :=
  ‖deriv (unitTangent r) t‖ / ‖deriv r t‖

/-! ### The cross product -/

/-- Only the part of the second vector that is not along `u` counts. -/
theorem smul_cross_add (a b c : ℝ) (u v : Space) :
    (a • u) ⨯ (b • u + c • v) = (a * c) • (u ⨯ v) := by
  ext i
  fin_cases i <;> simp [cross] <;> ring

/-- Lagrange's identity, `|u × v|² = |u|² |v|² - (u · v)²`. -/
theorem norm_cross_sq (u v : Space) : ‖u ⨯ v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply, Fin.sum_univ_three, cross]
  simp
  ring

theorem norm_cross_of_perpendicular {u v : Space} (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0) :
    ‖u ⨯ v‖ = ‖v‖ := by
  have h : ‖u ⨯ v‖ ^ 2 = ‖v‖ ^ 2 := by simp [norm_cross_sq, hu, huv]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-! ### The unit tangent -/

variable {r : ℝ → Space} {t : ℝ}

theorem norm_unitTangent (h : deriv r t ≠ 0) : ‖unitTangent r t‖ = 1 :=
  norm_smul_inv_norm h

theorem deriv_eq_smul_unitTangent (h : deriv r t ≠ 0) :
    deriv r t = ‖deriv r t‖ • unitTangent r t := by
  rw [unitTangent, smul_inv_smul₀ (norm_ne_zero_iff.mpr h)]

theorem differentiableAt_unitTangent (hr : DifferentiableAt ℝ (deriv r) t) (h : deriv r t ≠ 0) :
    DifferentiableAt ℝ (unitTangent r) t :=
  ((hr.norm ℝ h).inv (norm_ne_zero_iff.mpr h)).smul hr

/-- Step 1: `T · T'` is half the derivative of `T · T = 1`. -/
theorem inner_unitTangent_deriv (hr : DifferentiableAt ℝ (deriv r) t) (h : deriv r t ≠ 0) :
    ⟪unitTangent r t, deriv (unitTangent r) t⟫ = 0 := by
  have hT := (differentiableAt_unitTangent hr h).hasDerivAt
  have hone : (fun s => ⟪unitTangent r s, unitTangent r s⟫) =ᶠ[nhds t] fun _ => 1 := by
    filter_upwards [hr.continuousAt.eventually_ne h] with s hs
    rw [real_inner_self_eq_norm_sq, norm_unitTangent hs, one_pow]
  have hzero := hone.deriv_eq
  rw [(hT.inner ℝ hT).deriv, deriv_const] at hzero
  linarith [real_inner_comm (unitTangent r t) (deriv (unitTangent r) t)]

/-- Step 2, first half: `r'' = |r'|' T + |r'| T'`. -/
theorem deriv_deriv_eq (hr : DifferentiableAt ℝ (deriv r) t) (h : deriv r t ≠ 0) :
    deriv (deriv r) t =
      deriv (fun s => ‖deriv r s‖) t • unitTangent r t +
        ‖deriv r t‖ • deriv (unitTangent r) t := by
  have hproduct : deriv r =ᶠ[nhds t] fun s => ‖deriv r s‖ • unitTangent r s := by
    filter_upwards [hr.continuousAt.eventually_ne h] with s hs
    exact deriv_eq_smul_unitTangent hs
  have hspeed := (hr.norm ℝ h).hasDerivAt
  have hT := (differentiableAt_unitTangent hr h).hasDerivAt
  rw [hproduct.deriv_eq, add_comm]
  exact (hspeed.smul hT).deriv

/-- Step 2, second half: `r' × r'' = |r'|² (T × T')`. -/
theorem deriv_cross_deriv_deriv (hr : DifferentiableAt ℝ (deriv r) t) (h : deriv r t ≠ 0) :
    deriv r t ⨯ deriv (deriv r) t =
      ‖deriv r t‖ ^ 2 • (unitTangent r t ⨯ deriv (unitTangent r) t) := by
  rw [deriv_deriv_eq hr h]
  nth_rewrite 1 [deriv_eq_smul_unitTangent h]
  rw [smul_cross_add, sq]

/-- **The curvature formula**, `κ = |r' × r''| / |r'|³`. -/
theorem curvature_eq (hr : DifferentiableAt ℝ (deriv r) t) (h : deriv r t ≠ 0) :
    curvature r t = ‖deriv r t ⨯ deriv (deriv r) t‖ / ‖deriv r t‖ ^ 3 := by
  have hcross : ‖deriv r t ⨯ deriv (deriv r) t‖ = ‖deriv r t‖ ^ 2 * ‖deriv (unitTangent r) t‖ := by
    rw [deriv_cross_deriv_deriv hr h, norm_smul, norm_pow, norm_norm,
      norm_cross_of_perpendicular (norm_unitTangent h) (inner_unitTangent_deriv hr h)]
  have hspeed : ‖deriv r t‖ ≠ 0 := norm_ne_zero_iff.mpr h
  rw [curvature, hcross]
  field_simp

end Calculus
