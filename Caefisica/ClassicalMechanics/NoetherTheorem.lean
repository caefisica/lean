module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Noether's theorem

A symmetry of the Lagrangian gives a conserved quantity. Symmetry in time gives
the energy, and a coordinate that the Lagrangian does not contain gives its
conjugate momentum. The damped oscillator has a conserved quantity as well.

The Lagrangian `L (q, v, t)` takes the coordinates `q` and the velocities `v` in
a normed space `E`, for example `Fin n → ℝ`.
-/

@[expose] public section

namespace ClassicalMechanics

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∂L/∂q`, as a linear function of the displacement. -/
noncomputable def force (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp (inl ℝ E (E × ℝ))

/-- The conjugate momentum `p = ∂L/∂v`, as a linear function of the velocity. -/
noncomputable def momentum (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp ((inr ℝ E (E × ℝ)).comp (inl ℝ E ℝ))

/-- `∂L/∂t`. -/
noncomputable def timeDeriv (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : ℝ :=
  fderiv ℝ L z (0, 0, 1)

/-- The Jacobi integral `h = p · v - L`. -/
noncomputable def energy (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : ℝ :=
  momentum L z z.2.1 - L z

/-- The curve `q`, with velocity `v`, satisfies Lagrange's equations
`d/dt (∂L/∂v) = ∂L/∂q`. -/
structure IsMotion (L : E × E × ℝ → ℝ) (q v : ℝ → E) : Prop where
  hasDerivAt : ∀ t, HasDerivAt q (v t) t
  differentiable : Differentiable ℝ v
  lagrange : ∀ t, HasDerivAt (fun s => momentum L (q s, v s, s)) (force L (q t, v t, t)) t

theorem fderiv_apply_eq (L : E × E × ℝ → ℝ) (z : E × E × ℝ) (a b : E) (c : ℝ) :
    fderiv ℝ L z (a, b, c) = force L z a + momentum L z b + c * timeDeriv L z := by
  have : (a, b, c) = (a, (0 : E × ℝ)) + (0, b, 0) + c • ((0 : E), (0 : E), (1 : ℝ)) := by simp
  rw [this, map_add, map_add, map_smul]
  simp [force, momentum, timeDeriv]

variable {L : E × E × ℝ → ℝ} {q v : ℝ → E}

/-- Along a motion, `dh/dt = -∂L/∂t`. -/
theorem IsMotion.hasDerivAt_energy (hL : Differentiable ℝ L) (h : IsMotion L q v) (t : ℝ) :
    HasDerivAt (fun s => energy L (q s, v s, s)) (-timeDeriv L (q t, v t, t)) t := by
  have hv := (h.differentiable t).hasDerivAt
  have hz : HasDerivAt (fun s => (q s, v s, s)) (v t, deriv v t, 1) t :=
    (h.hasDerivAt t).prodMk (hv.prodMk (hasDerivAt_id t))
  have hLt := (hL (q t, v t, t)).hasFDerivAt.comp_hasDerivAt t hz
  refine (((h.lagrange t).clm_apply hv).sub hLt).congr_deriv ?_
  rw [fderiv_apply_eq]
  ring

/-- **Energy is conserved** when the Lagrangian does not depend on time. -/
theorem IsMotion.energy_eq (hL : Differentiable ℝ L) (h : IsMotion L q v)
    (ht : ∀ z, timeDeriv L z = 0) (s t : ℝ) :
    energy L (q s, v s, s) = energy L (q t, v t, t) :=
  is_const_of_deriv_eq_zero (fun t => (h.hasDerivAt_energy hL t).differentiableAt)
    (fun t => by rw [(h.hasDerivAt_energy hL t).deriv, ht, neg_zero]) s t

/-- **The momentum of a cyclic coordinate is conserved.** The Lagrangian does not
change in the direction `w`. -/
theorem IsMotion.momentum_eq (h : IsMotion L q v) {w : E}
    (hw : ∀ z, force L z w = 0) (s t : ℝ) :
    momentum L (q s, v s, s) w = momentum L (q t, v t, t) w := by
  have hd (t : ℝ) : HasDerivAt (fun s => momentum L (q s, v s, s) w) 0 t :=
    ((h.lagrange t).clm_apply (hasDerivAt_const t w)).congr_deriv (by simp [hw])
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

/-- **Noether's theorem.** The transformation is `t' = t + ε X` and `q' = q + ε ψ`,
with `X` and `ψ` taken along the motion. The hypothesis `hinv` says that `L dt`
does not change to first order in `ε`. -/
theorem IsMotion.noether (hL : Differentiable ℝ L) (h : IsMotion L q v)
    {X X' : ℝ → ℝ} {ψ ψ' : ℝ → E} (hX : ∀ t, HasDerivAt X (X' t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hinv : ∀ t, fderiv ℝ L (q t, v t, t) (ψ t, ψ' t - X' t • v t, X t)
      + L (q t, v t, t) * X' t = 0) (s t : ℝ) :
    momentum L (q s, v s, s) (X s • v s - ψ s) - L (q s, v s, s) * X s =
      momentum L (q t, v t, t) (X t • v t - ψ t) - L (q t, v t, t) * X t := by
  have hd (t : ℝ) : HasDerivAt (fun s => energy L (q s, v s, s) * X s
      - momentum L (q s, v s, s) (ψ s)) 0 t := by
    refine (((h.hasDerivAt_energy hL t).mul (hX t)).sub
      ((h.lagrange t).clm_apply (hψ t))).congr_deriv ?_
    have := hinv t
    rw [fderiv_apply_eq, map_sub, map_smul, smul_eq_mul] at this
    rw [energy]
    linear_combination -this
  have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t
  simp only [energy] at this
  simp only [map_sub, map_smul, smul_eq_mul]
  linear_combination this

/-- **The conserved quantity of the damped oscillator** `x'' + γ x' + ω² x = 0`. -/
theorem damped_oscillator_eq {m γ ω : ℝ} {x v : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-γ * v t - ω ^ 2 * x t) t) (s t : ℝ) :
    Real.exp (γ * s) * (m * v s ^ 2 / 2 + m * ω ^ 2 / 2 * x s ^ 2 + m * γ / 2 * (x s * v s)) =
      Real.exp (γ * t) *
        (m * v t ^ 2 / 2 + m * ω ^ 2 / 2 * x t ^ 2 + m * γ / 2 * (x t * v t)) := by
  have hd (t : ℝ) : HasDerivAt (fun s => Real.exp (γ * s) *
      (m * v s ^ 2 / 2 + m * ω ^ 2 / 2 * x s ^ 2 + m * γ / 2 * (x s * v s))) 0 t := by
    refine (((hasDerivAt_id t).const_mul γ).exp.mul
      ((((((hv t).pow 2).const_mul m).div_const 2).add (((hx t).pow 2).const_mul _)).add
        (((hx t).mul (hv t)).const_mul _))).congr_deriv ?_
    simp
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

end ClassicalMechanics
