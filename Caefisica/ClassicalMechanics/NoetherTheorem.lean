module

public import Caefisica.Calculus.ZeroDerivative
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Noether's theorem

A symmetry of the Lagrangian gives a conserved quantity. Symmetry in time gives
the energy, and a coordinate that the Lagrangian does not contain gives its
conjugate momentum. The damped oscillator has a conserved quantity as well.

The Lagrangian `L (q, v, t)` takes the coordinates `q` and the velocities `v` in
a normed space `E`, for example `Fin n → ℝ`. Every proof computes the derivative
of the quantity along the motion, and finds zero.
-/

@[expose] public section

namespace ClassicalMechanics

open Calculus ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The derivatives of the Lagrangian -/

/-- `∂L/∂q`, as a linear function of the displacement. -/
noncomputable def force (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp (inl ℝ E (E × ℝ))

/-- The conjugate momentum `p = ∂L/∂v`, as a linear function of the velocity. -/
noncomputable def momentum (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : E →L[ℝ] ℝ :=
  (fderiv ℝ L z).comp ((inr ℝ E (E × ℝ)).comp (inl ℝ E ℝ))

/-- `∂L/∂t`. -/
noncomputable def timeDeriv (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : ℝ :=
  fderiv ℝ L z (0, 0, 1)

/-- `dL = ∂L/∂q dq + ∂L/∂v dv + ∂L/∂t dt`. -/
theorem fderiv_apply_eq (L : E × E × ℝ → ℝ) (z : E × E × ℝ) (dq dv : E) (dt : ℝ) :
    fderiv ℝ L z (dq, dv, dt) = force L z dq + momentum L z dv + dt * timeDeriv L z := by
  have hsplit : (dq, dv, dt) = (dq, (0 : E × ℝ)) + (0, dv, 0) + dt • ((0 : E), (0 : E), (1 : ℝ)) :=
    by simp
  rw [hsplit, map_add, map_add, map_smul]
  simp [force, momentum, timeDeriv]

/-- The Jacobi integral `h = p · v - L`. -/
noncomputable def energy (L : E × E × ℝ → ℝ) (z : E × E × ℝ) : ℝ :=
  momentum L z z.2.1 - L z

/-- The curve `q`, with velocity `v`, satisfies Lagrange's equations
`d/dt (∂L/∂v) = ∂L/∂q`. -/
structure IsMotion (L : E × E × ℝ → ℝ) (q v : ℝ → E) : Prop where
  hasDerivAt : ∀ t, HasDerivAt q (v t) t
  differentiable : Differentiable ℝ v
  lagrange : ∀ t, HasDerivAt (fun s => momentum L (q s, v s, s)) (force L (q t, v t, t)) t

/-! ### Conserved quantities -/

variable {L : E × E × ℝ → ℝ} {q v : ℝ → E}

/-- Along a motion, `dh/dt = -∂L/∂t`. -/
theorem IsMotion.hasDerivAt_energy (hL : Differentiable ℝ L) (h : IsMotion L q v) (t : ℝ) :
    HasDerivAt (fun s => energy L (q s, v s, s)) (-timeDeriv L (q t, v t, t)) t := by
  have hv : HasDerivAt v (deriv v t) t := (h.differentiable t).hasDerivAt
  have hpath : HasDerivAt (fun s => (q s, v s, s)) (v t, deriv v t, 1) t :=
    (h.hasDerivAt t).prodMk (hv.prodMk (hasDerivAt_id t))
  have hpv : HasDerivAt (fun s => momentum L (q s, v s, s) (v s))
      (force L (q t, v t, t) (v t) + momentum L (q t, v t, t) (deriv v t)) t :=
    (h.lagrange t).clm_apply hv
  have hLt : HasDerivAt (fun s => L (q s, v s, s))
      (fderiv ℝ L (q t, v t, t) (v t, deriv v t, 1)) t :=
    (hL (q t, v t, t)).hasFDerivAt.comp_hasDerivAt t hpath
  refine (hpv.sub hLt).congr_deriv ?_
  rw [fderiv_apply_eq]
  ring

/-- **Energy is conserved** when the Lagrangian does not depend on time. -/
theorem IsMotion.energy_eq (hL : Differentiable ℝ L) (h : IsMotion L q v)
    (htime : ∀ z, timeDeriv L z = 0) (s t : ℝ) :
    energy L (q s, v s, s) = energy L (q t, v t, t) :=
  eq_of_hasDerivAt_zero (fun t => by simpa [htime] using h.hasDerivAt_energy hL t) s t

/-- **The momentum of a cyclic coordinate is conserved.** The Lagrangian does not
change in the direction `w`. -/
theorem IsMotion.momentum_eq (h : IsMotion L q v) {w : E}
    (hw : ∀ z, force L z w = 0) (s t : ℝ) :
    momentum L (q s, v s, s) w = momentum L (q t, v t, t) w :=
  eq_of_hasDerivAt_zero (fun t => by
    simpa [hw] using (h.lagrange t).clm_apply (hasDerivAt_const t w)) s t

/-- The quantity that Noether's theorem conserves, `p · (v X - ψ) - L X`, at the
point `z = (q, v, t)`. -/
noncomputable def noetherCharge (L : E × E × ℝ → ℝ) (X : ℝ) (ψ : E) (z : E × E × ℝ) : ℝ :=
  momentum L z (X • z.2.1 - ψ) - L z * X

theorem noetherCharge_eq (X : ℝ) (ψ : E) (z : E × E × ℝ) :
    noetherCharge L X ψ z = energy L z * X - momentum L z ψ := by
  rw [noetherCharge, energy, map_sub, map_smul, smul_eq_mul]
  ring

/-- **Noether's theorem.** The transformation is `t' = t + ε X` and `q' = q + ε ψ`,
with `X` and `ψ` taken along the motion. The hypothesis `hinv` says that `L dt`
does not change to first order in `ε`. -/
theorem IsMotion.noether (hL : Differentiable ℝ L) (h : IsMotion L q v)
    {X X' : ℝ → ℝ} {ψ ψ' : ℝ → E} (hX : ∀ t, HasDerivAt X (X' t) t)
    (hψ : ∀ t, HasDerivAt ψ (ψ' t) t)
    (hinv : ∀ t, fderiv ℝ L (q t, v t, t) (ψ t, ψ' t - X' t • v t, X t)
      + L (q t, v t, t) * X' t = 0) (s t : ℝ) :
    noetherCharge L (X s) (ψ s) (q s, v s, s) = noetherCharge L (X t) (ψ t) (q t, v t, t) := by
  simp only [noetherCharge_eq]
  refine eq_of_hasDerivAt_zero
    (f := fun t => energy L (q t, v t, t) * X t - momentum L (q t, v t, t) (ψ t)) (fun t => ?_) s t
  have henergy := (h.hasDerivAt_energy hL t).mul (hX t)
  have hmomentum := (h.lagrange t).clm_apply (hψ t)
  refine (henergy.sub hmomentum).congr_deriv ?_
  have hinv := hinv t
  rw [fderiv_apply_eq, map_sub, map_smul, smul_eq_mul] at hinv
  rw [energy]
  linear_combination -hinv

/-! ### The damped oscillator -/

/-- `e^{γt} (m v² / 2 + m ω² x² / 2 + m γ x v / 2)`. -/
noncomputable def dampedEnergy (m γ ω x v t : ℝ) : ℝ :=
  Real.exp (γ * t) * (m / 2 * v ^ 2 + m * ω ^ 2 / 2 * x ^ 2 + m * γ / 2 * (x * v))

/-- **The conserved quantity of the damped oscillator** `x'' + γ x' + ω² x = 0`. -/
theorem dampedEnergy_eq {m γ ω : ℝ} {x v : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-γ * v t - ω ^ 2 * x t) t) (s t : ℝ) :
    dampedEnergy m γ ω (x s) (v s) s = dampedEnergy m γ ω (x t) (v t) t := by
  refine eq_of_hasDerivAt_zero (f := fun t => dampedEnergy m γ ω (x t) (v t) t) (fun t => ?_) s t
  have hexp : HasDerivAt (fun t => Real.exp (γ * t)) (Real.exp (γ * t) * γ) t := by
    simpa using ((hasDerivAt_id t).const_mul γ).exp
  have hkinetic := ((hv t).pow 2).const_mul (m / 2)
  have helastic := ((hx t).pow 2).const_mul (m * ω ^ 2 / 2)
  have hmixed := ((hx t).mul (hv t)).const_mul (m * γ / 2)
  refine (hexp.mul ((hkinetic.add helastic).add hmixed)).congr_deriv ?_
  simp
  ring

end ClassicalMechanics
