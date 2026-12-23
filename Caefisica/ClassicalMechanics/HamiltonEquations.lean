module

public import Caefisica.ClassicalMechanics.NoetherTheorem

/-!
# Hamilton's equations

The Hamiltonian is the Legendre transform of the Lagrangian. A motion that
satisfies Lagrange's equations satisfies Hamilton's equations, and the
Hamiltonian is conserved when it does not depend on time.

The momentum `p` is a linear function of the velocity, so `p v` is `∑ pᵢ vᵢ`.
-/

@[expose] public section

namespace ClassicalMechanics

open Calculus ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### The Legendre transform -/

/-- `V (q, p, t)` is the velocity whose conjugate momentum is `p`. -/
def IsVelocity (L : E × E × ℝ → ℝ) (V : E × (E →L[ℝ] ℝ) × ℝ → E) : Prop :=
  ∀ q p t, momentum L (q, V (q, p, t), t) = p

/-- `H (q, p, t) = p v - L (q, v, t)`, where `v = V (q, p, t)` is the velocity
written in terms of the momentum. -/
def hamiltonian (L : E × E × ℝ → ℝ) (V : E × (E →L[ℝ] ℝ) × ℝ → E) :
    E × (E →L[ℝ] ℝ) × ℝ → ℝ :=
  fun (q, p, t) => p (V (q, p, t)) - L (q, V (q, p, t), t)

variable {L : E × E × ℝ → ℝ} {V : E × (E →L[ℝ] ℝ) × ℝ → E}

/-- `dH = v dp - (∂L/∂q) dq - (∂L/∂t) dt`. The terms in `dv` are
`p dv - (∂L/∂v) dv`, and they cancel. -/
theorem fderiv_hamiltonian (hL : Differentiable ℝ L) (hV : Differentiable ℝ V)
    (hvelocity : IsVelocity L V) (q : E) (p : E →L[ℝ] ℝ) (t : ℝ)
    (dq : E) (dp : E →L[ℝ] ℝ) (dt : ℝ) :
    fderiv ℝ (hamiltonian L V) (q, p, t) (dq, dp, dt) =
      dp (V (q, p, t)) - force L (q, V (q, p, t), t) dq
        - dt * timeDeriv L (q, V (q, p, t), t) := by
  set y := (q, p, t)
  have hq := hasFDerivAt_fst (𝕜 := ℝ) (p := y)
  have hp := (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).fst
  have ht := (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).snd
  have hv := (hV y).hasFDerivAt
  have hLy := (hL (q, V y, t)).hasFDerivAt.comp y (hq.prodMk (hv.prodMk ht))
  have hH : HasFDerivAt (hamiltonian L V) _ y := (hp.clm_apply hv).sub hLy
  rw [hH.fderiv]
  simp [fderiv_apply_eq, y, hvelocity q p t]
  ring

/-! ### The equations -/

/-- The curve `(q, p)` satisfies **Hamilton's equations** `q' = ∂H/∂p` and
`p' = -∂H/∂q`. -/
structure IsHamiltonMotion (H : E × (E →L[ℝ] ℝ) × ℝ → ℝ) (q : ℝ → E) (p : ℝ → E →L[ℝ] ℝ)
    (q' : ℝ → E) (p' : ℝ → E →L[ℝ] ℝ) : Prop where
  hasDerivAt_position : ∀ t, HasDerivAt q (q' t) t
  hasDerivAt_momentum : ∀ t, HasDerivAt p (p' t) t
  velocity_eq : ∀ t dp, dp (q' t) = fderiv ℝ H (q t, p t, t) (0, dp, 0)
  force_eq : ∀ t dq, p' t dq = -fderiv ℝ H (q t, p t, t) (dq, 0, 0)

/-- **Lagrange's equations give Hamilton's.** Along the motion, `p` is the momentum
and `V` gives back the velocity. -/
theorem IsMotion.isHamiltonMotion {q v : ℝ → E} (h : IsMotion L q v) (hL : Differentiable ℝ L)
    (hV : Differentiable ℝ V) (hvelocity : IsVelocity L V) {p : ℝ → E →L[ℝ] ℝ}
    (hp : ∀ t, p t = momentum L (q t, v t, t)) (hv : ∀ t, V (q t, p t, t) = v t) :
    IsHamiltonMotion (hamiltonian L V) q p v fun t => force L (q t, v t, t) where
  hasDerivAt_position := h.hasDerivAt
  hasDerivAt_momentum t := by
    rw [funext hp]
    exact h.lagrange t
  velocity_eq t dp := by simp [fderiv_hamiltonian hL hV hvelocity, hv]
  force_eq t dq := by simp [fderiv_hamiltonian hL hV hvelocity, hv]

/-- `∂H/∂t = -∂L/∂t`. -/
theorem timeDeriv_hamiltonian (hL : Differentiable ℝ L) (hV : Differentiable ℝ V)
    (hvelocity : IsVelocity L V) (q : E) (p : E →L[ℝ] ℝ) (t : ℝ) :
    fderiv ℝ (hamiltonian L V) (q, p, t) (0, 0, 1) = -timeDeriv L (q, V (q, p, t), t) := by
  simp [fderiv_hamiltonian hL hV hvelocity]

/-- **The Hamiltonian is conserved** when it does not depend on time. Along the
motion `dH/dt = (∂H/∂q) q' + (∂H/∂p) p' = -p' q' + p' q' = 0`. -/
theorem IsHamiltonMotion.hamiltonian_eq {H : E × (E →L[ℝ] ℝ) × ℝ → ℝ} {q q' : ℝ → E}
    {p p' : ℝ → E →L[ℝ] ℝ} (h : IsHamiltonMotion H q p q' p') (hH : Differentiable ℝ H)
    (htime : ∀ y, fderiv ℝ H y (0, 0, 1) = 0) (s t : ℝ) :
    H (q s, p s, s) = H (q t, p t, t) := by
  refine eq_of_hasDerivAt_zero (f := fun t => H (q t, p t, t)) (fun t => ?_) s t
  have hpath : HasDerivAt (fun s => (q s, p s, s)) (q' t, p' t, 1) t :=
    (h.hasDerivAt_position t).prodMk ((h.hasDerivAt_momentum t).prodMk (hasDerivAt_id t))
  refine ((hH (q t, p t, t)).hasFDerivAt.comp_hasDerivAt t hpath).congr_deriv ?_
  have hsplit : (q' t, p' t, (1 : ℝ)) = (q' t, 0, 0) + (0, p' t, 0) + (0, 0, 1) := by simp
  rw [hsplit, map_add, map_add, htime, ← h.velocity_eq, h.force_eq]
  ring

end ClassicalMechanics
