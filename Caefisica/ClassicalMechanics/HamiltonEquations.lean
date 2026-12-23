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

open ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `H (q, p, t) = p v - L (q, v, t)`, where `v = V (q, p, t)` is the velocity
written in terms of the momentum. -/
def hamiltonian (L : E × E × ℝ → ℝ) (V : E × (E →L[ℝ] ℝ) × ℝ → E)
    (y : E × (E →L[ℝ] ℝ) × ℝ) : ℝ :=
  y.2.1 (V y) - L (y.1, V y, y.2.2)

variable {L : E × E × ℝ → ℝ} {V : E × (E →L[ℝ] ℝ) × ℝ → E}

/-- `dH = v dp - (∂L/∂q) dq - (∂L/∂t) dt`: the terms in `dv` cancel. -/
theorem fderiv_hamiltonian (hL : Differentiable ℝ L) (hV : Differentiable ℝ V)
    (hp : ∀ y, momentum L (y.1, V y, y.2.2) = y.2.1) (y : E × (E →L[ℝ] ℝ) × ℝ)
    (dq : E) (dp : E →L[ℝ] ℝ) (dt : ℝ) :
    fderiv ℝ (hamiltonian L V) y (dq, dp, dt) =
      dp (V y) - force L (y.1, V y, y.2.2) dq - dt * timeDeriv L (y.1, V y, y.2.2) := by
  have h₁ := (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).fst
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (p := y)).snd
  have hVy := (hV y).hasFDerivAt
  have hz := (hasFDerivAt_fst (𝕜 := ℝ) (p := y)).prodMk (hVy.prodMk h₂)
  have hH := (h₁.clm_apply hVy).sub ((hL (y.1, V y, y.2.2)).hasFDerivAt.comp y hz)
  have hH' : HasFDerivAt (hamiltonian L V) _ y := hH
  rw [hH'.fderiv]
  simp [fderiv_apply_eq, hp]
  ring

/-- **Hamilton's equations** follow from Lagrange's: `q' = ∂H/∂p`, `p' = -∂H/∂q`
and `∂H/∂t = -∂L/∂t`. -/
theorem IsMotion.hamilton {q v : ℝ → E} (h : IsMotion L q v) (hL : Differentiable ℝ L)
    (hV : Differentiable ℝ V) (hp : ∀ y, momentum L (y.1, V y, y.2.2) = y.2.1)
    {p : ℝ → E →L[ℝ] ℝ} (hpt : ∀ t, p t = momentum L (q t, v t, t))
    (hvt : ∀ t, V (q t, p t, t) = v t) (t : ℝ) :
    ∃ p' : E →L[ℝ] ℝ, HasDerivAt p p' t ∧
      (∀ dp, dp (v t) = fderiv ℝ (hamiltonian L V) (q t, p t, t) (0, dp, 0)) ∧
      (∀ dq, p' dq = -fderiv ℝ (hamiltonian L V) (q t, p t, t) (dq, 0, 0)) ∧
      fderiv ℝ (hamiltonian L V) (q t, p t, t) (0, 0, 1) = -timeDeriv L (q t, v t, t) := by
  refine ⟨force L (q t, v t, t), ?_, fun dp => ?_, fun dq => ?_, ?_⟩
  · rw [funext hpt]
    exact h.lagrange t
  all_goals
    rw [fderiv_hamiltonian hL hV hp]
    simp [hvt]

/-- **The Hamiltonian is conserved** along Hamilton's equations when it does not
depend on time. -/
theorem hamiltonian_eq {H : E × (E →L[ℝ] ℝ) × ℝ → ℝ} (hH : Differentiable ℝ H)
    {q q' : ℝ → E} {p p' : ℝ → E →L[ℝ] ℝ} (hq : ∀ t, HasDerivAt q (q' t) t)
    (hp : ∀ t, HasDerivAt p (p' t) t)
    (hHp : ∀ t dp, dp (q' t) = fderiv ℝ H (q t, p t, t) (0, dp, 0))
    (hHq : ∀ t dq, p' t dq = -fderiv ℝ H (q t, p t, t) (dq, 0, 0))
    (hHt : ∀ y, fderiv ℝ H y (0, 0, 1) = 0) (s t : ℝ) :
    H (q s, p s, s) = H (q t, p t, t) := by
  have hd (t : ℝ) : HasDerivAt (fun s => H (q s, p s, s)) 0 t := by
    have hz : HasDerivAt (fun s => (q s, p s, s)) (q' t, p' t, 1) t :=
      (hq t).prodMk ((hp t).prodMk (hasDerivAt_id t))
    refine ((hH (q t, p t, t)).hasFDerivAt.comp_hasDerivAt t hz).congr_deriv ?_
    have : (q' t, p' t, (1 : ℝ)) = (q' t, 0, 0) + (0, p' t, 0) + (0, 0, 1) := by simp
    rw [this, map_add, map_add, hHt, ← hHp, hHq]
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) s t

end ClassicalMechanics
