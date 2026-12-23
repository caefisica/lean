module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Maxwell's relations

Each thermodynamic potential has a differential such as `dU = T dS - p dV`. Its
second derivatives do not depend on the order, and that ties the derivatives of
the two coefficients together. The four potentials give the four relations.
-/

@[expose] public section

namespace Thermodynamics

open ContinuousLinearMap

/-- The differential of `Φ x y` is `A dx + B dy`. -/
def HasDifferential (Φ A B : ℝ × ℝ → ℝ) : Prop :=
  ∀ z, HasFDerivAt Φ (A z • fst ℝ ℝ ℝ + B z • snd ℝ ℝ ℝ) z

variable {A B S T V p : ℝ × ℝ → ℝ} {x y : ℝ}

/-- If `dΦ = A dx + B dy`, then `∂A/∂y = ∂B/∂x`. -/
theorem HasDifferential.deriv_eq {Φ : ℝ × ℝ → ℝ} (h : HasDifferential Φ A B)
    (hA : DifferentiableAt ℝ A (x, y)) (hB : DifferentiableAt ℝ B (x, y)) :
    deriv (fun y => A (x, y)) y = deriv (fun x => B (x, y)) x := by
  have hAy : HasDerivAt (fun y => A (x, y)) (fderiv ℝ A (x, y) (0, 1)) y :=
    hA.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
  have hBx : HasDerivAt (fun x => B (x, y)) (fderiv ℝ B (x, y) (1, 0)) x :=
    hB.hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
  have hsymm := second_derivative_symmetric h
    ((hA.hasFDerivAt.smul_const (fst ℝ ℝ ℝ)).add (hB.hasFDerivAt.smul_const (snd ℝ ℝ ℝ)))
    (0, 1) (1, 0)
  rw [hAy.deriv, hBx.deriv]
  simpa using hsymm

/-- **First relation.** From `dU = T dS - p dV`, `(∂T/∂V)_S = -(∂p/∂S)_V`. -/
theorem maxwell_internalEnergy {U : ℝ × ℝ → ℝ} {s v : ℝ} (h : HasDifferential U T (-p))
    (hT : DifferentiableAt ℝ T (s, v)) (hp : DifferentiableAt ℝ p (s, v)) :
    deriv (fun v => T (s, v)) v = -deriv (fun s => p (s, v)) s := by
  simpa using h.deriv_eq hT hp.neg

/-- **Second relation.** From `dF = -S dT - p dV`, `(∂S/∂V)_T = (∂p/∂T)_V`. -/
theorem maxwell_helmholtz {F : ℝ × ℝ → ℝ} {t v : ℝ} (h : HasDifferential F (-S) (-p))
    (hS : DifferentiableAt ℝ S (t, v)) (hp : DifferentiableAt ℝ p (t, v)) :
    deriv (fun v => S (t, v)) v = deriv (fun t => p (t, v)) t := by
  simpa using h.deriv_eq hS.neg hp.neg

/-- **Third relation.** From `dH = T dS + V dp`, `(∂T/∂p)_S = (∂V/∂S)_p`. -/
theorem maxwell_enthalpy {H : ℝ × ℝ → ℝ} {s q : ℝ} (h : HasDifferential H T V)
    (hT : DifferentiableAt ℝ T (s, q)) (hV : DifferentiableAt ℝ V (s, q)) :
    deriv (fun q => T (s, q)) q = deriv (fun s => V (s, q)) s :=
  h.deriv_eq hT hV

/-- **Fourth relation.** From `dG = -S dT + V dp`, `-(∂S/∂p)_T = (∂V/∂T)_p`. -/
theorem maxwell_gibbs {G : ℝ × ℝ → ℝ} {t q : ℝ} (h : HasDifferential G (-S) V)
    (hS : DifferentiableAt ℝ S (t, q)) (hV : DifferentiableAt ℝ V (t, q)) :
    -deriv (fun q => S (t, q)) q = deriv (fun t => V (t, q)) t := by
  simpa using h.deriv_eq hS.neg hV

end Thermodynamics
