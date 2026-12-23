module

public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A function with derivative zero is constant

This is how a conservation law is proved: the rate of change of the quantity is
zero, so the quantity has the same value at any two times.
-/

@[expose] public section

namespace Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}

theorem eq_of_hasDerivAt_zero (h : ∀ t, HasDerivAt f 0 t) (s t : ℝ) : f s = f t :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) s t

end Calculus
