module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Motion under a central force

A central force always points along the position `r`, towards the center or away
from it. Its strength can depend on anything, even on time. Then `r × v` never
changes. So the motion stays in the plane through the center perpendicular to
`r × v`, and the radius sweeps equal areas in equal times, because the areal
velocity is half of `r × v`.
-/

@[expose] public section

namespace AnalyticalMechanics

open Matrix

variable {r v : ℝ → Fin 3 → ℝ} {f : ℝ → ℝ}

/-- The derivative of `r × v` is `r × a`, because `v × v = 0`. -/
theorem hasDerivAt_cross {a : Fin 3 → ℝ} {t : ℝ} (hr : HasDerivAt r (v t) t)
    (hv : HasDerivAt v a t) : HasDerivAt (fun t => r t ⨯₃ v t) (r t ⨯₃ a) t := by
  rw [hasDerivAt_pi] at hr hv ⊢
  intro i
  fin_cases i <;> simp only [cross_apply]
  · exact (((hr 1).mul (hv 2)).sub ((hr 2).mul (hv 1))).congr_deriv (by simp; ring)
  · exact (((hr 2).mul (hv 0)).sub ((hr 0).mul (hv 2))).congr_deriv (by simp; ring)
  · exact (((hr 0).mul (hv 1)).sub ((hr 1).mul (hv 0))).congr_deriv (by simp; ring)

/-- **Angular momentum is conserved.** The acceleration `f t • r t` is that of a
central force. The angular momentum is the mass times `r × v`. -/
theorem cross_eq_cross (hr : ∀ t, HasDerivAt r (v t) t)
    (hv : ∀ t, HasDerivAt v (f t • r t) t) (s t : ℝ) : r t ⨯₃ v t = r s ⨯₃ v s := by
  have h : ∀ t, HasDerivAt (fun t => r t ⨯₃ v t) 0 t := fun t => by
    simpa using hasDerivAt_cross (hr t) (hv t)
  exact is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t s

/-- **The motion stays in a plane**, the one perpendicular to `r × v` at any
chosen time `s`. -/
theorem dotProduct_cross_eq_zero (hr : ∀ t, HasDerivAt r (v t) t)
    (hv : ∀ t, HasDerivAt v (f t • r t) t) (s t : ℝ) : r t ⬝ᵥ (r s ⨯₃ v s) = 0 := by
  rw [← cross_eq_cross hr hv s t, dot_self_cross]

end AnalyticalMechanics
