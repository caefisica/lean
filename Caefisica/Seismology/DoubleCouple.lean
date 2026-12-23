module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The moment tensor of a fault

A fault of unit normal `n` that slips along the unit vector `d` has the moment
tensor `M₀ (n dᵀ + d nᵀ)`. Its principal axes are `n + d` (T), `n - d` (P) and
`n × d` (B), with values `M₀`, `-M₀` and `0`. Swapping `n` and `d` leaves the same
tensor, so the waves alone cannot tell the fault from the plane perpendicular to
the slip.
-/

@[expose] public section

namespace Seismology

open Matrix

/-- The moment tensor of a fault of normal `n` and slip `d`. -/
def momentTensor (M₀ : ℝ) (n d : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  M₀ • (vecMulVec n d + vecMulVec d n)

/-- The tensor applied to a vector is `M₀ [n (d · v) + d (n · v)]`. -/
theorem momentTensor_mulVec (M₀ : ℝ) (n d v : Fin 3 → ℝ) :
    momentTensor M₀ n d *ᵥ v = M₀ • ((d ⬝ᵥ v) • n + (n ⬝ᵥ v) • d) := by
  ext i
  fin_cases i <;>
    simp [momentTensor, mulVec, dotProduct, vecMulVec_apply, Fin.sum_univ_three] <;> ring

/-- **The fault and the auxiliary plane give the same tensor.** -/
theorem momentTensor_comm (M₀ : ℝ) (n d : Fin 3 → ℝ) :
    momentTensor M₀ n d = momentTensor M₀ d n := by
  rw [momentTensor, momentTensor, add_comm]

variable {n d : Fin 3 → ℝ}

/-- **The T axis** has the value `M₀`. -/
theorem momentTensor_mulVec_add (M₀ : ℝ) (hn : n ⬝ᵥ n = 1) (hd : d ⬝ᵥ d = 1)
    (hnd : n ⬝ᵥ d = 0) : momentTensor M₀ n d *ᵥ (n + d) = M₀ • (n + d) := by
  have hdn : d ⬝ᵥ n = 0 := by rwa [dotProduct_comm]
  simp [momentTensor_mulVec, dotProduct_add, hn, hd, hnd, hdn]

/-- **The P axis** has the value `-M₀`. -/
theorem momentTensor_mulVec_sub (M₀ : ℝ) (hn : n ⬝ᵥ n = 1) (hd : d ⬝ᵥ d = 1)
    (hnd : n ⬝ᵥ d = 0) : momentTensor M₀ n d *ᵥ (n - d) = -M₀ • (n - d) := by
  have hdn : d ⬝ᵥ n = 0 := by rwa [dotProduct_comm]
  rw [momentTensor_mulVec, dotProduct_sub, dotProduct_sub, hn, hd, hnd, hdn]
  module

/-- **The B axis** has the value `0`. -/
theorem momentTensor_mulVec_cross (M₀ : ℝ) (n d : Fin 3 → ℝ) :
    momentTensor M₀ n d *ᵥ (n ⨯₃ d) = 0 := by
  simp [momentTensor_mulVec]

/-- **Slip does not change the volume**: the trace is zero. -/
theorem trace_momentTensor (M₀ : ℝ) (hnd : n ⬝ᵥ d = 0) : (momentTensor M₀ n d).trace = 0 := by
  have hdn : d ⬝ᵥ n = 0 := by rwa [dotProduct_comm]
  simp [momentTensor, trace_vecMulVec, hnd, hdn]

end Seismology
