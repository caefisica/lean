module

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The diffraction condition

A crystal scatters a wave from `k` to `k - G`, where `G` is a reciprocal lattice
vector. Elastic scattering keeps the length of the wave vector. That happens
exactly when `k` lies on the plane that bisects `G`, which is a boundary of a
Brillouin zone.
-/

@[expose] public section

namespace SolidState

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V]

/-- **The diffraction condition**, `2 k · G = G²`. -/
theorem norm_sub_eq_norm_iff [InnerProductSpace ℝ V] (k G : V) :
    ‖k - G‖ = ‖k‖ ↔ 2 * ⟪k, G⟫ = ‖G‖ ^ 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro h <;> linarith

/-- A wave with `k < G/2` is never diffracted by `G`. -/
theorem norm_sub_ne_norm {k G : V} (h : 2 * ‖k‖ < ‖G‖) : ‖k - G‖ ≠ ‖k‖ := by
  intro hk
  have := norm_sub_norm_le G k
  rw [norm_sub_rev, hk] at this
  linarith

end SolidState
