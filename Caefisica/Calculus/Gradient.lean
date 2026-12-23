module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The gradient

The gradient is the vector of the partial derivatives, `∇f = (∂f/∂x₁, …, ∂f/∂xₙ)`.

* The derivative of `f` in the direction `u` is `∇f · u`.
* Where `∇f ≠ 0`, it is normal to the surface `f = 0`: the velocities of the curves
  on the surface are exactly the vectors perpendicular to `∇f`. They form the
  tangent plane.
-/

@[expose] public section

namespace Calculus

open Matrix Topology

variable {n : ℕ} {f : (Fin n → ℝ) → ℝ} {p : Fin n → ℝ}

/-- The derivative of `f` at `p` in the direction `u`: the limit of
`(f (p + h u) - f p) / h`. -/
noncomputable def directionalDeriv (f : (Fin n → ℝ) → ℝ) (p u : Fin n → ℝ) : ℝ :=
  deriv (fun h : ℝ => f (p + h • u)) 0

/-- The unit vector along the axis `i`. -/
def axis (i : Fin n) : Fin n → ℝ := Pi.single i 1

/-- The vector of the partial derivatives. -/
noncomputable def gradient (f : (Fin n → ℝ) → ℝ) (p : Fin n → ℝ) : Fin n → ℝ :=
  fun i => directionalDeriv f p (axis i)

/-! ### The directional derivative -/

theorem directionalDeriv_eq_fderiv (hf : DifferentiableAt ℝ f p) (u : Fin n → ℝ) :
    directionalDeriv f p u = fderiv ℝ f p u :=
  hf.lineDeriv_eq_fderiv

/-- `u` is the sum of its components along the axes, and the derivative is linear. -/
theorem fderiv_eq_dotProduct (hf : DifferentiableAt ℝ f p) (u : Fin n → ℝ) :
    fderiv ℝ f p u = gradient f p ⬝ᵥ u := by
  have hu : u = ∑ i, u i • axis i := by
    ext j
    simp [axis, Pi.single_apply]
  calc fderiv ℝ f p u = ∑ i, u i * fderiv ℝ f p (axis i) := by
        conv_lhs => rw [hu, map_sum]
        simp only [map_smul, smul_eq_mul]
    _ = gradient f p ⬝ᵥ u := by
        simp only [dotProduct, gradient, directionalDeriv_eq_fderiv hf, mul_comm]

/-- **The directional derivative** is `∇f · u`. -/
theorem directionalDeriv_eq (hf : DifferentiableAt ℝ f p) (u : Fin n → ℝ) :
    directionalDeriv f p u = gradient f p ⬝ᵥ u := by
  rw [directionalDeriv_eq_fderiv hf, fderiv_eq_dotProduct hf]

/-! ### The normal to a surface -/

/-- `v` is the velocity at `p` of a curve on the surface `f = 0`. -/
def IsTangent (f : (Fin n → ℝ) → ℝ) (p v : Fin n → ℝ) : Prop :=
  ∃ r : ℝ → Fin n → ℝ, r 0 = p ∧ (∀ᶠ t in 𝓝 0, f (r t) = 0) ∧ HasDerivAt r v 0

/-- The gradient is perpendicular to every curve on the surface. Along the curve
`f` is always zero, so its derivative `∇f · v` is zero. -/
theorem IsTangent.gradient_dotProduct {v : Fin n → ℝ} (hf : DifferentiableAt ℝ f p)
    (hv : IsTangent f p v) : gradient f p ⬝ᵥ v = 0 := by
  obtain ⟨r, rfl, hsurface, hr⟩ := hv
  have hchain : HasDerivAt (fun t => f (r t)) (fderiv ℝ f (r 0) v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt 0 hr
  have hzero : HasDerivAt (fun t => f (r t)) 0 0 :=
    (hasDerivAt_const 0 0).congr_of_eventuallyEq hsurface
  rw [← fderiv_eq_dotProduct hf]
  exact hchain.unique hzero

/-- Every vector perpendicular to the gradient is the velocity of a curve on the
surface. The implicit function theorem gives the curve: it maps the plane
perpendicular to `∇f` onto the surface, and the curve is the image of a line. -/
theorem isTangent_of_gradient_dotProduct {v : Fin n → ℝ} (hf : ContDiffAt ℝ 1 f p)
    (hp : f p = 0) (hN : gradient f p ≠ 0) (hv : gradient f p ⬝ᵥ v = 0) : IsTangent f p v := by
  have hd : DifferentiableAt ℝ f p := hf.differentiableAt one_ne_zero
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f p) p := hf.hasStrictFDerivAt_fderiv one_ne_zero
  -- Some partial derivative is not zero, so `f` takes every slope along that axis.
  have hsurj : (fderiv ℝ f p).range = ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hN
    have hi' : fderiv ℝ f p (axis i) ≠ 0 := by
      rwa [gradient, directionalDeriv_eq_fderiv hd] at hi
    refine LinearMap.range_eq_top.mpr fun y => ⟨(y / fderiv ℝ f p (axis i)) • axis i, ?_⟩
    simp [hi']
  let w : (fderiv ℝ f p).ker := ⟨v, by simpa [fderiv_eq_dotProduct hd] using hv⟩
  let φ : (fderiv ℝ f p).ker → Fin n → ℝ := hstrict.implicitFunction f _ hsurj (f p)
  have hline : HasDerivAt (fun t : ℝ => t • w) w 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
  refine ⟨fun t => φ (t • w), ?_, ?_, ?_⟩
  · simp [φ]
  · have hφ : ∀ᶠ k in 𝓝 0, f (φ k) = f p :=
      (hstrict.map_implicitFunction_eq hsurj).curry_nhds.self_of_nhds
    have hw : Filter.Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      simpa using hline.continuousAt.tendsto
    simpa [hp] using hw.eventually hφ
  · have hφ : HasFDerivAt φ (fderiv ℝ f p).ker.subtypeL ((0 : ℝ) • w) := by
      simpa using (hstrict.to_implicitFunction hsurj).hasFDerivAt
    exact hφ.comp_hasDerivAt 0 hline

/-- **The gradient is normal to the surface** `f = 0`. The tangent plane at `p` is
the plane perpendicular to `∇f`. -/
theorem isTangent_iff {v : Fin n → ℝ} (hf : ContDiffAt ℝ 1 f p) (hp : f p = 0)
    (hN : gradient f p ≠ 0) : IsTangent f p v ↔ gradient f p ⬝ᵥ v = 0 :=
  ⟨fun hv => hv.gradient_dotProduct (hf.differentiableAt one_ne_zero),
    isTangent_of_gradient_dotProduct hf hp hN⟩

end Calculus
