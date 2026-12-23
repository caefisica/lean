module

public import Caefisica.Calculus.ZeroDerivative
public import Caefisica.QuantumMechanics.CanonicalCommutation
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination

/-!
# The states of definite momentum are plane waves

A wave function is an eigenfunction of the three components of the momentum, with
eigenvalue `p`, exactly when it is a multiple of `exp (i p · r / ħ)`.
-/

@[expose] public section

namespace QuantumMechanics

open Complex Matrix

/-- The plane wave `exp (i p · r / ħ)`. -/
noncomputable def planeWave (ħ : ℝ) (p r : Fin 3 → ℝ) : ℂ := exp (I / ħ * (p ⬝ᵥ r : ℝ))

variable {ħ : ℝ} {p : Fin 3 → ℝ}

theorem hasFDerivAt_planeWave (r : Fin 3 → ℝ) :
    HasFDerivAt (planeWave ħ p)
      (planeWave ħ p r • (I / ħ : ℂ) • ofRealCLM.comp
        (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) r := by
  have h : HasFDerivAt (fun r : Fin 3 → ℝ => ((p ⬝ᵥ r : ℝ) : ℂ)) (ofRealCLM.comp
      (∑ i, p i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) r := by
    convert (ofRealCLM.comp (∑ i, p i •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).hasFDerivAt using 1
    ext r
    simp [dotProduct]
  exact (h.const_mul (I / ħ : ℂ)).cexp

/-- A plane wave has momentum `p`. -/
theorem momentum_planeWave (hħ : ħ ≠ 0) (j : Fin 3) (r : Fin 3 → ℝ) :
    momentum ħ j (planeWave ħ p) r = p j * planeWave ħ p r := by
  have h := hasFDerivAt_planeWave (ħ := ħ) (p := p) r
  have : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ
  rw [momentum_eq_fderiv h.differentiableAt, h.fderiv]
  simp [axis, Pi.single_apply]
  field_simp
  linear_combination -(planeWave ħ p r * p j) * I_sq

/-! ### There are no other states of definite momentum -/

/-- The only solutions of `f' = a f` are the multiples of `exp (a s)`, because
`f exp (-a s)` is constant. -/
theorem eq_mul_exp {f : ℝ → ℂ} {a : ℂ} (hf : ∀ s, HasDerivAt f (a * f s) s) (s : ℝ) :
    f s = f 0 * exp (a * s) := by
  have hzero (s : ℝ) : HasDerivAt (fun s : ℝ => f s * exp (-a * s)) 0 s := by
    have hexp := ((ofRealCLM.hasDerivAt (x := s)).const_mul (-a)).cexp
    refine ((hf s).mul hexp).congr_deriv ?_
    simp
    ring
  have hconst : f s * exp (-a * s) = f 0 := by
    simpa using Calculus.eq_of_hasDerivAt_zero hzero s 0
  rw [← hconst, mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, mul_one]

/-- The differential of a state of momentum `p` is `dψ = (i / ħ) (p · dr) ψ`. -/
theorem fderiv_of_momentum (hħ : ħ ≠ 0) {ψ : (Fin 3 → ℝ) → ℂ} {r : Fin 3 → ℝ}
    (hψ : DifferentiableAt ℝ ψ r) (h : ∀ j, momentum ħ j ψ r = p j * ψ r) (dr : Fin 3 → ℝ) :
    fderiv ℝ ψ r dr = I / ħ * (p ⬝ᵥ dr : ℝ) * ψ r := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ
  have hpartial (j) : fderiv ℝ ψ r (axis j) = I / ħ * (p j * ψ r) := by
    rw [← h j, momentum_eq_fderiv hψ]
    field_simp
  have hdr : dr = ∑ j, dr j • axis j := by
    ext k
    simp [axis, Finset.sum_apply, Pi.single_apply]
  calc fderiv ℝ ψ r dr = ∑ j, dr j • fderiv ℝ ψ r (axis j) := by
        conv_lhs => rw [hdr, map_sum]
        simp only [map_smul]
    _ = ∑ j, I / ħ * (p j * dr j : ℝ) * ψ r := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hpartial, real_smul, ofReal_mul]
        ring
    _ = I / ħ * (p ⬝ᵥ dr : ℝ) * ψ r := by
        rw [dotProduct, ofReal_sum, Finset.mul_sum, Finset.sum_mul]

/-- **Only the plane waves have a definite momentum.** Along the line from the
origin to `r`, the wave function solves `f' = (i p · r / ħ) f`. -/
theorem eq_planeWave (hħ : ħ ≠ 0) {ψ : (Fin 3 → ℝ) → ℂ} (hψ : Differentiable ℝ ψ)
    (h : ∀ j r, momentum ħ j ψ r = p j * ψ r) (r : Fin 3 → ℝ) :
    ψ r = ψ 0 * planeWave ħ p r := by
  have hline (s : ℝ) : HasDerivAt (fun s : ℝ => ψ (s • r))
      (I / ħ * (p ⬝ᵥ r : ℝ) * ψ (s • r)) s := by
    refine ((hψ (s • r)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const r)).congr_deriv ?_
    rw [one_smul, fderiv_of_momentum hħ (hψ _) (fun j => h j _)]
  simpa [planeWave] using eq_mul_exp hline 1

end QuantumMechanics
