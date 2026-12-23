module

public import Caefisica.QuantumMechanics.CanonicalCommutation
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.MeanValue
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

/-- **Only the plane waves have a definite momentum.** -/
theorem eq_planeWave (hħ : ħ ≠ 0) {ψ : (Fin 3 → ℝ) → ℂ} (hψ : Differentiable ℝ ψ)
    (h : ∀ j r, momentum ħ j ψ r = p j * ψ r) (r : Fin 3 → ℝ) :
    ψ r = ψ 0 * planeWave ħ p r := by
  have hħ' : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ
  have hpartial : ∀ j r, fderiv ℝ ψ r (axis j) = I / ħ * (p j * ψ r) := by
    intro j r
    rw [← h j r, momentum_eq_fderiv (hψ r)]
    field_simp
  -- Along the line from 0 to `r`, the wave function solves `f' = (i p · r / ħ) f`.
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => ψ (s • r))
      (I / ħ * (p ⬝ᵥ r : ℝ) * ψ (s • r)) s := by
    intro s
    refine ((hψ (s • r)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_id s).smul_const r)).congr_deriv ?_
    have hr : r = ∑ j, r j • axis j := by
      ext k
      simp [axis, Finset.sum_apply, Pi.single_apply]
    rw [one_smul]
    conv_lhs => rw [hr, map_sum]
    simp only [map_smul, hpartial, ← hr]
    simp only [dotProduct, ofReal_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_smul, ofReal_mul]
    ring
  have hzero : ∀ s : ℝ, HasDerivAt
      (fun s : ℝ => ψ (s • r) * exp (-(I / ħ * (p ⬝ᵥ r : ℝ)) * s)) 0 s := by
    intro s
    have he := ((ofRealCLM.hasDerivAt (x := s)).const_mul (-(I / ħ * (p ⬝ᵥ r : ℝ)))).cexp
    refine ((hline s).mul he).congr_deriv ?_
    simp
    ring
  have hconst := is_const_of_deriv_eq_zero (fun s => (hzero s).differentiableAt)
    (fun s => (hzero s).deriv) 1 0
  simp only [one_smul, zero_smul, ofReal_one, mul_one, ofReal_zero, mul_zero, exp_zero] at hconst
  rw [← hconst, planeWave, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

end QuantumMechanics
