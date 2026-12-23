module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Position and momentum

Operators act on wave functions `ψ` of the position in space. The position
operator multiplies by a coordinate, and the momentum operator is
`(ħ / i) ∂/∂xⱼ`.

* Momentum generates the translations.
* `[xᵢ, pⱼ] = i ħ δᵢⱼ`.
* Two components of the momentum commute.
-/

@[expose] public section

namespace QuantumMechanics

open Complex

/-- The unit vector along the axis `j`. -/
def axis (j : Fin 3) : Fin 3 → ℝ := Pi.single j 1

/-- The position operator `xᵢ`. -/
noncomputable def position (i : Fin 3) (ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) : ℂ := r i * ψ r

/-- The momentum operator `pⱼ = (ħ / i) ∂/∂xⱼ`. -/
noncomputable def momentum (ħ : ℝ) (j : Fin 3) (ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) : ℂ :=
  ħ / I * lineDeriv ℝ ψ r (axis j)

/-- The translation operator, which moves the state by `a`. -/
def translate (a : Fin 3 → ℝ) (ψ : (Fin 3 → ℝ) → ℂ) (r : Fin 3 → ℝ) : ℂ := ψ (r - a)

variable {ħ : ℝ} {ψ : (Fin 3 → ℝ) → ℂ} {r : Fin 3 → ℝ}

theorem momentum_eq_fderiv (hψ : DifferentiableAt ℝ ψ r) (j : Fin 3) :
    momentum ħ j ψ r = ħ / I * fderiv ℝ ψ r (axis j) := by
  rw [momentum, hψ.lineDeriv_eq_fderiv]

/-- **Momentum generates the translations.** A short translation by `s` along the
axis `j` changes the state at the rate `-(i / ħ) pⱼ ψ`. -/
theorem hasDerivAt_translate (hħ : ħ ≠ 0) (hψ : DifferentiableAt ℝ ψ r) (j : Fin 3) :
    HasDerivAt (fun s : ℝ => translate (s • axis j) ψ r) (-(I / ħ) * momentum ħ j ψ r) 0 := by
  have hline : HasDerivAt (fun s : ℝ => r - s • axis j) (-axis j) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (axis j)).const_sub r
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ r) (r - (0 : ℝ) • axis j) := by
    simpa using hψ.hasFDerivAt
  refine (hψ'.comp_hasDerivAt (0 : ℝ) hline).congr_deriv ?_
  have : (ħ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hħ
  rw [momentum_eq_fderiv hψ, map_neg]
  field_simp

/-- **The canonical commutation relation**, `[xᵢ, pⱼ] = i ħ δᵢⱼ`. -/
theorem commutator_position_momentum (hψ : DifferentiableAt ℝ ψ r) (i j : Fin 3) :
    position i (momentum ħ j ψ) r - momentum ħ j (position i ψ) r =
      if i = j then I * ħ * ψ r else 0 := by
  have hx : HasFDerivAt (fun r : Fin 3 → ℝ => (r i : ℂ))
      (ofRealCLM.comp (ContinuousLinearMap.proj i)) r :=
    (ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)).hasFDerivAt
  have hxψ : HasFDerivAt (position i ψ) _ r := hx.mul hψ.hasFDerivAt
  rw [momentum_eq_fderiv hxψ.differentiableAt, hxψ.fderiv, position, momentum_eq_fderiv hψ]
  by_cases h : i = j
  · subst h
    simp [axis]
    ring
  · simp [axis, h]
    ring

/-- **Two components of the momentum commute.** -/
theorem momentum_comm (hψ : ContDiff ℝ 2 ψ) (i j : Fin 3) :
    momentum ħ i (momentum ħ j ψ) r = momentum ħ j (momentum ħ i ψ) r := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hd' : DifferentiableAt ℝ (fderiv ℝ ψ) r :=
    (hψ.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) r
  have key : ∀ i j, momentum ħ i (momentum ħ j ψ) r =
      ħ / I * (ħ / I * fderiv ℝ (fderiv ℝ ψ) r (axis i) (axis j)) := by
    intro i j
    have hfun : momentum ħ j ψ = fun r => ħ / I * fderiv ℝ ψ r (axis j) :=
      funext fun r => momentum_eq_fderiv (hd r) j
    have hm : HasFDerivAt (fun r => (ħ / I : ℂ) * fderiv ℝ ψ r (axis j)) _ r :=
      ((hd'.hasFDerivAt.clm_apply (hasFDerivAt_const (axis j) r)).const_mul (ħ / I : ℂ))
    rw [hfun, momentum_eq_fderiv hm.differentiableAt, hm.fderiv]
    simp
  rw [key, key, second_derivative_symmetric (fun r => (hd r).hasFDerivAt) hd'.hasFDerivAt]

end QuantumMechanics
