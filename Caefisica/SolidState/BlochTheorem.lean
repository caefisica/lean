module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Bloch's theorem in one dimension

In a potential with period `a`, moving a solution of the Schrödinger equation by
`a` gives another solution with the same energy. The bounded solutions with that
energy therefore include one of the form `e^{ikx} u(x)`, where `k` is real and
`u` has the period of the potential.
-/

@[expose] public section

namespace SolidState

open Complex Function

/-- The bounded solutions of `-t ψ'' + V ψ = E ψ`, where `t` stands for
`ħ²/2m`. -/
def boundedSolutions (t : ℝ) (V : ℝ → ℝ) (E : ℝ) : Submodule ℂ (ℝ → ℂ) where
  carrier := {ψ | ContDiff ℝ 2 ψ ∧ (∃ C, ∀ x, ‖ψ x‖ ≤ C) ∧
    ∀ x, -t * iteratedDeriv 2 ψ x + V x * ψ x = E * ψ x}
  zero_mem' := by
    refine ⟨contDiff_const, ⟨0, by simp⟩, fun x => ?_⟩
    have h : iteratedDeriv 2 (0 : ℝ → ℂ) x = 0 := by simp
    simp [h]
  add_mem' := by
    rintro ψ χ ⟨hψ, ⟨C, hC⟩, eψ⟩ ⟨hχ, ⟨D, hD⟩, eχ⟩
    refine ⟨hψ.add hχ, ⟨C + D, fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩,
      fun x => ?_⟩
    rw [iteratedDeriv_add hψ.contDiffAt hχ.contDiffAt, Pi.add_apply]
    linear_combination eψ x + eχ x
  smul_mem' := by
    rintro c ψ ⟨hψ, ⟨C, hC⟩, eψ⟩
    refine ⟨contDiff_const.smul hψ, ⟨‖c‖ * C, fun x => ?_⟩, fun x => ?_⟩
    · rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)
    · rw [iteratedDeriv_const_smul hψ.contDiffAt, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      linear_combination c * eψ x

/-- Translation by `a`, as a linear map on functions. -/
def translation (a : ℝ) : (ℝ → ℂ) →ₗ[ℂ] (ℝ → ℂ) := LinearMap.funLeft ℂ ℂ (· + a)

@[simp]
theorem translation_apply (a : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : translation a ψ x = ψ (x + a) := rfl

/-- Moving a solution by one period of the potential gives another solution. -/
theorem translation_mem {t E a : ℝ} {V : ℝ → ℝ} (hV : V.Periodic a) {ψ : ℝ → ℂ}
    (hψ : ψ ∈ boundedSolutions t V E) : translation a ψ ∈ boundedSolutions t V E := by
  obtain ⟨hd, ⟨C, hC⟩, he⟩ := hψ
  refine ⟨hd.comp (contDiff_id.add contDiff_const), ⟨C, fun x => hC (x + a)⟩, fun x => ?_⟩
  have h : iteratedDeriv 2 (translation a ψ) x = iteratedDeriv 2 ψ (x + a) :=
    congrFun (iteratedDeriv_comp_add_const 2 ψ a) x
  rw [h, translation_apply, ← hV x]
  exact he (x + a)

/-- If a bounded function is multiplied by `c` in each period, `c` is a phase. -/
theorem norm_eq_one_of_bounded {a : ℝ} {c : ℂ} {ψ : ℝ → ℂ} (hψ : ψ ≠ 0)
    (hb : ∃ C, ∀ x, ‖ψ x‖ ≤ C) (h : ∀ x, ψ (x + a) = c * ψ x) : ‖c‖ = 1 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hψ
  have hpos : 0 < ‖ψ x₀‖ := norm_pos_iff.mpr hx₀
  have forward : ∀ (n : ℕ) x, ψ (x + n * a) = c ^ n * ψ x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro x
      rw [show x + ((n + 1 : ℕ) : ℝ) * a = x + n * a + a by push_cast; ring, h, ih]
      ring
  apply le_antisymm
  · by_contra! hc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖ψ x₀‖) hc
    have := hC (x₀ + n * a)
    rw [forward, norm_mul, norm_pow] at this
    exact absurd this (not_le.mpr ((div_lt_iff₀ hpos).mp hn))
  · by_contra! hc
    have hCpos : 0 < C := hpos.trans_le (hC x₀)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos hCpos) hc
    have hx : ψ x₀ = c ^ n * ψ (x₀ - n * a) := by rw [← forward, sub_add_cancel]
    have : ‖ψ x₀‖ ≤ ‖c‖ ^ n * C := by
      rw [hx, norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (hC _) (by positivity)
    exact absurd this (not_le.mpr ((lt_div_iff₀ hCpos).mp hn))

/-- **Bloch's theorem.** If there are bounded solutions with energy `E`, one of
them is a plane wave `e^{ikx}` times a function with the period of the potential.

For `t ≠ 0` the equation is of second order, so its solutions form a space of
dimension two. That fact is not proved here: it is the hypothesis
`FiniteDimensional`. -/
theorem exists_bloch_wave {t E a : ℝ} {V : ℝ → ℝ} (ha : a ≠ 0) (hV : V.Periodic a)
    [FiniteDimensional ℂ (boundedSolutions t V E)] [Nontrivial (boundedSolutions t V E)] :
    ∃ (k : ℝ) (u : ℝ → ℂ), u ≠ 0 ∧ u.Periodic a ∧
      (fun x : ℝ => exp (k * x * I) * u x) ∈ boundedSolutions t V E := by
  let T := (translation a).restrict fun ψ (hψ : ψ ∈ boundedSolutions t V E) =>
    translation_mem hV hψ
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨⟨ψ, hmem⟩, hv⟩ := hc.exists_hasEigenvector
  have hψ : ψ ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hT : ∀ x, ψ (x + a) = c * ψ x := fun x =>
    congrFun (congrArg Subtype.val hv.apply_eq_smul) x
  have hphase : exp (c.arg * I) = c := by
    have := norm_mul_exp_arg_mul_I c
    rwa [norm_eq_one_of_bounded hψ hmem.2.1 hT, ofReal_one, one_mul] at this
  have hwave : (fun x : ℝ => exp ((c.arg / a : ℝ) * x * I) *
      (exp (-((c.arg / a : ℝ) * x * I)) * ψ x)) = ψ := by
    funext x
    rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  refine ⟨c.arg / a, fun x => exp (-((c.arg / a : ℝ) * x * I)) * ψ x, ?_, ?_, ?_⟩
  · intro h
    apply hψ
    rw [← hwave]
    funext x
    simpa using congrFun h x
  · intro x
    have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha
    have hexp : exp (-((c.arg / a : ℝ) * (x + a : ℝ) * I)) * c =
        exp (-((c.arg / a : ℝ) * x * I)) := by
      nth_rewrite 2 [← hphase]
      rw [← exp_add]
      congr 1
      push_cast
      field_simp
      ring
    change exp (-((c.arg / a : ℝ) * (x + a : ℝ) * I)) * ψ (x + a) = _
    rw [hT, ← mul_assoc, hexp]
  · rw [hwave]
    exact hmem

end SolidState
