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

/-! ### The factor of one period -/

theorem apply_add_nat_mul {a : ℝ} {c : ℂ} {ψ : ℝ → ℂ} (h : ∀ x, ψ (x + a) = c * ψ x)
    (n : ℕ) (x : ℝ) : ψ (x + n * a) = c ^ n * ψ x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : x + ((n + 1 : ℕ) : ℝ) * a = x + n * a + a := by
      push_cast
      ring
    rw [hstep, h, ih]
    ring

/-- If a bounded function is multiplied by `c` in each period, `c` is a phase. With
`|c| > 1` the function would grow without bound to one side, and with `|c| < 1` to
the other. -/
theorem norm_eq_one_of_bounded {a : ℝ} {c : ℂ} {ψ : ℝ → ℂ} (hψ : ψ ≠ 0)
    (hb : ∃ C, ∀ x, ‖ψ x‖ ≤ C) (h : ∀ x, ψ (x + a) = c * ψ x) : ‖c‖ = 1 := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hψ
  have hpos : 0 < ‖ψ x₀‖ := norm_pos_iff.mpr hx₀
  have hCpos : 0 < C := hpos.trans_le (hC x₀)
  have hright (n : ℕ) : ‖c‖ ^ n * ‖ψ x₀‖ ≤ C := by
    simpa [apply_add_nat_mul h] using hC (x₀ + n * a)
  have hleft (n : ℕ) : ‖ψ x₀‖ ≤ ‖c‖ ^ n * C := by
    have hx : ψ x₀ = c ^ n * ψ (x₀ - n * a) := by rw [← apply_add_nat_mul h, sub_add_cancel]
    rw [hx, norm_mul, norm_pow]
    gcongr
    exact hC _
  apply le_antisymm
  · by_contra! hc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / ‖ψ x₀‖) hc
    exact ((div_lt_iff₀ hpos).mp hn).not_ge (hright n)
  · by_contra! hc
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos hCpos) hc
    exact ((lt_div_iff₀ hCpos).mp hn).not_ge (hleft n)

/-- Some bounded solution is multiplied by a phase `e^{ika}` in each period: it is an
eigenvector of the translation. -/
theorem exists_phase {t E a : ℝ} {V : ℝ → ℝ} (ha : a ≠ 0) (hV : V.Periodic a)
    [FiniteDimensional ℂ (boundedSolutions t V E)] [Nontrivial (boundedSolutions t V E)] :
    ∃ (k : ℝ), ∃ ψ ∈ boundedSolutions t V E, ψ ≠ 0 ∧
      ∀ x, ψ (x + a) = exp (k * a * I) * ψ x := by
  let T := (translation a).restrict fun ψ (hψ : ψ ∈ boundedSolutions t V E) =>
    translation_mem hV hψ
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue T
  obtain ⟨⟨ψ, hmem⟩, hv⟩ := hc.exists_hasEigenvector
  have hψ : ψ ≠ 0 := fun h => hv.2 (Subtype.ext h)
  have hT (x : ℝ) : ψ (x + a) = c * ψ x := congrFun (congrArg Subtype.val hv.apply_eq_smul) x
  have hphase : exp (c.arg * I) = c := by
    simpa [norm_eq_one_of_bounded hψ hmem.2.1 hT] using norm_mul_exp_arg_mul_I c
  have hk : ((c.arg / a : ℝ) : ℂ) * a = c.arg := by
    rw [← ofReal_mul, div_mul_cancel₀ _ ha]
  exact ⟨c.arg / a, ψ, hmem, hψ, fun x => by rw [hk, hphase, hT]⟩

/-! ### The theorem -/

/-- What is left of `ψ` without the plane wave: `u(x) = e^{-ikx} ψ(x)`. -/
noncomputable def periodicPart (k : ℝ) (ψ : ℝ → ℂ) (x : ℝ) : ℂ := exp (-(k * x * I)) * ψ x

theorem exp_mul_periodicPart (k : ℝ) (ψ : ℝ → ℂ) (x : ℝ) :
    exp (k * x * I) * periodicPart k ψ x = ψ x := by
  rw [periodicPart, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]

theorem periodic_periodicPart {k a : ℝ} {ψ : ℝ → ℂ}
    (h : ∀ x, ψ (x + a) = exp (k * a * I) * ψ x) : (periodicPart k ψ).Periodic a := by
  intro x
  rw [periodicPart, periodicPart, h, ← mul_assoc, ← exp_add]
  congr 2
  push_cast
  ring

/-- **Bloch's theorem.** If there are bounded solutions with energy `E`, one of
them is a plane wave `e^{ikx}` times a function with the period of the potential.

For `t ≠ 0` the equation is of second order, so its solutions form a space of
dimension two. That fact is not proved here: it is the hypothesis
`FiniteDimensional`. -/
theorem exists_bloch_wave {t E a : ℝ} {V : ℝ → ℝ} (ha : a ≠ 0) (hV : V.Periodic a)
    [FiniteDimensional ℂ (boundedSolutions t V E)] [Nontrivial (boundedSolutions t V E)] :
    ∃ (k : ℝ) (u : ℝ → ℂ), u ≠ 0 ∧ u.Periodic a ∧
      (fun x : ℝ => exp (k * x * I) * u x) ∈ boundedSolutions t V E := by
  obtain ⟨k, ψ, hmem, hψ, hphase⟩ := exists_phase ha hV (t := t) (E := E)
  have hwave : (fun x : ℝ => exp (k * x * I) * periodicPart k ψ x) = ψ :=
    funext (exp_mul_periodicPart k ψ)
  have hne : periodicPart k ψ ≠ 0 := by
    intro h
    refine hψ (funext fun x => ?_)
    rw [← exp_mul_periodicPart k ψ x, h, Pi.zero_apply, mul_zero]
  exact ⟨k, periodicPart k ψ, hne, periodic_periodicPart hphase, by rwa [hwave]⟩

end SolidState
