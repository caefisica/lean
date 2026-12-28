module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Conditions for the equilibrium of two phases

An isolated system is a liquid and a vapor of one substance. Each phase has an
entropy `S (U, V, N)` that obeys `dS = (dU + p dV - μ dN) / T`, with `T > 0`.
Energy, volume and particles pass between the phases while their totals stay
constant, so the increments obey `dU_v = -dU_l`, `dV_v = -dV_l` and
`dN_v = -dN_l`.

* The total entropy `s ↦ S_l s + S_v (total - s)` has derivative zero at the
  state exactly when the two phases have the same temperature, the same pressure
  and the same chemical potential.
* A local maximum of the total entropy gives the three equalities.
-/

@[expose] public section

namespace Thermodynamics

open ContinuousLinearMap

variable {S_l S_v : (Fin 3 → ℝ) → ℝ} {total x : Fin 3 → ℝ} {T_l T_v p_l p_v μ_l μ_v : ℝ}

/-- The differential `dS = (dU + p dV - μ dN) / T` of the entropy of a phase, as a
linear map on the increments `d = (dU, dV, dN)` of the state. -/
noncomputable def entropyDifferential (T p μ : ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  T⁻¹ • (proj 0 + p • proj 1 - μ • proj 2)

@[simp]
theorem entropyDifferential_apply (T p μ : ℝ) (d : Fin 3 → ℝ) :
    entropyDifferential T p μ d = T⁻¹ * (d 0 + p * d 1 - μ * d 2) := by
  simp [entropyDifferential]

/-- An exchange `d` of energy, volume and particles between the phases changes
the total entropy by `(L_l - L_v) d`. The vapor moves by `-d` because its
coordinates are `total - s`. -/
theorem hasFDerivAt_totalEntropy (hS_l : HasFDerivAt S_l (entropyDifferential T_l p_l μ_l) x)
    (hS_v : HasFDerivAt S_v (entropyDifferential T_v p_v μ_v) (total - x)) :
    HasFDerivAt (fun s => S_l s + S_v (total - s))
      (entropyDifferential T_l p_l μ_l - entropyDifferential T_v p_v μ_v) x := by
  have hv := hS_v.comp x ((hasFDerivAt_id x).const_sub total)
  rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_id] at hv
  rw [sub_eq_add_neg]
  exact hS_l.add hv

/-- **Phase equilibrium.** The total entropy `s ↦ S_l s + S_v (total - s)` has
derivative zero at the state exactly when `T_l = T_v`, `p_l = p_v` and
`μ_l = μ_v`. Along `(dU, dV, dN)` the derivative is
`(1/T_l - 1/T_v) dU + (p_l/T_l - p_v/T_v) dV - (μ_l/T_l - μ_v/T_v) dN`, and it
vanishes along each axis exactly when the corresponding bracket does. -/
theorem fderiv_totalEntropy_eq_zero_iff (hT_l : 0 < T_l) (hT_v : 0 < T_v)
    (hS_l : HasFDerivAt S_l (entropyDifferential T_l p_l μ_l) x)
    (hS_v : HasFDerivAt S_v (entropyDifferential T_v p_v μ_v) (total - x)) :
    fderiv ℝ (fun s => S_l s + S_v (total - s)) x = 0 ↔
      T_l = T_v ∧ p_l = p_v ∧ μ_l = μ_v := by
  rw [(hasFDerivAt_totalEntropy hS_l hS_v).fderiv]
  constructor
  · intro h
    have e (d : Fin 3 → ℝ) :
        entropyDifferential T_l p_l μ_l d - entropyDifferential T_v p_v μ_v d = 0 := by
      simpa using congrArg (fun L => L d) h
    have hT : T_l = T_v := inv_inj.mp (sub_eq_zero.mp (by simpa using e (Pi.single 0 1)))
    have hp : p_l = p_v := by
      have h1 : T_l⁻¹ * p_l - T_v⁻¹ * p_v = 0 := by simpa using e (Pi.single 1 1)
      rw [hT, sub_eq_zero] at h1
      exact mul_left_cancel₀ (inv_ne_zero hT_v.ne') h1
    have hμ : μ_l = μ_v := by
      have h2 : -(T_l⁻¹ * μ_l) + T_v⁻¹ * μ_v = 0 := by simpa using e (Pi.single 2 1)
      rw [← hT] at h2
      have h' : T_l⁻¹ * μ_l = T_l⁻¹ * μ_v :=
        neg_inj.mp (eq_neg_of_add_eq_zero_left h2)
      exact mul_left_cancel₀ (inv_ne_zero hT_l.ne') h'
    exact ⟨hT, hp, hμ⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact sub_self _

/-- A local maximum of the total entropy gives the three equalities: the phases
are in equilibrium where the entropy cannot grow. -/
theorem phaseEquilibrium_of_isLocalMax (hT_l : 0 < T_l) (hT_v : 0 < T_v)
    (hS_l : HasFDerivAt S_l (entropyDifferential T_l p_l μ_l) x)
    (hS_v : HasFDerivAt S_v (entropyDifferential T_v p_v μ_v) (total - x))
    (hmax : IsLocalMax (fun s => S_l s + S_v (total - s)) x) :
    T_l = T_v ∧ p_l = p_v ∧ μ_l = μ_v :=
  (fderiv_totalEntropy_eq_zero_iff hT_l hT_v hS_l hS_v).mp hmax.fderiv_eq_zero

end Thermodynamics
