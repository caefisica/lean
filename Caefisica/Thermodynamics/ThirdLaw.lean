module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Two consequences of the third law

The entropy tends to a finite value `S₀` at absolute zero, the same for every
value of a parameter such as the pressure or the magnetic field.

* If the heat capacity has a limit at absolute zero, the limit is zero.
* No finite number of cooling steps reaches absolute zero.
-/

@[expose] public section

namespace Thermodynamics

open Filter Set Topology

/-- **The heat capacity vanishes at absolute zero.** The heat capacity is
`C = T dS/dT`. That its limit `L` exists is an assumption: a finite entropy alone
does not rule out a `C` that oscillates forever. -/
theorem heatCapacity_limit_eq_zero {S C : ℝ → ℝ} {S₀ L : ℝ}
    (hS : ∀ T, 0 < T → HasDerivAt S (C T / T) T)
    (hS₀ : Tendsto S (𝓝[>] 0) (𝓝 S₀)) (hC : Tendsto C (𝓝[>] 0) (𝓝 L)) : L = 0 := by
  -- Between `T` and `2 T`, the entropy changes by `C ξ / ξ * T` for some `ξ`.
  have hmean : ∀ T, ∃ ξ, 0 < T → ξ ∈ Ioo T (2 * T) ∧ C ξ / ξ = (S (2 * T) - S T) / T := by
    intro T
    by_cases hT : 0 < T
    · obtain ⟨ξ, hξ, h⟩ := exists_hasDerivAt_eq_slope S (fun T => C T / T)
        (show T < 2 * T by linarith)
        (fun x hx => (hS x (hT.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => hS x (hT.trans hx.1))
      exact ⟨ξ, fun _ => ⟨hξ, by rw [h]; ring_nf⟩⟩
    · exact ⟨0, fun h => absurd h hT⟩
  choose ξ hξ using hmean
  have hpos : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < T := self_mem_nhdsWithin
  have hid : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hdouble : Tendsto (fun T : ℝ => 2 * T) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.const_mul 2
  have hξ₀ : Tendsto ξ (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' hid hdouble ?_ ?_, ?_⟩
    · filter_upwards [hpos] with T hT using (hξ T hT).1.1.le
    · filter_upwards [hpos] with T hT using (hξ T hT).1.2.le
    · filter_upwards [hpos] with T hT using hT.trans (hξ T hT).1.1
  have hdiff : Tendsto (fun T => 2 * |S (2 * T) - S T|) (𝓝[>] 0) (𝓝 0) := by
    have h₂ : Tendsto (fun T : ℝ => 2 * T) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hdouble, by filter_upwards [hpos] with T hT using mul_pos two_pos hT⟩
    simpa using (((hS₀.comp h₂).sub hS₀).abs).const_mul 2
  refine tendsto_nhds_unique (hC.comp hξ₀) (squeeze_zero_norm' ?_ hdiff)
  filter_upwards [hpos] with T hT
  obtain ⟨⟨h₁, h₂⟩, h⟩ := hξ T hT
  have hξT := hT.trans h₁
  have hCξ : C (ξ T) = ξ T / T * (S (2 * T) - S T) := by
    rw [div_eq_iff hξT.ne'] at h
    rw [h]
    ring
  rw [Function.comp_apply, Real.norm_eq_abs, hCξ, abs_mul, abs_of_pos (div_pos hξT hT)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hT).mpr h₂.le) (abs_nonneg _)

/-- **Absolute zero is out of reach.** `S i` is the entropy as a function of the
temperature when the parameter has the value `i`. Step `n` starts at `T n` and
changes the parameter from `i n` to `j n` without exchanging heat, so the entropy
does not fall. The temperature stays above zero after any number of steps. -/
theorem temperature_pos {ι : Type*} {S : ι → ℝ → ℝ} {S₀ : ℝ} {T : ℕ → ℝ} {i j : ℕ → ι}
    (hmono : ∀ k, StrictMonoOn (S k) (Ici 0)) (hS₀ : ∀ k, S k 0 = S₀)
    (hT : ∀ n, 0 ≤ T n) (hstep : ∀ n, S (i n) (T n) ≤ S (j n) (T (n + 1)))
    (h0 : 0 < T 0) (n : ℕ) : 0 < T n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine (hT (n + 1)).lt_of_ne fun h => ?_
    have h₁ := hmono (i n) self_mem_Ici (hT n) ih
    have h₂ := hstep n
    rw [← h, hS₀, ← hS₀ (i n)] at h₂
    exact absurd h₂ h₁.not_ge

end Thermodynamics
