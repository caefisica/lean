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

/-! ### The heat capacity -/

variable {S C : ℝ → ℝ} {S₀ L : ℝ}

/-- The mean value theorem for `dS/dT = C / T` between `T` and `2 T`. -/
theorem exists_heatCapacity_eq (hS : ∀ T, 0 < T → HasDerivAt S (C T / T) T) {T : ℝ} (hT : 0 < T) :
    ∃ T' ∈ Ioo T (2 * T), C T' = T' / T * (S (2 * T) - S T) := by
  obtain ⟨T', hT', hslope⟩ := exists_hasDerivAt_eq_slope S (fun T => C T / T)
    (by linarith : T < 2 * T)
    (fun x hx => (hS x (hT.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hS x (hT.trans hx.1))
  have hpos : 0 < T' := hT.trans hT'.1
  refine ⟨T', hT', ?_⟩
  rw [div_eq_iff hpos.ne', two_mul, add_sub_cancel_right] at hslope
  rw [hslope, two_mul]
  ring

/-- `T' / T < 2`, so the heat capacity is at most twice the change of the entropy. -/
theorem exists_abs_heatCapacity_le (hS : ∀ T, 0 < T → HasDerivAt S (C T / T) T) {T : ℝ}
    (hT : 0 < T) : ∃ T' ∈ Ioo T (2 * T), |C T'| ≤ 2 * |S (2 * T) - S T| := by
  obtain ⟨T', hT', hC⟩ := exists_heatCapacity_eq hS hT
  refine ⟨T', hT', ?_⟩
  have hratio : 0 < T' / T := div_pos (hT.trans hT'.1) hT
  rw [hC, abs_mul, abs_of_pos hratio]
  gcongr
  exact (div_le_iff₀ hT).mpr hT'.2.le

/-- **The heat capacity vanishes at absolute zero.** The heat capacity is
`C = T dS/dT`. That its limit `L` exists is an assumption: a finite entropy alone
does not rule out a `C` that oscillates forever.

At `T` and at `2 T` the entropy tends to the same value, so its change tends to
zero, and with it the heat capacity at some temperature in between. -/
theorem heatCapacity_limit_eq_zero (hS : ∀ T, 0 < T → HasDerivAt S (C T / T) T)
    (hS₀ : Tendsto S (𝓝[>] 0) (𝓝 S₀)) (hC : Tendsto C (𝓝[>] 0) (𝓝 L)) : L = 0 := by
  choose! T' hT' hbound using fun T (hT : 0 < T) => exists_abs_heatCapacity_le hS hT
  have hpos : ∀ᶠ T : ℝ in 𝓝[>] 0, 0 < T := self_mem_nhdsWithin
  have hself : Tendsto (fun T : ℝ => T) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hdouble : Tendsto (fun T : ℝ => 2 * T) (𝓝[>] 0) (𝓝 0) := by simpa using hself.const_mul 2
  have hdouble' : Tendsto (fun T : ℝ => 2 * T) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hdouble, hpos.mono fun T hT => mul_pos two_pos hT⟩
  have hbetween : Tendsto T' (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun T hT => hT.trans (hT' T hT).1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hself hdouble
      (hpos.mono fun T hT => (hT' T hT).1.le) (hpos.mono fun T hT => (hT' T hT).2.le)
  have hchange : Tendsto (fun T => 2 * |S (2 * T) - S T|) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((hS₀.comp hdouble').sub hS₀).abs).const_mul 2
  have hzero : Tendsto (fun T => C (T' T)) (𝓝[>] 0) (𝓝 0) :=
    squeeze_zero_norm' (hpos.mono hbound) hchange
  exact tendsto_nhds_unique (hC.comp hbetween) hzero

/-! ### Absolute zero -/

/-- **Absolute zero is out of reach.** `S i` is the entropy as a function of the
temperature when the parameter has the value `i`. Step `n` starts at `T n` and
changes the parameter from `i n` to `j n` without exchanging heat, so the entropy
does not fall. The temperature stays above zero after any number of steps. -/
theorem temperature_pos {ι : Type*} {S : ι → ℝ → ℝ} {T : ℕ → ℝ} {i j : ℕ → ι}
    (hmono : ∀ k, StrictMonoOn (S k) (Ici 0)) (hS₀ : ∀ k, S k 0 = S₀)
    (hT : ∀ n, 0 ≤ T n) (hstep : ∀ n, S (i n) (T n) ≤ S (j n) (T (n + 1)))
    (h0 : 0 < T 0) (n : ℕ) : 0 < T n := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    refine (hT (n + 1)).lt_of_ne fun hzero => ?_
    have hentropy : S₀ < S₀ := calc
      S₀ = S (i n) 0 := (hS₀ _).symm
      _ < S (i n) (T n) := hmono (i n) self_mem_Ici (hT n) ih
      _ ≤ S (j n) (T (n + 1)) := hstep n
      _ = S₀ := by rw [← hzero, hS₀]
    exact lt_irrefl _ hentropy

end Thermodynamics
