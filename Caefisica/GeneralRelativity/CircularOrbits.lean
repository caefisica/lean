module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.Real.Sqrt

/-!
# Circular orbits around a black hole

A particle at the distance `r` from a mass `M` in the Schwarzschild metric moves
in the effective potential `V`. Its orbit is circular where `V' = 0`, and stable
where `V` has a minimum. Here `μ` stands for `G M`, and `c = 1`.

* Light has a single circular orbit, at `r = 3 μ`, and it is unstable.
* A massive particle has none if `L² < 12 μ²`, one at `r = 6 μ` if `L² = 12 μ²`,
  and two if `L² > 12 μ²`: the outer one is stable and the inner one is not.
* The stable orbits lie beyond `6 μ`. The unstable ones lie between `3 μ` and `6 μ`.
-/

@[expose] public section

namespace GeneralRelativity

open Filter Topology

/-- The effective potential, with `ε = 0` for light and `ε = 1` for a massive particle. -/
noncomputable def effectivePotential (ε μ L r : ℝ) : ℝ :=
  ε / 2 - ε * μ / r + L ^ 2 / (2 * r ^ 2) - L ^ 2 * μ / r ^ 3

/-- The orbit of radius `r` is circular. -/
def IsCircularOrbit (ε μ L r : ℝ) : Prop := 0 < r ∧ deriv (effectivePotential ε μ L) r = 0

variable {ε μ L r : ℝ}

theorem hasDerivAt_effectivePotential (hr : r ≠ 0) : HasDerivAt (effectivePotential ε μ L)
    ((ε * μ * r ^ 2 - L ^ 2 * r + 3 * μ * L ^ 2) / r ^ 4) r := by
  have h₁ := (hasDerivAt_const r (ε * μ)).div (hasDerivAt_id r) hr
  have h₂ := (hasDerivAt_const r (L ^ 2)).div ((hasDerivAt_pow 2 r).const_mul 2)
    (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))
  have h₃ := (hasDerivAt_const r (L ^ 2 * μ)).div (hasDerivAt_pow 3 r) (pow_ne_zero 3 hr)
  refine (((h₁.const_sub (ε / 2)).add h₂).sub h₃).congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem isCircularOrbit_iff :
    IsCircularOrbit ε μ L r ↔ 0 < r ∧ ε * μ * r ^ 2 - L ^ 2 * r + 3 * μ * L ^ 2 = 0 := by
  refine and_congr_right fun hr => ?_
  rw [(hasDerivAt_effectivePotential hr.ne').deriv, div_eq_zero_iff,
    or_iff_left (pow_ne_zero 4 hr.ne')]

/-- **The photon sphere.** Light has a single circular orbit, at `r = 3 μ`. -/
theorem isCircularOrbit_light (hμ : 0 < μ) (hL : L ≠ 0) :
    IsCircularOrbit 0 μ L r ↔ r = 3 * μ := by
  rw [isCircularOrbit_iff]
  constructor
  · rintro ⟨-, h⟩
    refine mul_left_cancel₀ (pow_ne_zero 2 hL) ?_
    linear_combination -h
  · rintro rfl
    exact ⟨by positivity, by ring⟩

/-- The orbit of light is unstable: the potential is largest there. -/
theorem effectivePotential_light_lt (hμ : 0 < μ) (hL : L ≠ 0) (hr : 0 < r) (hne : r ≠ 3 * μ) :
    effectivePotential 0 μ L r < effectivePotential 0 μ L (3 * μ) := by
  have h : effectivePotential 0 μ L (3 * μ) - effectivePotential 0 μ L r =
      L ^ 2 * ((r - 3 * μ) ^ 2 * (r + 6 * μ)) / (54 * μ ^ 2 * r ^ 3) := by
    simp only [effectivePotential]
    field_simp
    ring
  have hsq : 0 < (r - 3 * μ) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have : 0 < L ^ 2 := sq_pos_of_ne_zero hL
  exact sub_pos.mp (h ▸ by positivity)

/-- **Too little angular momentum leaves no circular orbit.** -/
theorem not_isCircularOrbit (hμ : 0 < μ) (h : L ^ 2 < 12 * μ ^ 2) (r : ℝ) :
    ¬IsCircularOrbit 1 μ L r := by
  rw [isCircularOrbit_iff]
  rintro ⟨hr, hc⟩
  have hL : 0 < L ^ 2 := by
    refine (sq_nonneg L).lt_of_ne fun h0 => ?_
    rw [← h0] at hc
    have : 0 < μ * r ^ 2 := by positivity
    linarith
  nlinarith [sq_nonneg (2 * μ * r - L ^ 2), mul_pos hL (sub_pos.mpr h)]

/-- With `L² = 12 μ²`, the only circular orbit has `r = 6 μ`. -/
theorem isCircularOrbit_of_eq (hμ : 0 < μ) (h : L ^ 2 = 12 * μ ^ 2) :
    IsCircularOrbit 1 μ L r ↔ r = 6 * μ := by
  rw [isCircularOrbit_iff, h]
  constructor
  · rintro ⟨-, hc⟩
    have : μ * (r - 6 * μ) ^ 2 = 0 := by linear_combination hc
    simpa [hμ.ne', sub_eq_zero] using this
  · rintro rfl
    exact ⟨by positivity, by ring⟩

/-- **With more angular momentum there are two circular orbits.** -/
theorem isCircularOrbit_of_lt (hμ : 0 < μ) (h : 12 * μ ^ 2 < L ^ 2) :
    IsCircularOrbit 1 μ L r ↔ r = (L ^ 2 + √(L ^ 4 - 12 * μ ^ 2 * L ^ 2)) / (2 * μ) ∨
      r = (L ^ 2 - √(L ^ 4 - 12 * μ ^ 2 * L ^ 2)) / (2 * μ) := by
  have hL : 0 < L ^ 2 := lt_trans (by positivity) h
  have hd : 0 ≤ L ^ 4 - 12 * μ ^ 2 * L ^ 2 := by nlinarith
  have hs := Real.sq_sqrt hd
  set s := √(L ^ 4 - 12 * μ ^ 2 * L ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsL : s < L ^ 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 hL.le ?_
    have : 0 < μ ^ 2 * L ^ 2 := by positivity
    nlinarith
  have hfactor : 4 * μ * (1 * μ * r ^ 2 - L ^ 2 * r + 3 * μ * L ^ 2) =
      (r * (2 * μ) - (L ^ 2 + s)) * (r * (2 * μ) - (L ^ 2 - s)) := by
    linear_combination hs
  have h2μ : 2 * μ ≠ 0 := by positivity
  rw [isCircularOrbit_iff, eq_div_iff h2μ, eq_div_iff h2μ]
  constructor
  · rintro ⟨-, hc⟩
    rw [hc, mul_zero, eq_comm, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hfactor
    exact hfactor
  · intro hr
    refine ⟨?_, ?_⟩
    · refine pos_of_mul_pos_left (b := 2 * μ) ?_ (by positivity)
      rcases hr with hr | hr <;> rw [hr] <;> linarith
    · have : 4 * μ * (1 * μ * r ^ 2 - L ^ 2 * r + 3 * μ * L ^ 2) = 0 := by
        rw [hfactor]
        rcases hr with hr | hr <;> rw [hr] <;> ring
      exact (mul_eq_zero.mp this).resolve_left (by positivity)

/-- The outer orbit lies beyond `6 μ` and the inner one within it. -/
theorem radii_bounds (hμ : 0 < μ) (h : 12 * μ ^ 2 < L ^ 2) :
    6 * μ < (L ^ 2 + √(L ^ 4 - 12 * μ ^ 2 * L ^ 2)) / (2 * μ) ∧
      (L ^ 2 - √(L ^ 4 - 12 * μ ^ 2 * L ^ 2)) / (2 * μ) < 6 * μ := by
  have hd : 0 ≤ L ^ 4 - 12 * μ ^ 2 * L ^ 2 := by nlinarith [sq_nonneg L]
  have hs : L ^ 2 - 12 * μ ^ 2 < √(L ^ 4 - 12 * μ ^ 2 * L ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [mul_pos (pow_pos hμ 2) (sub_pos.mpr h)]
  have h2μ : 0 < 2 * μ := by positivity
  rw [lt_div_iff₀ h2μ, div_lt_iff₀ h2μ]
  constructor <;> nlinarith [Real.sqrt_nonneg (L ^ 4 - 12 * μ ^ 2 * L ^ 2)]

/-- Every circular orbit of a massive particle lies beyond the photon sphere. -/
theorem IsCircularOrbit.three_mul_lt (hμ : 0 < μ) (h : IsCircularOrbit 1 μ L r) : 3 * μ < r := by
  obtain ⟨hr, hc⟩ := isCircularOrbit_iff.mp h
  have : 0 < L ^ 2 * (r - 3 * μ) := by
    have : 0 < μ * r ^ 2 := by positivity
    linarith
  exact sub_pos.mp (pos_of_mul_pos_right this (sq_nonneg L))

theorem IsCircularOrbit.deriv_deriv (hμ : 0 < μ) (h : IsCircularOrbit 1 μ L r) :
    deriv (deriv (effectivePotential 1 μ L)) r = μ * (r - 6 * μ) / (r ^ 3 * (r - 3 * μ)) := by
  have h3 : r - 3 * μ ≠ 0 := (sub_pos.mpr (h.three_mul_lt hμ)).ne'
  obtain ⟨hr, hc⟩ := isCircularOrbit_iff.mp h
  have heq : deriv (effectivePotential 1 μ L) =ᶠ[𝓝 r]
      fun r => (1 * μ * r ^ 2 - L ^ 2 * r + 3 * μ * L ^ 2) / r ^ 4 := by
    filter_upwards [eventually_ne_nhds hr.ne'] with x hx
    exact (hasDerivAt_effectivePotential hx).deriv
  have hnum : HasDerivAt (fun r => 1 * μ * r ^ 2 - L ^ 2 * r + 3 * μ * L ^ 2)
      (2 * μ * r - L ^ 2) r := by
    refine ((((hasDerivAt_pow 2 r).const_mul (1 * μ)).sub
      ((hasDerivAt_id r).const_mul (L ^ 2))).add_const (3 * μ * L ^ 2)).congr_deriv ?_
    push_cast
    ring
  have hdiv : HasDerivAt (fun r => (1 * μ * r ^ 2 - L ^ 2 * r + 3 * μ * L ^ 2) / r ^ 4) _ r :=
    hnum.div (hasDerivAt_pow 4 r) (pow_ne_zero 4 hr.ne')
  rw [heq.deriv_eq, hdiv.deriv, hc]
  rw [div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) h3)]
  linear_combination r ^ 7 * hc

/-- **A circular orbit beyond `6 μ` is stable.** -/
theorem IsCircularOrbit.isLocalMin (hμ : 0 < μ) (h : IsCircularOrbit 1 μ L r) (hr : 6 * μ < r) :
    IsLocalMin (effectivePotential 1 μ L) r := by
  have h3 : 0 < r - 3 * μ := sub_pos.mpr (h.three_mul_lt hμ)
  have h6 : 0 < r - 6 * μ := sub_pos.mpr hr
  have h0 := h.1
  refine isLocalMin_of_deriv_deriv_pos ?_ h.2
    (hasDerivAt_effectivePotential h0.ne').continuousAt
  rw [h.deriv_deriv hμ]
  positivity

/-- **A circular orbit within `6 μ` is unstable.** -/
theorem IsCircularOrbit.isLocalMax (hμ : 0 < μ) (h : IsCircularOrbit 1 μ L r) (hr : r < 6 * μ) :
    IsLocalMax (effectivePotential 1 μ L) r := by
  have h3 : 0 < r - 3 * μ := sub_pos.mpr (h.three_mul_lt hμ)
  have h0 := h.1
  refine isLocalMax_of_deriv_deriv_neg ?_ h.2
    (hasDerivAt_effectivePotential h0.ne').continuousAt
  rw [h.deriv_deriv hμ]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hμ (sub_neg.mpr hr)) (by positivity)

end GeneralRelativity
