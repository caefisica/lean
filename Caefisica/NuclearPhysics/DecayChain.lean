module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A chain of two decays

A parent with decay constant `l₁` turns into a daughter with decay constant `l₂`.
The sample starts with `N₀` parents and no daughters. The number of daughters
satisfies `N₂' = l₁ N₁ - l₂ N₂`, which has a single solution. When the parent
lives longer, the ratio of the activities tends to `l₂ / (l₂ - l₁)`.
-/

@[expose] public section

namespace NuclearPhysics

open Real Filter Topology

/-- The number of parents at time `t`. -/
noncomputable def parents (l₁ N₀ t : ℝ) : ℝ := N₀ * exp (-l₁ * t)

/-- The number of daughters at time `t`. -/
noncomputable def daughters (l₁ l₂ N₀ t : ℝ) : ℝ :=
  l₁ * N₀ / (l₂ - l₁) * (exp (-l₁ * t) - exp (-l₂ * t))

variable {l₁ l₂ N₀ : ℝ}

theorem hasDerivAt_exp_neg_mul (l t : ℝ) :
    HasDerivAt (fun t => exp (-l * t)) (-l * exp (-l * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-l)).exp

/-- The formula satisfies the equation of the chain. -/
theorem hasDerivAt_daughters (h : l₁ ≠ l₂) (t : ℝ) :
    HasDerivAt (daughters l₁ l₂ N₀)
      (l₁ * parents l₁ N₀ t - l₂ * daughters l₁ l₂ N₀ t) t := by
  have hl : l₂ - l₁ ≠ 0 := sub_ne_zero.mpr h.symm
  have hd := ((hasDerivAt_exp_neg_mul l₁ t).sub (hasDerivAt_exp_neg_mul l₂ t)).const_mul
    (l₁ * N₀ / (l₂ - l₁))
  refine hd.congr_deriv ?_
  rw [parents, daughters]
  field_simp
  ring

/-- **The formula is the only solution** that starts without daughters. -/
theorem eq_daughters (h : l₁ ≠ l₂) {N₂ : ℝ → ℝ} (h0 : N₂ 0 = 0)
    (hN : ∀ t, HasDerivAt N₂ (l₁ * parents l₁ N₀ t - l₂ * N₂ t) t) :
    N₂ = daughters l₁ l₂ N₀ := by
  have hg : ∀ t, HasDerivAt
      (fun t => (N₂ t - daughters l₁ l₂ N₀ t) * exp (-(-l₂) * t)) 0 t := by
    intro t
    refine (((hN t).sub (hasDerivAt_daughters h t)).mul
      (hasDerivAt_exp_neg_mul (-l₂) t)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring
  funext t
  have hc := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt)
    (fun t => (hg t).deriv) t 0
  have hz : daughters l₁ l₂ N₀ 0 = 0 := by simp [daughters]
  simp only [h0, hz, sub_zero, zero_mul] at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right (exp_pos _).ne')

/-- **Transient equilibrium.** When the parent lives longer, the activity of the
daughter divided by that of the parent tends to `l₂ / (l₂ - l₁)`. -/
theorem tendsto_activity_ratio (hl₁ : l₁ ≠ 0) (h : l₁ < l₂) (hN₀ : N₀ ≠ 0) :
    Tendsto (fun t => l₂ * daughters l₁ l₂ N₀ t / (l₁ * parents l₁ N₀ t)) atTop
      (𝓝 (l₂ / (l₂ - l₁))) := by
  have hl : l₂ - l₁ ≠ 0 := (sub_pos.mpr h).ne'
  have hratio : (fun t => l₂ * daughters l₁ l₂ N₀ t / (l₁ * parents l₁ N₀ t)) =
      fun t => l₂ / (l₂ - l₁) * (1 - exp (-((l₂ - l₁) * t))) := by
    funext t
    have he : exp (-l₂ * t) = exp (-l₁ * t) * exp (-((l₂ - l₁) * t)) := by
      rw [← exp_add]
      ring_nf
    have hp := (exp_pos (-l₁ * t)).ne'
    rw [daughters, parents, he]
    field_simp
  rw [hratio]
  have hlim : Tendsto (fun t => exp (-((l₂ - l₁) * t))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr h))
  simpa using (hlim.const_sub 1).const_mul (l₂ / (l₂ - l₁))

end NuclearPhysics
