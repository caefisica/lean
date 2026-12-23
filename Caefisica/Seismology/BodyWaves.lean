module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# P waves and S waves

A plane wave of any shape satisfies the equation of motion of an isotropic
elastic solid in two cases only. Either the rock moves along the direction of
travel, with speed `√((λ + 2μ)/ρ)`, or it moves across it, with speed `√(μ/ρ)`.
The first is the P wave, which is always the faster one, and the second is the S
wave.
-/

@[expose] public section

namespace Seismology

open Matrix

/-- The partial derivative along axis `i`. -/
noncomputable def partialDeriv (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  lineDeriv ℝ f x (Pi.single i 1)

/-- The displacement `u` satisfies `ρ ü = (λ + μ) ∇(∇ · u) + μ ∇² u`. -/
def IsElasticMotion (ρ lam mu : ℝ) (u : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ x t i, ρ * deriv (deriv fun s => u x s i) t =
    (lam + mu) * partialDeriv i (fun y => ∑ j, partialDeriv j (fun z => u z t j) y) x +
      mu * ∑ j, partialDeriv j (partialDeriv j fun z => u z t i) x

/-- A plane wave of shape `g` that travels along `n` with speed `v` and moves the
rock along `d`. -/
def planeWave (g : ℝ → ℝ) (n d : Fin 3 → ℝ) (v : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  g (n ⬝ᵥ x - v * t) • d

variable {g : ℝ → ℝ} {n d : Fin 3 → ℝ} {v ρ lam mu : ℝ}

theorem partialDeriv_wave (hg : Differentiable ℝ g) (c a : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y => c * g (n ⬝ᵥ y - a)) x = c * n i * deriv g (n ⬝ᵥ x - a) := by
  have h : HasDerivAt (fun s : ℝ => c * g (n ⬝ᵥ (x + s • Pi.single i 1) - a))
      (c * (deriv g (n ⬝ᵥ x - a) * n i)) 0 := by
    have hin : HasDerivAt (fun s : ℝ => n ⬝ᵥ (x + s • Pi.single i 1) - a) (n i) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const (n i)).const_add (n ⬝ᵥ x - a)
      simp only [one_mul] at this
      refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
      simp [dotProduct_add, dotProduct_smul]
      ring
    have hout : HasDerivAt g (deriv g (n ⬝ᵥ x - a)) (n ⬝ᵥ (x + (0 : ℝ) • Pi.single i 1) - a) := by
      simpa using (hg _).hasDerivAt
    exact (hout.comp 0 hin).const_mul c
  rw [partialDeriv, lineDeriv, h.deriv]
  ring

theorem deriv_deriv_wave (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (c a t : ℝ) :
    deriv (deriv fun s => g (a - v * s) * c) t = v ^ 2 * deriv (deriv g) (a - v * t) * c := by
  have hin (s : ℝ) : HasDerivAt (fun s => a - v * s) (-v) s := by
    simpa using ((hasDerivAt_id s).const_mul v).const_sub a
  have h₁ : (deriv fun s => g (a - v * s) * c) = fun s => deriv g (a - v * s) * (-v) * c :=
    funext fun s => (((hg _).hasDerivAt.comp s (hin s)).mul_const c).deriv
  rw [h₁]
  refine ((((hg' _).hasDerivAt.comp t (hin t)).mul_const (-v)).mul_const c).deriv.trans ?_
  ring

/-- Substituting a plane wave leaves an equation for its direction and speed. -/
theorem isElasticMotion_planeWave_iff (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (hn : n ⬝ᵥ n = 1) {s : ℝ}
    (hs : deriv (deriv g) s ≠ 0) :
    IsElasticMotion ρ lam mu (planeWave g n d v) ↔
      ∀ i, ρ * v ^ 2 * d i = (lam + mu) * (n ⬝ᵥ d) * n i + mu * d i := by
  have key (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
      (ρ * deriv (deriv fun s => planeWave g n d v x s i) t =
        (lam + mu) * partialDeriv i
          (fun y => ∑ j, partialDeriv j (fun z => planeWave g n d v z t j) y) x +
        mu * ∑ j, partialDeriv j (partialDeriv j fun z => planeWave g n d v z t i) x) ↔
      deriv (deriv g) (n ⬝ᵥ x - v * t) * (ρ * v ^ 2 * d i) =
        deriv (deriv g) (n ⬝ᵥ x - v * t) * ((lam + mu) * (n ⬝ᵥ d) * n i + mu * d i) := by
    have hdiv : (fun y => ∑ j, partialDeriv j (fun z => planeWave g n d v z t j) y) =
        fun y => (n ⬝ᵥ d) * deriv g (n ⬝ᵥ y - v * t) := by
      funext y
      simp only [planeWave, Pi.smul_apply, smul_eq_mul, mul_comm (g _), partialDeriv_wave hg]
      rw [show n ⬝ᵥ d = ∑ j, n j * d j from rfl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hlap (j : Fin 3) : partialDeriv j (partialDeriv j fun z => planeWave g n d v z t i) x =
        n j * n j * (d i * deriv (deriv g) (n ⬝ᵥ x - v * t)) := by
      have h₁ : (partialDeriv j fun z => planeWave g n d v z t i) =
          fun y => d i * n j * deriv g (n ⬝ᵥ y - v * t) := by
        funext y
        simp only [planeWave, Pi.smul_apply, smul_eq_mul, mul_comm (g _), partialDeriv_wave hg]
      rw [h₁, partialDeriv_wave hg']
      ring
    have htime : deriv (deriv fun s => planeWave g n d v x s i) t =
        v ^ 2 * deriv (deriv g) (n ⬝ᵥ x - v * t) * d i := by
      simpa only [planeWave, Pi.smul_apply, smul_eq_mul] using
        deriv_deriv_wave (v := v) hg hg' (d i) (n ⬝ᵥ x) t
    have hsum : ∑ j, n j * n j = 1 := hn
    rw [htime, hdiv, partialDeriv_wave hg']
    simp only [hlap]
    rw [← Finset.sum_mul, hsum]
    constructor <;> intro h <;> linear_combination h
  constructor
  · intro h i
    have := (key (s • n) 0 i).mp (h _ _ _)
    rw [dotProduct_smul, hn, smul_eq_mul, mul_one, mul_zero, sub_zero] at this
    exact mul_left_cancel₀ hs this
  · intro h x t i
    exact (key x t i).mpr (by rw [h i])

/-- **There are only two plane waves**: P moves the rock along `n`, and S moves it
across `n`. -/
theorem isElasticMotion_iff (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hn : n ⬝ᵥ n = 1) (hd : d ≠ 0) (hmod : lam + mu ≠ 0) {s : ℝ}
    (hs : deriv (deriv g) s ≠ 0) :
    IsElasticMotion ρ lam mu (planeWave g n d v) ↔
      (ρ * v ^ 2 = lam + 2 * mu ∧ d = (n ⬝ᵥ d) • n) ∨ (ρ * v ^ 2 = mu ∧ n ⬝ᵥ d = 0) := by
  rw [isElasticMotion_planeWave_iff hg hg' hn hs]
  constructor
  · intro h
    have hdot : (ρ * v ^ 2 - (lam + 2 * mu)) * (n ⬝ᵥ d) = 0 := by
      have h₀ := h 0
      have h₁ := h 1
      have h₂ := h 2
      simp only [dotProduct, Fin.sum_univ_three] at *
      linear_combination n 0 * h₀ + n 1 * h₁ + n 2 * h₂
        + (lam + mu) * (n 0 * d 0 + n 1 * d 1 + n 2 * d 2) * hn
    rcases mul_eq_zero.mp hdot with hv | h0
    · refine .inl ⟨sub_eq_zero.mp hv, funext fun i => mul_left_cancel₀ hmod ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination h i - d i * hv
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp hd
      refine .inr ⟨mul_right_cancel₀ hi ?_, h0⟩
      rw [h i, h0]
      ring
  · rintro (⟨hv, hdn⟩ | ⟨hv, h0⟩) i
    · have hi : d i = (n ⬝ᵥ d) * n i := congrFun hdn i
      rw [hv]
      linear_combination (lam + mu) * hi
    · rw [hv, h0]
      ring

/-- **The P wave is always faster.** -/
theorem shear_speed_lt (hρ : 0 < ρ) (hmu : 0 ≤ mu) (hmod : 0 < lam + mu) :
    √(mu / ρ) < √((lam + 2 * mu) / ρ) :=
  Real.sqrt_lt_sqrt (by positivity) (by gcongr; linarith)

/-- **In a Poisson solid**, where `λ = μ`, the ratio of the speeds is `√3`. -/
theorem poisson_speed (mu ρ : ℝ) : √((mu + 2 * mu) / ρ) = √3 * √(mu / ρ) := by
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  ring

end Seismology
