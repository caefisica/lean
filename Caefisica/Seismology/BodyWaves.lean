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

1. The derivatives of a plane wave of shape `g` along `n` are factors `n i` and `-v`
   times derivatives of `g`. This gives its acceleration, the gradient of its
   divergence and its Laplacian.
2. The factor `g''` is common to the three. What is left is an equation for the
   direction `d` and the speed `v`.
3. The product of that equation with `n` is zero in two cases: `ρ v² = λ + 2μ`, or
   `d` perpendicular to `n`. Each one gives a wave.
-/

@[expose] public section

namespace Seismology

open Matrix

/-- The partial derivative along axis `i`. -/
noncomputable def partialDeriv (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  lineDeriv ℝ f x (Pi.single i 1)

/-- The divergence of a vector field. -/
noncomputable def divergence (w : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, partialDeriv j (fun y => w y j) x

/-- The Laplacian of a function. -/
noncomputable def laplacian (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, partialDeriv j (partialDeriv j f) x

/-- The displacement `u` satisfies `ρ ü = (λ + μ) ∇(∇ · u) + μ ∇² u`. -/
def IsElasticMotion (ρ lam mu : ℝ) (u : (Fin 3 → ℝ) → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ x t i, ρ * deriv (deriv fun s => u x s i) t =
    (lam + mu) * partialDeriv i (divergence fun y => u y t) x +
      mu * laplacian (fun y => u y t i) x

/-- A plane wave of shape `g` that travels along `n` with speed `v` and moves the
rock along `d`. -/
def planeWave (g : ℝ → ℝ) (n d : Fin 3 → ℝ) (v : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 3 → ℝ :=
  g (n ⬝ᵥ x - v * t) • d

variable {g : ℝ → ℝ} {n d : Fin 3 → ℝ} {v ρ lam mu : ℝ}

/-- The phase `n · x - a` changes at the rate `n i` along axis `i`. -/
theorem hasDerivAt_phase (n x : Fin 3 → ℝ) (a : ℝ) (i : Fin 3) :
    HasDerivAt (fun s : ℝ => n ⬝ᵥ (x + s • Pi.single i 1) - a) (n i) 0 := by
  have := ((hasDerivAt_id (0 : ℝ)).mul_const (n i)).const_add (n ⬝ᵥ x - a)
  simp only [one_mul] at this
  refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
  simp [dotProduct_add, dotProduct_smul]
  ring

/-- Step 1: each partial derivative of a wave gives a factor `n i`. -/
theorem partialDeriv_wave (hg : Differentiable ℝ g) (c a : ℝ) (i : Fin 3) (x : Fin 3 → ℝ) :
    partialDeriv i (fun y => c * g (n ⬝ᵥ y - a)) x = c * n i * deriv g (n ⬝ᵥ x - a) := by
  have hout : HasDerivAt g (deriv g (n ⬝ᵥ x - a)) (n ⬝ᵥ (x + (0 : ℝ) • Pi.single i 1) - a) := by
    simpa using (hg _).hasDerivAt
  have h := (hout.comp 0 (hasDerivAt_phase n x a i)).const_mul c
  refine h.deriv.trans ?_
  ring

/-- Each derivative in time gives a factor `-v`. -/
theorem deriv_wave (hg : Differentiable ℝ g) (c a t : ℝ) :
    deriv (fun s => c * g (a - v * s)) t = -v * c * deriv g (a - v * t) := by
  have hin : HasDerivAt (fun s => a - v * s) (-v) t := by
    simpa using ((hasDerivAt_id t).const_mul v).const_sub a
  refine (((hg _).hasDerivAt.comp t hin).const_mul c).deriv.trans ?_
  ring

theorem planeWave_apply (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    planeWave g n d v x t i = d i * g (n ⬝ᵥ x - v * t) := by
  rw [planeWave, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The acceleration of the rock. -/
theorem acceleration_planeWave (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    deriv (deriv fun s => planeWave g n d v x s i) t =
      v ^ 2 * d i * deriv (deriv g) (n ⬝ᵥ x - v * t) := by
  have h : (deriv fun s => planeWave g n d v x s i) =
      fun s => -v * d i * deriv g (n ⬝ᵥ x - v * s) := by
    funext s
    simp only [planeWave_apply, deriv_wave hg]
  rw [h, deriv_wave hg']
  ring

theorem divergence_planeWave (hg : Differentiable ℝ g) (t : ℝ) :
    (divergence fun y => planeWave g n d v y t) =
      fun y => (n ⬝ᵥ d) * deriv g (n ⬝ᵥ y - v * t) := by
  funext y
  simp only [divergence, planeWave_apply, partialDeriv_wave hg]
  rw [← Finset.sum_mul, show ∑ i, d i * n i = n ⬝ᵥ d from dotProduct_comm d n]

theorem laplacian_planeWave (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (hn : n ⬝ᵥ n = 1) (x : Fin 3 → ℝ) (t : ℝ) (i : Fin 3) :
    laplacian (fun y => planeWave g n d v y t i) x =
      d i * deriv (deriv g) (n ⬝ᵥ x - v * t) := by
  have h (j : Fin 3) : (partialDeriv j fun y => planeWave g n d v y t i) =
      fun y => d i * n j * deriv g (n ⬝ᵥ y - v * t) := by
    funext y
    simp only [planeWave_apply, partialDeriv_wave hg]
  have hsum : ∑ j, n j * n j = 1 := hn
  simp only [laplacian, h, partialDeriv_wave hg']
  rw [← Finset.sum_mul]
  simp only [mul_assoc (d i), ← Finset.mul_sum, hsum, mul_one]

/-- Step 2: a plane wave is a motion of the solid exactly when its direction and its
speed satisfy this equation. -/
theorem isElasticMotion_planeWave_iff (hg : Differentiable ℝ g)
    (hg' : Differentiable ℝ (deriv g)) (hn : n ⬝ᵥ n = 1) {s : ℝ}
    (hs : deriv (deriv g) s ≠ 0) :
    IsElasticMotion ρ lam mu (planeWave g n d v) ↔
      ∀ i, ρ * v ^ 2 * d i = (lam + mu) * (n ⬝ᵥ d) * n i + mu * d i := by
  simp only [IsElasticMotion, acceleration_planeWave hg hg', divergence_planeWave hg,
    partialDeriv_wave hg', laplacian_planeWave hg hg' hn]
  constructor
  · intro h i
    have := h (s • n) 0 i
    rw [dotProduct_smul, hn, smul_eq_mul, mul_one, mul_zero, sub_zero] at this
    exact mul_right_cancel₀ hs (by linear_combination this)
  · intro h x t i
    linear_combination deriv (deriv g) (n ⬝ᵥ x - v * t) * h i

/-- Step 3: the product of the equation with `n`. -/
theorem speed_sub_mul_dot (hn : n ⬝ᵥ n = 1)
    (h : ∀ i, ρ * v ^ 2 * d i = (lam + mu) * (n ⬝ᵥ d) * n i + mu * d i) :
    (ρ * v ^ 2 - (lam + 2 * mu)) * (n ⬝ᵥ d) = 0 := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  simp only [dotProduct, Fin.sum_univ_three] at *
  linear_combination n 0 * h₀ + n 1 * h₁ + n 2 * h₂
    + (lam + mu) * (n 0 * d 0 + n 1 * d 1 + n 2 * d 2) * hn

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
    rcases mul_eq_zero.mp (speed_sub_mul_dot hn h) with hv | h0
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
