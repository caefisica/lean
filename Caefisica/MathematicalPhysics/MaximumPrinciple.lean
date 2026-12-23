module

public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Harmonic.HarmonicContOnCl

/-!
# The maximum principle

A function that is harmonic in a bounded region, and continuous up to its
boundary, takes its largest and its smallest value on the boundary. So the values
on the boundary determine the function: Dirichlet's problem has at most one
solution. This holds in any finite dimension.

The proof has three steps.

1. At a local maximum the second derivative along any line is not positive, so
   the Laplacian is not positive.
2. If `u` is harmonic and `ε > 0`, the Laplacian of `u + ε ‖x‖²` is positive. So
   this function has no local maximum inside, and its largest value is on the
   boundary.
3. When `ε` tends to zero, the same holds for `u`.
-/

@[expose] public section

namespace MathematicalPhysics

open Filter InnerProductSpace Laplacian Metric Module Set Topology

/-! ### Step 1: the Laplacian at a local maximum -/

/-- At a local maximum the second derivative is not positive. If it were, the point
would be a local minimum too, and the function would be constant around it. -/
theorem deriv_deriv_nonpos {g : ℝ → ℝ} {x : ℝ} (h : IsLocalMax g x) (hc : ContinuousAt g x) :
    deriv (deriv g) x ≤ 0 := by
  by_contra! hpos
  have hmin : IsLocalMin g x := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [h, hmin] with y hle hge using le_antisymm hle hge
  rw [hconst.deriv.deriv_eq] at hpos
  simp at hpos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {g u : E → ℝ} {x : E}

theorem hasDerivAt_line (x e : E) (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • e) e t := by
  simpa using ((hasDerivAt_id t).smul_const e).const_add x

theorem tendsto_line (x e : E) : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
  simpa using (hasDerivAt_line x e 0).continuousAt.tendsto

/-- The second derivative along the line `x + t e` is the second differential of
`g`, applied to `e` twice. -/
theorem deriv_deriv_line (hg : ContDiffAt ℝ 2 g x) (e : E) :
    deriv (deriv fun t : ℝ => g (x + t • e)) 0 = iteratedFDeriv ℝ 2 g x ![e, e] := by
  have hfirst : deriv (fun t : ℝ => g (x + t • e)) =ᶠ[𝓝 0] fun t => fderiv ℝ g (x + t • e) e := by
    filter_upwards [(tendsto_line x e).eventually (hg.eventually (by simp))] with t ht
    have hgt : DifferentiableAt ℝ g (x + t • e) := ht.differentiableAt (by simp)
    exact (hgt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_line x e t)).deriv
  have hfderiv : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) (x + (0 : ℝ) • e) := by
    simpa using ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hchain : HasDerivAt (fun t : ℝ => fderiv ℝ g (x + t • e)) (fderiv ℝ (fderiv ℝ g) x e) 0 :=
    hfderiv.comp_hasDerivAt (0 : ℝ) (hasDerivAt_line x e 0)
  have hsecond : HasDerivAt (fun t : ℝ => fderiv ℝ g (x + t • e) e)
      (fderiv ℝ (fderiv ℝ g) x e e) 0 := by
    simpa using hchain.clm_apply (hasDerivAt_const (0 : ℝ) e)
  rw [hfirst.deriv_eq, hsecond.deriv]
  simp [iteratedFDeriv_two_apply]

variable [FiniteDimensional ℝ E]

/-- The Laplacian is the sum of the second derivatives along orthogonal axes. -/
theorem laplacian_eq_sum (hg : ContDiffAt ℝ 2 g x) :
    Δ g x = ∑ i, deriv (deriv fun t : ℝ => g (x + t • stdOrthonormalBasis ℝ E i)) 0 := by
  simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis, deriv_deriv_line hg]

theorem laplacian_nonpos (hg : ContDiffAt ℝ 2 g x) (h : IsLocalMax g x) : Δ g x ≤ 0 := by
  rw [laplacian_eq_sum hg]
  refine Finset.sum_nonpos fun i _ => deriv_deriv_nonpos ?_ ?_
  · simpa [IsLocalMax, IsMaxFilter] using (tendsto_line x _).eventually h
  · exact ContinuousAt.comp (by simpa using hg.continuousAt)
      (hasDerivAt_line x _ 0).continuousAt

/-! ### Step 2: the function `u + ε ‖x‖²` -/

/-- Along a unit vector, `‖x + t e‖² = ‖x‖² + 2 t (x · e) + t²`, whose second
derivative is `2`. -/
theorem laplacian_norm_sq (x : E) : Δ (fun y : E => ‖y‖ ^ 2) x = 2 * finrank ℝ E := by
  have haxis (i) : deriv (deriv fun t : ℝ => ‖x + t • stdOrthonormalBasis ℝ E i‖ ^ 2) 0 = 2 := by
    set e := stdOrthonormalBasis ℝ E i
    have he : ‖e‖ = 1 := (stdOrthonormalBasis ℝ E).norm_eq_one i
    have hexpand (t : ℝ) : ‖x + t • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * inner ℝ x e * t + t ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hfirst (t : ℝ) :
        HasDerivAt (fun t : ℝ => ‖x + t • e‖ ^ 2) (2 * inner ℝ x e + 2 * t) t := by
      simp only [hexpand]
      refine ((((hasDerivAt_id t).const_mul (2 * inner ℝ x e)).const_add (‖x‖ ^ 2)).add
        (hasDerivAt_pow 2 t)).congr_deriv ?_
      simp
    have hsecond : HasDerivAt (fun t : ℝ => 2 * inner ℝ x e + 2 * t) 2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ x e)
    rw [deriv_eq hfirst, hsecond.deriv]
  rw [laplacian_eq_sum (contDiff_norm_sq ℝ).contDiffAt, Finset.sum_congr rfl fun i _ => haxis i]
  simp [mul_comm]

/-- `u` with a small paraboloid added. -/
def addParaboloid (u : E → ℝ) (ε : ℝ) (y : E) : ℝ := u y + ε * ‖y‖ ^ 2

variable [Nontrivial E] {Ω : Set E} {ε : ℝ}

theorem not_isLocalMax_addParaboloid (hu : HarmonicAt u x) (hε : 0 < ε) :
    ¬ IsLocalMax (addParaboloid u ε) x := by
  intro hmax
  have hsq : ContDiffAt ℝ 2 (fun y : E => ‖y‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hscaled : ContDiffAt ℝ 2 (ε • fun y : E => ‖y‖ ^ 2) x := hsq.const_smul ε
  have hsum : addParaboloid u ε = u + ε • fun y : E => ‖y‖ ^ 2 := rfl
  have hlaplacian : Δ (addParaboloid u ε) x = ε * (2 * finrank ℝ E) := by
    rw [hsum, hu.1.laplacian_add hscaled, laplacian_smul ε hsq, laplacian_norm_sq,
      hu.2.self_of_nhds]
    simp
  have hle : Δ (addParaboloid u ε) x ≤ 0 :=
    laplacian_nonpos (hsum ▸ hu.1.add hscaled) hmax
  have hdim : (0 : ℝ) < finrank ℝ E := by exact_mod_cast finrank_pos
  rw [hlaplacian] at hle
  exact hle.not_gt (by positivity)

theorem exists_frontier_ge_addParaboloid (hu : HarmonicContOnCl u Ω) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (hε : 0 < ε) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, addParaboloid u ε x ≤ addParaboloid u ε y := by
  have hcont : ContinuousOn (addParaboloid u ε) (closure Ω) :=
    hu.2.add (by fun_prop : ContinuousOn (fun y : E => ε * ‖y‖ ^ 2) (closure Ω))
  obtain ⟨y, hy, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hne.closure hcont
  have hinside : y ∉ Ω := fun hyΩ => not_isLocalMax_addParaboloid (hu.1 y hyΩ) hε
    (hmax.isLocalMax (mem_of_superset (hΩ.mem_nhds hyΩ) subset_closure))
  exact ⟨y, hΩ.frontier_eq ▸ ⟨hy, hinside⟩, hmax⟩

/-! ### Step 3: the principle -/

/-- **The maximum principle**: the largest value is on the boundary. -/
theorem exists_frontier_ge (hu : HarmonicContOnCl u Ω) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u x ≤ u y := by
  have hcompact : IsCompact (frontier Ω) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨y₁, hy₁, -⟩ := exists_frontier_ge_addParaboloid hu hΩ hb hne one_pos
  obtain ⟨y, hy, hmax⟩ := hcompact.exists_isMaxOn ⟨y₁, hy₁⟩ (hu.2.mono frontier_subset_closure)
  obtain ⟨R, hR⟩ := hcompact.isBounded.exists_norm_le
  refine ⟨y, hy, fun x hx => ?_⟩
  have hbound : ∀ ε > 0, u x ≤ u y + ε * R ^ 2 := by
    intro ε hε
    obtain ⟨z, hz, hle⟩ := exists_frontier_ge_addParaboloid hu hΩ hb hne hε
    calc u x ≤ u x + ε * ‖x‖ ^ 2 := le_add_of_nonneg_right (by positivity)
      _ ≤ u z + ε * ‖z‖ ^ 2 := hle x hx
      _ ≤ u y + ε * R ^ 2 := by
        gcongr
        · exact hmax hz
        · exact hR z hz
  have hlimit : Tendsto (fun ε : ℝ => u y + ε * R ^ 2) (𝓝[>] 0) (𝓝 (u y)) := by
    have hcont : Continuous fun ε : ℝ => u y + ε * R ^ 2 := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlimit (eventually_mem_nhdsWithin.mono hbound)

/-- **The minimum principle**: the smallest value is on the boundary. -/
theorem exists_frontier_le (hu : HarmonicContOnCl u Ω) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u y ≤ u x := by
  obtain ⟨y, hy, h⟩ := exists_frontier_ge (u := -u) ⟨hu.1.neg, hu.2.neg⟩ hΩ hb hne
  exact ⟨y, hy, fun x hx => neg_le_neg_iff.mp (h x hx)⟩

/-- **Dirichlet's problem has at most one solution.** Two functions with the same
Laplacian in `Ω`, so that their difference is harmonic, and the same values on the
boundary are equal. -/
theorem eqOn_of_eqOn_frontier {w : E → ℝ} (hu : HarmonicContOnCl (u - w) Ω) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (h : EqOn u w (frontier Ω)) : EqOn u w (closure Ω) := by
  intro x hx
  have hne : Ω.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  obtain ⟨y, hy, hmax⟩ := exists_frontier_ge hu hΩ hb hne
  obtain ⟨z, hz, hmin⟩ := exists_frontier_le hu hΩ hb hne
  have hle : u x - w x ≤ 0 := by simpa [h hy] using hmax x hx
  have hge : 0 ≤ u x - w x := by simpa [h hz] using hmin x hx
  linarith

end MathematicalPhysics
