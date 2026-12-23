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
-/

@[expose] public section

namespace MathematicalPhysics

open Filter InnerProductSpace Laplacian Metric Set Topology

/-- At a local maximum the second derivative is not positive. -/
theorem deriv_deriv_nonpos {g : ℝ → ℝ} {x : ℝ} (h : IsLocalMax g x) (hc : ContinuousAt g x) :
    deriv (deriv g) x ≤ 0 := by
  by_contra! hpos
  have hmin := isLocalMin_of_deriv_deriv_pos hpos h.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 x] fun _ => g x := by
    filter_upwards [h, hmin] with y h₁ h₂ using le_antisymm h₁ h₂
  rw [hconst.deriv.deriv_eq] at hpos
  simp at hpos

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : E → ℝ} {x : E}

/-- If `u + ε ‖x‖²` has a local maximum at `x`, then the second derivative of `u`
in the direction of a unit vector is at most `-2 ε`. -/
theorem second_deriv_le (hu : ContDiffAt ℝ 2 u x) {ε : ℝ} {e : E} (he : ‖e‖ = 1)
    (h : IsLocalMax (fun y => u y + ε * ‖y‖ ^ 2) x) :
    iteratedFDeriv ℝ 2 u x ![e, e] + 2 * ε ≤ 0 := by
  have hline (t : ℝ) : HasDerivAt (fun t : ℝ => x + t • e) e t := by
    simpa using ((hasDerivAt_id t).smul_const e).const_add x
  have htend : Tendsto (fun t : ℝ => x + t • e) (𝓝 0) (𝓝 x) := by
    simpa using (hline 0).continuousAt.tendsto
  have hnorm (t : ℝ) : ‖x + t • e‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * inner ℝ x e + t ^ 2 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
    ring
  have hsq (t : ℝ) : HasDerivAt (fun t : ℝ => ε * ‖x + t • e‖ ^ 2)
      (ε * (2 * inner ℝ x e + 2 * t)) t := by
    simp only [hnorm]
    refine (((((hasDerivAt_id t).const_mul 2).mul_const _).const_add _).add
      ((hasDerivAt_id t).pow 2) |>.const_mul ε).congr_deriv ?_
    simp
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt (fun t : ℝ => u (x + t • e) + ε * ‖x + t • e‖ ^ 2)
      (fderiv ℝ u (x + t • e) e + ε * (2 * inner ℝ x e + 2 * t)) t := by
    filter_upwards [htend.eventually (hu.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hline t)).add (hsq t)
  have h₂ : HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • e) e + ε * (2 * inner ℝ x e + 2 * t))
      (fderiv ℝ (fderiv ℝ u) x e e + 2 * ε) 0 := by
    have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) (x + (0 : ℝ) • e) := by
      simpa using ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by simp)).hasFDerivAt
    have hd₁ : HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • e)) (fderiv ℝ (fderiv ℝ u) x e) 0 :=
      hd.comp_hasDerivAt (0 : ℝ) (hline 0)
    have hd₂ : HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • e) e)
        (fderiv ℝ (fderiv ℝ u) x e e) 0 := by
      simpa using hd₁.clm_apply (hasDerivAt_const (0 : ℝ) e)
    have hd₃ : HasDerivAt (fun t : ℝ => ε * (2 * inner ℝ x e + 2 * t)) (2 * ε) 0 := by
      refine ((((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add _).const_mul ε).congr_deriv ?_
      ring
    exact hd₂.add hd₃
  have hmax : IsLocalMax (fun t : ℝ => u (x + t • e) + ε * ‖x + t • e‖ ^ 2) 0 := by
    simpa [IsLocalMax, IsMaxFilter] using htend.eventually h
  have hd : deriv (fun t : ℝ => u (x + t • e) + ε * ‖x + t • e‖ ^ 2) =ᶠ[𝓝 0]
      fun t => fderiv ℝ u (x + t • e) e + ε * (2 * inner ℝ x e + 2 * t) :=
    h₁.mono fun _ ht => ht.deriv
  have := deriv_deriv_nonpos hmax h₁.self_of_nhds.continuousAt
  rw [hd.deriv_eq, h₂.deriv] at this
  simpa [iteratedFDeriv_two_apply] using this

variable [FiniteDimensional ℝ E] [Nontrivial E] {Ω : Set E}

/-- Where `u` is harmonic, `u + ε ‖x‖²` has no local maximum. -/
theorem not_isLocalMax (hu : HarmonicAt u x) {ε : ℝ} (hε : 0 < ε) :
    ¬ IsLocalMax (fun y => u y + ε * ‖y‖ ^ 2) x := by
  intro h
  have hsum : ∑ i, iteratedFDeriv ℝ 2 u x ![stdOrthonormalBasis ℝ E i,
      stdOrthonormalBasis ℝ E i] = 0 := by
    have := hu.2.self_of_nhds
    rwa [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis] at this
  have hle := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) =>
    second_deriv_le hu.1 ((stdOrthonormalBasis ℝ E).norm_eq_one i) h
  rw [Finset.sum_add_distrib, hsum, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hle
  have : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  exact hle.not_gt (by positivity)

/-- **The maximum principle**: the largest value is on the boundary. -/
theorem exists_frontier_ge (hu : HarmonicContOnCl u Ω) (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω, u x ≤ u y := by
  have hK : IsCompact (closure Ω) := hb.isCompact_closure
  have hstep {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ frontier Ω, ∀ x ∈ closure Ω,
      u x + ε * ‖x‖ ^ 2 ≤ u y + ε * ‖y‖ ^ 2 := by
    obtain ⟨y, hy, hmax⟩ := hK.exists_isMaxOn hne.closure
      (hu.2.add (by fun_prop : ContinuousOn (fun y : E => ε * ‖y‖ ^ 2) (closure Ω)))
    refine ⟨y, ?_, hmax⟩
    rw [hΩ.frontier_eq]
    refine ⟨hy, fun hyΩ => not_isLocalMax (hu.1 y hyΩ) hε ?_⟩
    exact hmax.isLocalMax (mem_of_superset (hΩ.mem_nhds hyΩ) subset_closure)
  have hF : IsCompact (frontier Ω) := hK.of_isClosed_subset isClosed_frontier
    frontier_subset_closure
  obtain ⟨y₀, hy₀, -⟩ := hstep one_pos
  obtain ⟨y, hy, hmax⟩ := hF.exists_isMaxOn ⟨y₀, hy₀⟩ (hu.2.mono frontier_subset_closure)
  obtain ⟨R, hR⟩ := hF.isBounded.exists_norm_le
  refine ⟨y, hy, fun x hx => le_of_forall_pos_le_add fun δ hδ => ?_⟩
  obtain ⟨z, hz, hle⟩ := hstep (ε := δ / (R ^ 2 + 1)) (by positivity)
  have h₁ : u z ≤ u y := hmax hz
  have h₂ : δ / (R ^ 2 + 1) * ‖z‖ ^ 2 ≤ δ := by
    have : ‖z‖ ^ 2 ≤ R ^ 2 + 1 := by nlinarith [hR z hz, norm_nonneg z]
    calc _ ≤ δ / (R ^ 2 + 1) * (R ^ 2 + 1) := by gcongr
      _ = δ := by field_simp
  have h₃ : 0 ≤ δ / (R ^ 2 + 1) * ‖x‖ ^ 2 := by positivity
  linarith [hle x hx]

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
  have h₁ := hmax x hx
  have h₂ := hmin x hx
  simp only [Pi.sub_apply, h hy, h hz, sub_self] at h₁ h₂
  linarith

end MathematicalPhysics
