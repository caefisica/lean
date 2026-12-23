module

public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Principal stresses

A symmetric stress tensor has three perpendicular axes along which the traction
is parallel to the normal. The shear traction on any plane is at most half the
difference between the largest and the smallest principal stress, and the planes
at 45° between those two axes reach that value.
-/

@[expose] public section

namespace Seismology

open Matrix

/-- **The principal axes exist**: three perpendicular unit normals `b i` with
traction `s i • b i`. -/
theorem exists_principal_axes (σ : Matrix (Fin 3) (Fin 3) ℝ) (hσ : σ.IsSymm) :
    ∃ (b : Fin 3 → Fin 3 → ℝ) (s : Fin 3 → ℝ),
      (∀ i j, b i ⬝ᵥ b j = if i = j then 1 else 0) ∧ ∀ i, σ *ᵥ b i = s i • b i := by
  have h : σ.IsHermitian := by rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun i => h.eigenvectorBasis i, h.eigenvalues, fun i j => ?_,
    h.mulVec_eigenvectorBasis⟩
  have := h.eigenvectorBasis.inner_eq_ite j i
  simpa [EuclideanSpace.inner_eq_star_dotProduct, eq_comm] using this

/-- The shear traction along `t` on the plane of normal `n`. The coordinates are
those of the principal axes, where the traction is `(s i * n i)`. -/
def shear (s n t : Fin 3 → ℝ) : ℝ := ∑ i, s i * n i * t i

/-- **The shear is at most half the difference** of the extreme stresses. -/
theorem abs_shear_le {s n t : Fin 3 → ℝ} {m M : ℝ} (hm : ∀ i, m ≤ s i) (hM : ∀ i, s i ≤ M)
    (hn : n ⬝ᵥ n = 1) (ht : t ⬝ᵥ t = 1) (hnt : n ⬝ᵥ t = 0) :
    |shear s n t| ≤ (M - m) / 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at hn ht hnt
  have hlow (i : Fin 3) (x : ℝ) : 0 ≤ (s i - m) * x ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hm i)) (sq_nonneg x)
  have hhigh (i : Fin 3) (x : ℝ) : 0 ≤ (M - s i) * x ^ 2 :=
    mul_nonneg (sub_nonneg.mpr (hM i)) (sq_nonneg x)
  rw [shear, Fin.sum_univ_three, abs_le]
  constructor
  · linear_combination (hlow 0 (n 0 + t 0) + hlow 1 (n 1 + t 1) + hlow 2 (n 2 + t 2)
      + hhigh 0 (n 0 - t 0) + hhigh 1 (n 1 - t 1) + hhigh 2 (n 2 - t 2)) / 4
      + (M - m) / 4 * (hn + ht) - (M + m) / 2 * hnt
  · linear_combination (hhigh 0 (n 0 + t 0) + hhigh 1 (n 1 + t 1) + hhigh 2 (n 2 + t 2)
      + hlow 0 (n 0 - t 0) + hlow 1 (n 1 - t 1) + hlow 2 (n 2 - t 2)) / 4
      + (M - m) / 4 * (hn + ht) + (M + m) / 2 * hnt

/-- **At angle `θ` between two principal axes** the shear is
`(s j - s i) / 2 * sin 2θ`. At 45° it is half the difference. -/
theorem shear_eq (s : Fin 3 → ℝ) (θ : ℝ) :
    shear s ![Real.cos θ, Real.sin θ, 0] ![-Real.sin θ, Real.cos θ, 0] =
      (s 1 - s 0) / 2 * Real.sin (2 * θ) := by
  rw [Real.sin_two_mul]
  simp [shear, Fin.sum_univ_three]
  ring

end Seismology
