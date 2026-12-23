module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The Compton shift

A photon hits an electron at rest and leaves in another direction. The
conservation of momentum and energy fixes how much its wavelength grows: the
growth depends on the angle alone.
-/

@[expose] public section

namespace ModernPhysics

open Real InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E]

/-- The energy of a particle with rest mass `m` and momentum `p`. A photon has `m = 0`. -/
noncomputable def energy (c m : ℝ) (p : E) : ℝ := √((m * c ^ 2) ^ 2 + (‖p‖ * c) ^ 2)

/-- The wavelength of a photon with momentum `p`. -/
noncomputable def wavelength (h : ℝ) (p : E) : ℝ := h / ‖p‖

theorem energy_photon {c : ℝ} (hc : 0 < c) (p : E) : energy c 0 p = ‖p‖ * c := by
  simp [energy, sqrt_sq (mul_nonneg (norm_nonneg p) hc.le)]

theorem energy_rest {c m : ℝ} (hm : 0 < m) : energy c m (0 : E) = m * c ^ 2 := by
  simp [energy, sqrt_sq (mul_nonneg hm.le (sq_nonneg c))]

variable [InnerProductSpace ℝ E]

/-- **The Compton shift.** The photon goes from momentum `p` to `p'`, and the
electron, at rest before, takes the difference `p - p'`. Energy is conserved
exactly when `λ' - λ = h / (m c) (1 - cos θ)`. -/
theorem compton_shift {c h m : ℝ} (hc : 0 < c) (hh : 0 < h) (hm : 0 < m) {p p' : E}
    (hp : p ≠ 0) (hp' : p' ≠ 0) :
    energy c 0 p + energy c m (0 : E) = energy c 0 p' + energy c m (p - p') ↔
      wavelength h p' - wavelength h p = h / (m * c) * (1 - cos (angle p p')) := by
  have hP : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hQ : 0 < ‖p'‖ := norm_pos_iff.mpr hp'
  have hnorm : ‖p - p'‖ ^ 2 = ‖p‖ ^ 2 - 2 * (cos (angle p p') * (‖p‖ * ‖p'‖)) + ‖p'‖ ^ 2 := by
    rw [cos_angle_mul_norm_mul_norm, norm_sub_sq_real]
  have hshift : wavelength h p' - wavelength h p = h / (m * c) * (1 - cos (angle p p')) ↔
      m * c * (‖p‖ - ‖p'‖) = ‖p‖ * ‖p'‖ * (1 - cos (angle p p')) := by
    rw [wavelength, wavelength, div_sub_div _ _ hQ.ne' hP.ne', div_mul_eq_mul_div,
      div_eq_div_iff (by positivity) (by positivity)]
    constructor
    · intro H
      refine mul_left_cancel₀ hh.ne' ?_
      linear_combination H
    · intro H
      linear_combination h * H
  rw [hshift, energy_photon hc, energy_photon hc, energy_rest hm, energy]
  constructor
  · intro H
    have hsq := sq_sqrt (show 0 ≤ (m * c ^ 2) ^ 2 + (‖p - p'‖ * c) ^ 2 by positivity)
    have hroot : √((m * c ^ 2) ^ 2 + (‖p - p'‖ * c) ^ 2) =
        ‖p‖ * c + m * c ^ 2 - ‖p'‖ * c := by linarith
    rw [hroot, mul_pow ‖p - p'‖, hnorm] at hsq
    refine mul_left_cancel₀ (show 2 * c ^ 2 ≠ 0 by positivity) ?_
    linear_combination hsq
  · intro H
    have hle : ‖p'‖ ≤ ‖p‖ := by
      have : 0 ≤ m * c * (‖p‖ - ‖p'‖) :=
        H ▸ mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right this (by positivity))
    have hsq : (m * c ^ 2) ^ 2 + (‖p - p'‖ * c) ^ 2 =
        (‖p‖ * c + m * c ^ 2 - ‖p'‖ * c) ^ 2 := by
      rw [mul_pow ‖p - p'‖, hnorm]
      linear_combination -2 * c ^ 2 * H
    rw [hsq, sqrt_sq]
    · ring
    · nlinarith [mul_le_mul_of_nonneg_right hle hc.le, mul_pos hm (pow_pos hc 2)]

end ModernPhysics
