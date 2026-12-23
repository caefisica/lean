module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The Compton shift

A photon hits an electron at rest and leaves in another direction. The
conservation of momentum and energy fixes how much its wavelength grows: the
growth depends on the angle alone.

Both the conservation of energy and the formula for the wavelength are equivalent
to the same equation between the momenta `p` and `p'` of the photon,
`m c (|p| - |p'|) = |p| |p'| (1 - cos θ)`.
-/

@[expose] public section

namespace ModernPhysics

open Real InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E]

/-- The energy of a particle with rest mass `m` and momentum `p`. A photon has `m = 0`. -/
noncomputable def energy (c m : ℝ) (p : E) : ℝ := √((m * c ^ 2) ^ 2 + (‖p‖ * c) ^ 2)

/-- The wavelength of a photon with momentum `p`. -/
noncomputable def wavelength (h : ℝ) (p : E) : ℝ := h / ‖p‖

variable {c h m : ℝ}

theorem energy_photon (hc : 0 < c) (p : E) : energy c 0 p = ‖p‖ * c := by
  simp [energy, sqrt_sq (mul_nonneg (norm_nonneg p) hc.le)]

theorem energy_rest (hm : 0 < m) : energy c m (0 : E) = m * c ^ 2 := by
  simp [energy, sqrt_sq (mul_nonneg hm.le (sq_nonneg c))]

variable [InnerProductSpace ℝ E] {p p' : E}

/-- The law of cosines for the momentum that the electron takes. -/
theorem norm_sub_sq_eq_cos (p p' : E) :
    ‖p - p'‖ ^ 2 = ‖p‖ ^ 2 - 2 * (cos (angle p p') * (‖p‖ * ‖p'‖)) + ‖p'‖ ^ 2 := by
  rw [cos_angle_mul_norm_mul_norm, norm_sub_sq_real]

theorem wavelength_shift_iff (hc : 0 < c) (hh : 0 < h) (hm : 0 < m) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    wavelength h p' - wavelength h p = h / (m * c) * (1 - cos (angle p p')) ↔
      m * c * (‖p‖ - ‖p'‖) = ‖p‖ * ‖p'‖ * (1 - cos (angle p p')) := by
  have hP : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hP' : 0 < ‖p'‖ := norm_pos_iff.mpr hp'
  have hdiff : wavelength h p' - wavelength h p - h / (m * c) * (1 - cos (angle p p')) =
      h / (m * c * ‖p‖ * ‖p'‖) *
        (m * c * (‖p‖ - ‖p'‖) - ‖p‖ * ‖p'‖ * (1 - cos (angle p p'))) := by
    rw [wavelength, wavelength]
    field_simp
  have hfactor : h / (m * c * ‖p‖ * ‖p'‖) ≠ 0 := by positivity
  rw [← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hfactor, sub_eq_zero]

/-- The electron ends with the energy that the photon loses, plus its rest energy
`m c²`. Squaring removes the root in the energy of the electron. -/
theorem energy_conserved_iff (hc : 0 < c) (hm : 0 < m) :
    energy c 0 p + energy c m (0 : E) = energy c 0 p' + energy c m (p - p') ↔
      m * c * (‖p‖ - ‖p'‖) = ‖p‖ * ‖p'‖ * (1 - cos (angle p p')) := by
  have hsquares : (‖p‖ * c + m * c ^ 2 - ‖p'‖ * c) ^ 2 -
      ((m * c ^ 2) ^ 2 + (‖p - p'‖ * c) ^ 2) =
        2 * c ^ 2 * (m * c * (‖p‖ - ‖p'‖) - ‖p‖ * ‖p'‖ * (1 - cos (angle p p'))) := by
    rw [mul_pow ‖p - p'‖, norm_sub_sq_eq_cos]
    ring
  rw [energy_photon hc, energy_photon hc, energy_rest hm, energy]
  constructor
  · intro hconserved
    have hroot : √((m * c ^ 2) ^ 2 + (‖p - p'‖ * c) ^ 2) = ‖p‖ * c + m * c ^ 2 - ‖p'‖ * c := by
      linarith
    rw [← hroot, sq_sqrt (by positivity), sub_self, eq_comm, mul_eq_zero, sub_eq_zero] at hsquares
    exact hsquares.resolve_left (by positivity)
  · intro hshift
    rw [hshift, sub_self, mul_zero, sub_eq_zero] at hsquares
    -- The photon does not gain energy, so the electron's energy is the positive root.
    have hloss : 0 ≤ ‖p‖ - ‖p'‖ := by
      have : 0 ≤ m * c * (‖p‖ - ‖p'‖) :=
        hshift ▸ mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _))
      exact nonneg_of_mul_nonneg_right this (by positivity)
    have hpositive : 0 ≤ ‖p‖ * c + m * c ^ 2 - ‖p'‖ * c := by
      have : 0 ≤ (‖p‖ - ‖p'‖) * c + m * c ^ 2 := by positivity
      linarith
    rw [← hsquares, sqrt_sq hpositive]
    ring

/-- **The Compton shift.** The photon goes from momentum `p` to `p'`, and the
electron, at rest before, takes the difference `p - p'`. Energy is conserved
exactly when `λ' - λ = h / (m c) (1 - cos θ)`. -/
theorem compton_shift (hc : 0 < c) (hh : 0 < h) (hm : 0 < m) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    energy c 0 p + energy c m (0 : E) = energy c 0 p' + energy c m (p - p') ↔
      wavelength h p' - wavelength h p = h / (m * c) * (1 - cos (angle p p')) := by
  rw [energy_conserved_iff hc hm, wavelength_shift_iff hc hh hm hp hp']

end ModernPhysics
