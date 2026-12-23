module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# Pair production needs a nucleus

A photon has energy `E = |p|`, and a particle of mass `m` has energy
`√(p² + m²)`, in units where `c = 1`. An electron and a positron always have more
energy than a photon with their total momentum. So a photon alone cannot turn
into a pair, however large its energy: something else must take up momentum.
-/

@[expose] public section

namespace NuclearPhysics

variable {V : Type*} [NormedAddCommGroup V]

/-- The energy of a particle of mass `m` and momentum `p`, with `c = 1`. -/
noncomputable def energy (m : ℝ) (p : V) : ℝ := √(‖p‖ ^ 2 + m ^ 2)

/-- A particle with mass has more energy than a photon of the same momentum. -/
theorem norm_lt_energy {m : ℝ} (hm : m ≠ 0) (p : V) : ‖p‖ < energy m p :=
  Real.lt_sqrt_of_sq_lt (lt_add_of_pos_right _ (by positivity))

/-- **A photon cannot become a pair in empty space.** Energy and momentum are
never both conserved. -/
theorem energy_not_conserved {m : ℝ} (hm : m ≠ 0) {photon electron positron : V}
    (momentum : photon = electron + positron) :
    ‖photon‖ ≠ energy m electron + energy m positron := by
  rw [momentum]
  exact ((norm_add_le _ _).trans_lt
    (add_lt_add (norm_lt_energy hm _) (norm_lt_energy hm _))).ne

end NuclearPhysics
