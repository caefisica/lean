module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing

/-!
# The ladder of angular momentum

Three operators with `[Jx, Jy] = iħ Jz`, and the two relations that follow by
turning the axes, are an angular momentum: orbital, a spin of any size, or a sum
of both. The commutators alone give the ladder operators `J± = Jx ± i Jy`:

* `J±` moves the value of `Jz` by `±ħ`.
* `Jz` commutes with `J² = Jx² + Jy² + Jz²`, so both can have definite values at
  once.
* `J∓ J± = J² - Jz² ∓ ħ Jz`, which gives the norm of `J± |j, m⟩`.
-/

@[expose] public section

namespace QuantumMechanics

open Complex

section Commutators

variable {A : Type*} [Ring A] [Algebra ℂ A] {Jx Jy Jz : A} {ħ : ℂ}

/-- `[Jz, J₊] = ħ J₊`. -/
theorem commutator_raising (hyz : Jy * Jz - Jz * Jy = (I * ħ) • Jx)
    (hzx : Jz * Jx - Jx * Jz = (I * ħ) • Jy) :
    Jz * (Jx + I • Jy) - (Jx + I • Jy) * Jz = ħ • (Jx + I • Jy) := by
  have hsplit : Jz * (Jx + I • Jy) - (Jx + I • Jy) * Jz =
      (Jz * Jx - Jx * Jz) - I • (Jy * Jz - Jz * Jy) := by
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [hsplit, hyz, hzx]
  match_scalars
  · ring
  · linear_combination -ħ * I_sq

/-- `[Jz, J₋] = -ħ J₋`. -/
theorem commutator_lowering (hyz : Jy * Jz - Jz * Jy = (I * ħ) • Jx)
    (hzx : Jz * Jx - Jx * Jz = (I * ħ) • Jy) :
    Jz * (Jx - I • Jy) - (Jx - I • Jy) * Jz = -ħ • (Jx - I • Jy) := by
  have hsplit : Jz * (Jx - I • Jy) - (Jx - I • Jy) * Jz =
      (Jz * Jx - Jx * Jz) + I • (Jy * Jz - Jz * Jy) := by
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    module
  rw [hsplit, hyz, hzx]
  match_scalars
  · ring
  · linear_combination ħ * I_sq

/-- `Jz` commutes with `J²`. -/
theorem commutator_square (hyz : Jy * Jz - Jz * Jy = (I * ħ) • Jx)
    (hzx : Jz * Jx - Jx * Jz = (I * ħ) • Jy) :
    Jz * (Jx * Jx + Jy * Jy + Jz * Jz) - (Jx * Jx + Jy * Jy + Jz * Jz) * Jz = 0 := by
  have hsplit : Jz * (Jx * Jx + Jy * Jy + Jz * Jz) - (Jx * Jx + Jy * Jy + Jz * Jz) * Jz =
      (Jz * Jx - Jx * Jz) * Jx + Jx * (Jz * Jx - Jx * Jz)
        - (Jy * Jz - Jz * Jy) * Jy - Jy * (Jy * Jz - Jz * Jy) := by
    noncomm_ring
  rw [hsplit, hyz, hzx]
  simp only [smul_mul_assoc, mul_smul_comm]
  module

/-- `J₋ J₊ = J² - Jz² - ħ Jz`. -/
theorem lowering_mul_raising (hxy : Jx * Jy - Jy * Jx = (I * ħ) • Jz) :
    (Jx - I • Jy) * (Jx + I • Jy) =
      (Jx * Jx + Jy * Jy + Jz * Jz) - Jz * Jz - ħ • Jz := by
  simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, sub_eq_iff_eq_add.mp hxy]
  match_scalars <;> first | ring1 | linear_combination -I_sq | linear_combination ħ * I_sq

/-- `J₊ J₋ = J² - Jz² + ħ Jz`. -/
theorem raising_mul_lowering (hxy : Jx * Jy - Jy * Jx = (I * ħ) • Jz) :
    (Jx + I • Jy) * (Jx - I • Jy) =
      (Jx * Jx + Jy * Jy + Jz * Jz) - Jz * Jz + ħ • Jz := by
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, sub_eq_iff_eq_add.mp hxy]
  match_scalars <;> first | ring1 | linear_combination -I_sq | linear_combination -ħ * I_sq

end Commutators

section States

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {Jx Jy Jz : Module.End ℂ V} {ħ m c : ℂ}
  {v : V}

/-- An operator `J` with `[Jz, J] = s J` moves the value of `Jz` by `s`. -/
theorem apply_ladder {J : Module.End ℂ V} {s : ℂ} (h : Jz * J - J * Jz = s • J)
    (hv : Jz v = m • v) : Jz (J v) = (m + s) • J v := by
  have hJ := LinearMap.congr_fun (sub_eq_iff_eq_add.mp h) v
  rw [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, hv,
    map_smul] at hJ
  rw [hJ, add_smul, add_comm]

/-- **One step up.** If `Jz` has the value `m` in the state `v`, it has the value
`m + ħ` in `J₊ v`, unless `J₊ v` is zero. -/
theorem apply_raising (hyz : Jy * Jz - Jz * Jy = (I * ħ) • Jx)
    (hzx : Jz * Jx - Jx * Jz = (I * ħ) • Jy) (hv : Jz v = m • v) :
    Jz ((Jx + I • Jy) v) = (m + ħ) • (Jx + I • Jy) v :=
  apply_ladder (commutator_raising hyz hzx) hv

/-- **One step down.** If `Jz` has the value `m` in the state `v`, it has the
value `m - ħ` in `J₋ v`, unless `J₋ v` is zero. -/
theorem apply_lowering (hyz : Jy * Jz - Jz * Jy = (I * ħ) • Jx)
    (hzx : Jz * Jx - Jx * Jz = (I * ħ) • Jy) (hv : Jz v = m • v) :
    Jz ((Jx - I • Jy) v) = (m - ħ) • (Jx - I • Jy) v := by
  rw [sub_eq_add_neg m ħ]
  exact apply_ladder (commutator_lowering hyz hzx) hv

/-- **The size of a step.** Where `J²` has the value `c` and `Jz` the value `m`,
`J₋ J₊` multiplies the state by `c - m² - ħ m`. With `c = ħ² j (j + 1)` and `ħ m`
for `m`, that is `ħ² (j (j + 1) - m (m + 1))`. -/
theorem apply_lowering_raising (hxy : Jx * Jy - Jy * Jx = (I * ħ) • Jz) (hv : Jz v = m • v)
    (hc : (Jx * Jx + Jy * Jy + Jz * Jz) v = c • v) :
    (Jx - I • Jy) ((Jx + I • Jy) v) = (c - m ^ 2 - ħ * m) • v := by
  rw [← mul_apply_eq_comp, lowering_mul_raising hxy, LinearMap.sub_apply,
    LinearMap.sub_apply, hc, mul_apply_eq_comp, LinearMap.smul_apply, hv, map_smul, hv]
  module

end States

end QuantumMechanics
