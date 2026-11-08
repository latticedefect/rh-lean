import PhysicalLifts

/-! Integral field-norm values on the original physical octavian lattice.
The displayed quadratic forms are checked by ring normalization, not assumed. -/
namespace DesertOctavian

def latticeN (c : VecZ) : ℤ :=
  1 * c 0 ^ 2 +
  -2 * c 0 * c 2 +
  8 * c 0 * c 3 +
  3 * c 0 * c 6 +
  1 * c 1 ^ 2 +
  -4 * c 1 * c 2 +
  -2 * c 1 * c 5 +
  3 * c 1 * c 7 +
  7 * c 2 ^ 2 +
  -16 * c 2 * c 3 +
  1 * c 2 * c 4 +
  4 * c 2 * c 5 +
  -4 * c 2 * c 6 +
  -8 * c 2 * c 7 +
  31 * c 3 ^ 2 +
  1 * c 3 * c 5 +
  16 * c 3 * c 6 +
  6 * c 3 * c 7 +
  1 * c 4 ^ 2 +
  2 * c 5 ^ 2 +
  -6 * c 5 * c 7 +
  3 * c 6 ^ 2 +
  6 * c 7 ^ 2

def latticeQ (c : VecZ) : ℤ :=
  2 * c 0 * c 1 +
  -4 * c 0 * c 2 +
  3 * c 0 * c 3 +
  -3 * c 0 * c 5 +
  6 * c 0 * c 7 +
  -2 * c 1 * c 2 +
  8 * c 1 * c 3 +
  -1 * c 1 * c 4 +
  3 * c 1 * c 6 +
  4 * c 2 ^ 2 +
  -21 * c 2 * c 3 +
  5 * c 2 * c 5 +
  -8 * c 2 * c 6 +
  -8 * c 2 * c 7 +
  16 * c 3 ^ 2 +
  8 * c 3 * c 4 +
  -16 * c 3 * c 5 +
  6 * c 3 * c 6 +
  32 * c 3 * c 7 +
  2 * c 4 * c 5 +
  -6 * c 5 * c 6 +
  12 * c 6 * c 7

def latticeC (c : VecZ) : ℤ :=
  2 * c 0 * c 2 +
  3 * c 0 * c 4 +
  5 * c 1 * c 3 +
  3 * c 1 * c 5 +
  -3 * c 1 * c 7 +
  -2 * c 2 ^ 2 +
  -8 * c 2 * c 3 +
  -4 * c 2 * c 4 +
  -4 * c 2 * c 5 +
  3 * c 2 * c 6 +
  12 * c 3 ^ 2 +
  16 * c 3 * c 4 +
  -9 * c 3 * c 5 +
  24 * c 3 * c 7 +
  6 * c 4 * c 6 +
  -3 * c 5 ^ 2 +
  6 * c 5 * c 7

def latticeE (c : VecZ) : ℤ :=
  1 * c 0 * c 1 +
  -5 * c 0 * c 3 +
  -3 * c 0 * c 5 +
  3 * c 0 * c 7 +
  -3 * c 1 * c 2 +
  8 * c 1 * c 3 +
  -2 * c 1 * c 4 +
  3 * c 1 * c 6 +
  4 * c 2 ^ 2 +
  -4 * c 2 * c 3 +
  4 * c 2 * c 4 +
  6 * c 2 * c 5 +
  -4 * c 2 * c 6 +
  -7 * c 2 * c 7 +
  -24 * c 3 ^ 2 +
  1 * c 3 * c 4 +
  -16 * c 3 * c 5 +
  -9 * c 3 * c 6 +
  16 * c 3 * c 7 +
  4 * c 4 * c 5 +
  -6 * c 4 * c 7 +
  -6 * c 5 * c 6 +
  6 * c 6 * c 7

theorem latticeN_eval (c : VecZ) :
    normSq (physicalVec (latticeVec c)) = (latticeN c : ℝ) := by
  simp only [normSq, physicalVec, castZ, Pi.smul_apply,
    smul_eq_mul, latticeVec_apply, Generations.octB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, latticeN]
  push_cast
  ring

theorem latticeQ_eval (c : VecZ) :
    2 * cm2 (physicalVec (latticeVec c)) = (latticeQ c : ℝ) := by
  simp only [cm2, physicalVec, castZ, Pi.smul_apply,
    smul_eq_mul, latticeVec_apply, Generations.octB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, latticeQ]
  push_cast
  ring

theorem latticeC_eval (c : VecZ) :
    3 * cm3 (physicalVec (latticeVec c)) = (latticeC c : ℝ) := by
  simp only [cm3, physicalVec, castZ, Pi.smul_apply,
    smul_eq_mul, latticeVec_apply, Generations.octB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, latticeC]
  push_cast
  ring

theorem latticeE_eval (c : VecZ) :
    cm2 (physicalVec (latticeVec c)) - 3 * cm6 (physicalVec (latticeVec c)) = (latticeE c : ℝ) := by
  simp only [cm2, cm6, physicalVec, castZ, Pi.smul_apply,
    smul_eq_mul, latticeVec_apply, Generations.octB, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, latticeE]
  push_cast
  ring

theorem fieldNormPoly_integral_form (u : VecR) :
    9 * fieldNormPoly u =
      (3 * normSq u ^ 2 + (2 * cm2 u) ^ 2 +
        2 * (2 * cm2 u) * (cm2 u - 3 * cm6 u) -
        2 * (cm2 u - 3 * cm6 u) ^ 2 - (3 * cm3 u) ^ 2) ^ 2 -
      2 * (3 * normSq u * (2 * cm2 u) -
        (3 * cm3 u) * ((2 * cm2 u) - 2 * (cm2 u - 3 * cm6 u))) ^ 2 := by
  unfold fieldNormPoly
  ring

def latticeFieldInteger (c : VecZ) : ℤ :=
  (3 * latticeN c ^ 2 + latticeQ c ^ 2 + 2 * latticeQ c * latticeE c -
    2 * latticeE c ^ 2 - latticeC c ^ 2) ^ 2 -
  2 * (3 * latticeN c * latticeQ c - latticeC c * (latticeQ c - 2 * latticeE c)) ^ 2

theorem latticeFieldInteger_eval (c : VecZ) :
    9 * fieldNormPoly (physicalVec (latticeVec c)) = (latticeFieldInteger c : ℝ) := by
  rw [fieldNormPoly_integral_form, latticeN_eval, latticeQ_eval, latticeC_eval,
    latticeE_eval]
  simp only [latticeFieldInteger, Int.cast_sub, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat]

/-- Universal integrality, over every point of the original physical lattice. -/
theorem physical_fieldNorm_integral {k : VecZ} (hk : IsOctavian k) :
    ∃ a : ℤ, 9 * fieldNormPoly (physicalVec k) = (a : ℝ) := by
  obtain ⟨c, rfl⟩ := hk
  exact ⟨latticeFieldInteger c, latticeFieldInteger_eval c⟩

#print axioms latticeN_eval
#print axioms latticeQ_eval
#print axioms latticeC_eval
#print axioms latticeE_eval
#print axioms fieldNormPoly_integral_form
#print axioms physical_fieldNorm_integral
end DesertOctavian
