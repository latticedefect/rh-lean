import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Concrete Brandt mode ledgers at the golden levels 23 and 67

The literals are the exact Sage `BrandtModule(P).hecke_matrix(2)`, endpoint
matrix, and reciprocal monodromy metric from receipt 316. These are finite
certificates, not all-index towers or a proof of infinitely many golden levels.
-/

namespace RHClose.GoldenLevels23_67

open Matrix

noncomputable section

def B23 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 2, 0;
     1, 1, 1;
     0, 3, 0]

def metric23 : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.diagonal ![1 / 2, 1, 1 / 3]

def strict23 : Matrix (Fin 3) (Fin 2) ℚ :=
  !![1, 0;
     0, 1;
     -(3 / 2), -3]

def photon23 : Fin 3 → ℚ := ![1, 1, 1]

def full23 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![1, 1, 0;
     1, 0, 1;
     1, -(3 / 2), -3]

theorem B23_photon : B23 *ᵥ photon23 = 3 • photon23 := by decide +kernel

theorem B23_eichler : B23ᵀ * metric23 = metric23 * B23 := by decide +kernel

theorem B23_strict_golden :
    (B23 * B23 + B23 - 1) * strict23 = 0 := by decide +kernel

theorem full23_det : full23.det = 11 / 2 := by decide +kernel

/-- The endpoint at level 23 is the identity: its golden pair is Fricke-even. -/
def W23 : Matrix (Fin 3) (Fin 3) ℚ := 1

theorem W23_strict_even : W23 * strict23 = strict23 := by simp [W23]

def B67 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 2, 0, 0, 0, 0;
     1, 0, 1, 1, 0, 0;
     0, 1, 0, 1, 0, 1;
     0, 1, 1, 0, 1, 0;
     0, 0, 0, 1, 0, 2;
     0, 0, 1, 0, 2, 0]

def W67 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, 1;
     0, 0, 0, 0, 1, 0]

def metric67 : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.diagonal ![1 / 2, 1, 1, 1, 1, 1]

def strict67 : Matrix (Fin 6) (Fin 2) ℚ :=
  !![1, 0;
     0, 1;
     -(3 / 4), -1;
     -(3 / 4), -1;
     1 / 2, 1 / 2;
     1 / 2, 1 / 2]

def shifted67 : Matrix (Fin 6) (Fin 2) ℚ :=
  !![0, 0;
     0, 0;
     1, 0;
     -1, 0;
     0, 1;
     0, -1]

def photon67 : Fin 6 → ℚ := ![1, 1, 1, 1, 1, 1]
def wild67 : Fin 6 → ℚ := ![2, 1, 0, 0, -1, -1]

def full67 : Matrix (Fin 6) (Fin 6) ℚ :=
  !![1, 1, 0, 0, 0, 2;
     1, 0, 1, 0, 0, 1;
     1, -(3 / 4), -1, 1, 0, 0;
     1, -(3 / 4), -1, -1, 0, 0;
     1, 1 / 2, 1 / 2, 0, 1, -1;
     1, 1 / 2, 1 / 2, 0, -1, -1]

theorem B67_photon : B67 *ᵥ photon67 = 3 • photon67 := by decide +kernel

theorem B67_eichler : B67ᵀ * metric67 = metric67 * B67 := by decide +kernel

theorem W67_involution : W67 * W67 = 1 := by decide +kernel

theorem W67_commutes_B67 : W67 * B67 = B67 * W67 := by decide +kernel

theorem B67_strict_golden :
    (B67 * B67 + B67 - 1) * strict67 = 0 := by decide +kernel

theorem B67_shifted_golden :
    (B67 * B67 + 3 • B67 + 1) * shifted67 = 0 := by decide +kernel

theorem B67_wild : B67 *ᵥ wild67 = 2 • wild67 := by decide +kernel

theorem W67_strict_even : W67 * strict67 = strict67 := by decide +kernel

theorem W67_shifted_odd : W67 * shifted67 = -shifted67 := by decide +kernel

theorem W67_wild_even : W67 *ᵥ wild67 = wild67 := by decide +kernel

theorem strict_shifted_metric_orthogonal :
    strict67ᵀ * metric67 * shifted67 = 0 := by decide +kernel

theorem full67_det : full67.det = 55 / 2 := by decide +kernel

end

end RHClose.GoldenLevels23_67

#print axioms RHClose.GoldenLevels23_67.B23_photon
#print axioms RHClose.GoldenLevels23_67.B23_eichler
#print axioms RHClose.GoldenLevels23_67.B23_strict_golden
#print axioms RHClose.GoldenLevels23_67.full23_det
#print axioms RHClose.GoldenLevels23_67.W23_strict_even
#print axioms RHClose.GoldenLevels23_67.B67_photon
#print axioms RHClose.GoldenLevels23_67.B67_eichler
#print axioms RHClose.GoldenLevels23_67.W67_involution
#print axioms RHClose.GoldenLevels23_67.W67_commutes_B67
#print axioms RHClose.GoldenLevels23_67.B67_strict_golden
#print axioms RHClose.GoldenLevels23_67.B67_shifted_golden
#print axioms RHClose.GoldenLevels23_67.B67_wild
#print axioms RHClose.GoldenLevels23_67.W67_strict_even
#print axioms RHClose.GoldenLevels23_67.W67_shifted_odd
#print axioms RHClose.GoldenLevels23_67.W67_wild_even
#print axioms RHClose.GoldenLevels23_67.strict_shifted_metric_orthogonal
#print axioms RHClose.GoldenLevels23_67.full67_det
