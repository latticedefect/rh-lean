import ClassicalRH.Confluence.GoldenCycleWitness

/-!
# Finite golden mirror prototype

Exact integer-matrix identities for the two-dimensional golden block of the
level-167 Brandt witness.  This file makes no physical or RH claim.
-/

namespace September06GoldenMirrorPrototype

open Matrix
open ClassicalRH.Confluence.GoldenCycleWitness

/-- The two golden cycle vectors as the columns of one matrix. -/
def E : Matrix (Fin 15) (Fin 2) ℤ := fun i j =>
  if j = 0 then v1 i else v2 i

/-- The Brandt operator compressed to the ordered golden basis. -/
def M : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; -1, -1]

/-- The integral quarter-turn on the compressed block. -/
def R : Matrix (Fin 2) (Fin 2) ℤ :=
  !![0, -1; 1, 0]

/-- The golden plane is invariant under the Brandt matrix, with matrix `M`. -/
theorem brandt_mul_E : B * E = E * M := by decide

/-- Both columns of the golden plane have negative Fricke parity. -/
theorem fricke_mul_E : W * E = -E := by decide

/-- The quarter-turn is orthogonal. -/
theorem R_mul_transpose : R * R.transpose = 1 := by decide

/-- Squaring the quarter-turn gives minus the identity. -/
theorem R_sq : R * R = -1 := by decide

/-- The compressed Brandt block satisfies its golden polynomial. -/
theorem M_golden_relation : M * (M + 1) = 1 := by decide

/-- Quarter-turn conjugation exchanges `M` with its golden conjugate. -/
theorem R_conj_M : R * M * R.transpose = -1 - M := by decide

/-- After squaring, the two conjugate golden factors are inverse. -/
theorem squared_conjugates_mul :
    M ^ 2 * (R * (M ^ 2) * R.transpose) = 1 := by decide

/-- Summing the reciprocal squared blocks gives the scalar 3, the same
coefficient as the level-167 Hecke-2 Ward row sum. This is a finite identity,
not an identification of the golden plane with the photon line. -/
theorem squared_conjugates_sum :
    M ^ 2 + R * (M ^ 2) * R.transpose =
      (3 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by decide

#print axioms E
#print axioms M
#print axioms R
#print axioms brandt_mul_E
#print axioms fricke_mul_E
#print axioms R_mul_transpose
#print axioms R_sq
#print axioms M_golden_relation
#print axioms R_conj_M
#print axioms squared_conjugates_mul
#print axioms squared_conjugates_sum

end September06GoldenMirrorPrototype
