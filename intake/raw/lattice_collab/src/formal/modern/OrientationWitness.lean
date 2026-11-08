import QuarterOrientation

/-! Recheck the V110 paired witness against the current imported original
`latticeVec`, physical scale, and integer field norm. The constants below are
the unchanged V110 `TransportCertificates.lean` witness, reproduced here to
make the intended-object bridge explicit, not to claim a new example. -/
namespace DesertOctavian.V129

def witnessMinusCoefficients : VecZ := ![1, -2, 4, 20, -2, -81, -51, -47]
def witnessPlusCoefficients : VecZ := ![0, -1, 5, 21, -3, -84, -53, -49]
def witnessMinus12 : VecZ := ![6, -6, 8, 2, 0, 0, 2, 4]
def witnessPlus12 : VecZ := ![0, -3, 10, -1, -6, 3, -4, -1]

theorem witness_lattice :
    latticeVec witnessMinusCoefficients = witnessMinus12 ∧
      latticeVec witnessPlusCoefficients = witnessPlus12 := by
  constructor <;> funext i <;> fin_cases i <;> decide

theorem witness_in_actual_shell : witnessMinus12 ∈ shell 3 ∧ witnessPlus12 ∈ shell 3 := by
  constructor
  · rw [mem_shell]
    constructor
    · exact ⟨witnessMinusCoefficients, witness_lattice.1⟩
    · decide
  · rw [mem_shell]
    constructor
    · exact ⟨witnessPlusCoefficients, witness_lattice.2⟩
    · decide

theorem witness_integer_forms :
    latticeN witnessMinusCoefficients = 3 ∧ latticeN witnessPlusCoefficients = 3 ∧
    latticeQ witnessMinusCoefficients = 1 ∧ latticeQ witnessPlusCoefficients = -1 ∧
    latticeC witnessMinusCoefficients = 1 ∧ latticeC witnessPlusCoefficients = 1 ∧
    latticeE witnessMinusCoefficients = 2 ∧ latticeE witnessPlusCoefficients = 1 := by
  decide

theorem witness_integer_outputs :
    latticeOrientation witnessMinusCoefficients = -3 ∧
    latticeOrientation witnessPlusCoefficients = 3 ∧
    latticeEvenPart witnessMinusCoefficients = 349 ∧
    latticeEvenPart witnessPlusCoefficients = 349 ∧
    latticeFieldInteger witnessMinusCoefficients = 241 ∧
    latticeFieldInteger witnessPlusCoefficients = 457 := by
  decide

theorem witness_physical_coordinates :
    normSq (physicalVec witnessMinus12) = 3 ∧
    normSq (physicalVec witnessPlus12) = 3 ∧
    cm2 (physicalVec witnessMinus12) = 1 / 2 ∧
    cm2 (physicalVec witnessPlus12) = -1 / 2 ∧
    cm3 (physicalVec witnessMinus12) = 1 / 3 ∧
    cm3 (physicalVec witnessPlus12) = 1 / 3 ∧
    cm6 (physicalVec witnessMinus12) = -1 / 2 ∧
    cm6 (physicalVec witnessPlus12) = -1 / 2 := by
  simp only [physicalVec, castZ, normSq, cm2, cm3, cm6,
    witnessMinus12, witnessPlus12, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

theorem witness_quarter_measurements :
    quarterTwo (physicalVec witnessMinus12) = 17 / 2 ∧
    quarterThree (physicalVec witnessMinus12) = 26 / 3 ∧
    quarterSix (physicalVec witnessMinus12) = 15 / 2 ∧
    quarterTwo (physicalVec witnessPlus12) = 17 / 2 ∧
    quarterThree (physicalVec witnessPlus12) = 26 / 3 ∧
    quarterSix (physicalVec witnessPlus12) = 15 / 2 := by
  rcases witness_physical_coordinates with ⟨hnm, hnp, hbm, hbp, hcm, hcp, hdm, hdp⟩
  norm_num [quarterTwo, quarterThree, quarterSix, hnm, hnp, hbm, hbp, hcm, hcp, hdm, hdp]

theorem witness_same_quarter_fiber :
    SameQuarterFiber (physicalVec (latticeVec witnessPlusCoefficients))
      (physicalVec (latticeVec witnessMinusCoefficients)) := by
  rw [witness_lattice.1, witness_lattice.2]
  rcases witness_quarter_measurements with ⟨h2m, h3m, h6m, h2p, h3p, h6p⟩
  exact ⟨witness_physical_coordinates.2.1.trans witness_physical_coordinates.1.symm,
    h2p.trans h2m.symm, h3p.trans h3m.symm, h6p.trans h6m.symm⟩

theorem witness_actual_scaled_field_norms :
    9 * fieldNormPoly (physicalVec witnessMinus12) = 241 ∧
    9 * fieldNormPoly (physicalVec witnessPlus12) = 457 := by
  rw [← witness_lattice.1, ← witness_lattice.2,
    latticeFieldInteger_eval, latticeFieldInteger_eval,
    witness_integer_outputs.2.2.2.2.1, witness_integer_outputs.2.2.2.2.2]
  norm_num

/-- This particular actual norm-three quarter fiber realizes exactly the two
integers. No assertion is made that every fiber has two occupied branches. -/
theorem witness_fiber_outputs (j : ℤ) :
    (∃ c : VecZ,
      SameQuarterFiber (physicalVec (latticeVec c))
        (physicalVec (latticeVec witnessMinusCoefficients)) ∧
      latticeFieldInteger c = j) ↔ j = 241 ∨ j = 457 := by
  constructor
  · rintro ⟨c, hq, hj⟩
    have h := sameQuarterFiber_at_most_two hq
    rw [hj, witness_integer_outputs.2.2.2.2.1,
      witness_integer_forms.1, witness_integer_outputs.1] at h
    norm_num at h
    exact h
  · rintro (rfl | rfl)
    · exact ⟨witnessMinusCoefficients, ⟨rfl, rfl, rfl, rfl⟩,
        witness_integer_outputs.2.2.2.2.1⟩
    · exact ⟨witnessPlusCoefficients, witness_same_quarter_fiber,
        witness_integer_outputs.2.2.2.2.2⟩

end DesertOctavian.V129
