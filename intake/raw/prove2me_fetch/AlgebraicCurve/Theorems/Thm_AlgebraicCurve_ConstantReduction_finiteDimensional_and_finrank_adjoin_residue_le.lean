import Mathlib
import Definitions.Def_AlgebraicCurve_ConstantReduction

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve

theorem AlgebraicCurve.ConstantReduction.finiteDimensional_and_finrank_adjoin_residue_le
    {L : Type*} [Field L] {A : ValuationSubring L} {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : ConstantReduction A F Fbar)
    (f : R.integers) (hf : Transcendental (IsLocalRing.ResidueField A) (R.residue f))
    [FiniteDimensional (IntermediateField.adjoin L ({(f : F)} : Set F)) F] :
    FiniteDimensional
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue f} : Set Fbar)) Fbar ∧
      Module.finrank
          (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue f} : Set Fbar)) Fbar ≤
        Module.finrank (IntermediateField.adjoin L ({(f : F)} : Set F)) F := by sorry
