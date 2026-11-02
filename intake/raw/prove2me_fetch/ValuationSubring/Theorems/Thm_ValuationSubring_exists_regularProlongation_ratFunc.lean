import Mathlib
import Definitions.Def_AlgebraicCurve_RegularProlongation

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem ValuationSubring.exists_regularProlongation_ratFunc
    {L : Type*} [Field L] (A : ValuationSubring L) :
    ∃ R : AlgebraicCurve.RegularProlongation A (RatFunc L) (RatFunc (IsLocalRing.ResidueField A)),
      (∃ hX : (RatFunc.X : RatFunc L) ∈ R.integers,
        R.residue ⟨RatFunc.X, hX⟩ = RatFunc.X) ∧
      (∀ p : Polynomial A, ∃ hp : algebraMap (Polynomial L) (RatFunc L) (p.map A.subtype) ∈ R.integers,
        R.residue ⟨algebraMap (Polynomial L) (RatFunc L) (p.map A.subtype), hp⟩ =
          algebraMap (Polynomial (IsLocalRing.ResidueField A)) (RatFunc (IsLocalRing.ResidueField A))
            (p.map (IsLocalRing.residue A))) := by sorry
