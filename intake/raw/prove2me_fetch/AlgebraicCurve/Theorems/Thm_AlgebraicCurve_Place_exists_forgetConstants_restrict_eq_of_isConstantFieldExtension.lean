import Mathlib
import Definitions.Def_AlgebraicCurve_ConstantFieldPullback

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.Place.exists_forgetConstants_restrict_eq_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    {M : Type*} [Field M] [Algebra F M] [Algebra M F'] [IsScalarTower F M F']
    [Algebra K M] [IsScalarTower K M F'] [Algebra.IsIntegral M F']
    (V : AlgebraicCurve.Place K M) :
    ∃ W : AlgebraicCurve.Place K' F', (W.forgetConstants (K := K)).restrict M = V := by sorry
