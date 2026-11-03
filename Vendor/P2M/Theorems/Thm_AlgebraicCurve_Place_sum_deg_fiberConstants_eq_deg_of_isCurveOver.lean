import Mathlib
import Vendor.P2M.Definitions.Def_AlgebraicCurve_ConstantFieldPullback
import Vendor.FLT.Definitions.Def_AlgebraicCurve_IsCurveOver
import P2M.Util
import Vendor.P2M.Sol.S_AlgebraicCurve_Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.Place.sum_deg_fiberConstants_eq_deg_of_isCurveOver
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [PerfectField K] [Algebra.IsAlgebraic K K'] [Algebra.IsIntegral F F']
    [Algebra.EssFiniteType K F] [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (v : AlgebraicCurve.Place K F) :
    ∑ W ∈ AlgebraicCurve.Place.fiberConstants K' F' v, (W.deg : ℤ) = v.deg := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_Place_sum_deg_fiberConstants_eq_deg_of_isCurveOver.solution
