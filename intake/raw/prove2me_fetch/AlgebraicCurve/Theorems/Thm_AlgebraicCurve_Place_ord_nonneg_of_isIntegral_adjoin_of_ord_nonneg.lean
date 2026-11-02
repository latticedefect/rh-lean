import Definitions.Def_AlgebraicCurve_DivisorClassGroup

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

theorem AlgebraicCurve.Place.ord_nonneg_of_isIntegral_adjoin_of_ord_nonneg {K F : Type*} [Field K] [Field F]
    [Algebra K F] (v : AlgebraicCurve.Place K F) {j u : F} (hu : IsIntegral (Algebra.adjoin K {j}) u)
    (hj : 0 ≤ v.ord j) : 0 ≤ v.ord u := by sorry
