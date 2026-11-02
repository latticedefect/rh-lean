import Mathlib
import Definitions.Def_AlgebraicCurve_LocalResidue
import Definitions.Def_AlgebraicCurve_CanonicalLocalResidueInstance
import Definitions.Def_P2M_Util

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

namespace P2MW.S_AlgebraicCurve_hasCanonicalLocalResidueK

open AlgebraicCurve

theorem solution
    (K F : Type*) [Field K] [Field F] [Algebra K F] :
    AlgebraicCurve.HasCanonicalLocalResidueK K F :=
  inferInstance

end S_AlgebraicCurve_hasCanonicalLocalResidueK
end P2MW
export P2MW.S_AlgebraicCurve_hasCanonicalLocalResidueK (solution)
