-- GENERATED statement from intake/raw/plans_2026-11-01/hodge/Hodge.lean@eb3c3fce (whole file; commit eb3c3fce, Hodge-form equivalences) :: RH.Hodge.hodgeHyp_of_inequality
-- (intake copy intake/raw/plans_2026-11-01/hodge/Hodge.lean; laid out at the pin as module Plans.Nov01.Hodge = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hodge_hodgeHyp_of_inequality
import Definitions.Def_RH_Tower_Hodge
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.Hodge

section
open Matrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- If B H H > 0 and B(D,D)B(H,H) <= B(D,H)^2 for all D, then the Hodge hypothesis HodgeHyp B H holds. -/
@[blueprint "thm:rh-hodge-hodgehyp-of-inequality"]
theorem hodgeHyp_of_inequality {B : LinearMap.BilinForm ℝ V} {H : V} (hH : 0 < B H H)
    (h : ∀ D, B D D * B H H ≤ B D H ^ 2) : HodgeHyp B H := by p2m_exact_reverting @P2MW.S_RH_Hodge_hodgeHyp_of_inequality.solution

end

end RH.Hodge
