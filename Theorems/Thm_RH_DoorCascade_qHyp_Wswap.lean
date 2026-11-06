-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.qHyp_Wswap
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_qHyp_Wswap
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The form qHyp(a,b) = ||a||^2 - ||b||^2 changes sign under Wswap, which exchanges the two components. -/
@[blueprint "thm:rh-doorcascade-qhyp-wswap"]
theorem qHyp_Wswap (x : E × E) : qHyp (Wswap x) = -qHyp x := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_qHyp_Wswap.solution

end

end RH.DoorCascade
