-- GENERATED statement from intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean@9fece8ad (whole file; commit 9fece8ad, the cascade door's strip-level pieces) :: RH.DoorCascade.isHodgeNeg_of_nonneg
-- (intake copy intake/raw/plans_2026-11-03/door_cascade/DoorCascade.lean; laid out at the pin as module Plans.Nov03.DoorCascade = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DoorCascade_isHodgeNeg_of_nonneg
import Definitions.Def_RH_Tower_DoorCascade
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.DoorCascade

section
open scoped RealInnerProductSpace
open Filter Topology
open RH.Thesis RH.WeilCS
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Every non-negative real number a is a Hodge negative (IsHodgeNeg a), realised by the form diag(1, -1) on R^2. -/
@[blueprint "thm:rh-doorcascade-ishodgeneg-of-nonneg"]
theorem isHodgeNeg_of_nonneg {a : ℝ} (ha : 0 ≤ a) : IsHodgeNeg a := by p2m_exact_reverting @P2MW.S_RH_DoorCascade_isHodgeNeg_of_nonneg.solution

end

end RH.DoorCascade
