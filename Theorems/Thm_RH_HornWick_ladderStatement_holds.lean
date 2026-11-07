-- GENERATED statement from intake/raw/plans_2026-11-03/horn_v2/HornWick.lean@348a7cff (whole file; commit 348a7cff, the jitterbug / photon-shedding / Brandt-level route: rh_of_shedIsWeil, rh_of_door (kept whole; Part A, a copy of ArchSplit, stays as unnoded helpers)) :: RH.Plans.HornWick.ladderStatement_holds
-- (intake copy intake/raw/plans_2026-11-03/horn_v2/HornWick.lean; laid out at the pin as module Plans.Nov03.HornWick = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit41 (Stage 2 spans; namespaces `RH.Plans.RHCurves` -> `RH.RHCurves`, `RH.Plans.Horn` -> `RH.Horn`, `RH.Plans.HornWick` -> `RH.HornWick`, `RH.Plans.SheetSwap` -> `RH.SheetSwap`, `RH.Plans.StepanovChase` -> `RH.StepanovChase`, `RH.Plans.Screw` -> `RH.Screw`, `RH.Plans.Companion` -> `RH.Companion`, `RH.Plans.TriangleFamily` -> `RH.TriangleFamily`, `RH.Plans.TriangleGeometric` -> `RH.TriangleGeometric`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HornWick_ladderStatement_holds
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Data.Real.Basic

namespace RH.HornWick

section
open scoped Real

/-- `LadderStatement` holds. Proof path: rh_of_cascadeBridge (a cascade bridge implies RH; ShedIsWeil is its weaker existential form) — ShedIsWeil implies photon-free positivity and hence RH, and the packaging of the jitterbug, cusp and shed-ladder statements with ShedIsWeil into one structure that gives RH. -/
@[blueprint "thm:rh-hornwick-ladderstatement-holds"]
theorem ladderStatement_holds : LadderStatement := by p2m_exact_reverting @P2MW.S_RH_HornWick_ladderStatement_holds.solution

end

end RH.HornWick
