-- GENERATED statement from intake/raw/plans_2026-11-02/hum167/Hum167.lean@33a9031b (whole file; commit 33a9031b, 167 is where the cubic and sextic structure cancels) :: RH.Plans.Hum167.mod_classes_167
-- (intake copy intake/raw/plans_2026-11-02/hum167/Hum167.lean; laid out at the pin as module Plans.Nov02.Hum167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hum167_mod_classes_167

namespace RH.Hum167

section

/-- The residue classes of 167. -/
@[blueprint "thm:rh-hum167-mod-classes-167"]
theorem mod_classes_167 : 167 % 3 = 2 ∧ 167 % 4 = 3 ∧ 167 % 12 = 11 ∧ 167 % 30 = 17 := by p2m_exact_reverting @P2MW.S_RH_Hum167_mod_classes_167.solution

end

end RH.Hum167
