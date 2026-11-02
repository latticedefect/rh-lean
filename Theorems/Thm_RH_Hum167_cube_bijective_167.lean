-- GENERATED statement from intake/raw/plans_2026-11-02/hum167/Hum167.lean@33a9031b (whole file; commit 33a9031b, 167 is where the cubic and sextic structure cancels) :: RH.Plans.Hum167.cube_bijective_167
-- (intake copy intake/raw/plans_2026-11-02/hum167/Hum167.lean; laid out at the pin as module Plans.Nov02.Hum167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hum167_cube_bijective_167
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Function.Defs

namespace RH.Hum167

section

/-- Cubing is a bijection on `ZMod 167`. -/
@[blueprint "thm:rh-hum167-cube-bijective-167"]
theorem cube_bijective_167 : Function.Bijective (fun x : ZMod 167 => x ^ 3) := by p2m_exact_reverting @P2MW.S_RH_Hum167_cube_bijective_167.solution

end

end RH.Hum167
