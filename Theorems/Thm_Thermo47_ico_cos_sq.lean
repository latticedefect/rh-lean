-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.ico_cos_sq
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_ico_cos_sq
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace Thermo47

section
open Real
open Real

/-- $(\varphi+2)^2=5\varphi^2$, so the squared cosine of the icosahedron edge angle is 1/5. -/
@[blueprint "thm:thermo47-ico-cos-sq"]
theorem ico_cos_sq : (goldenRatio + 2) ^ 2 = 5 * goldenRatio ^ 2 := by p2m_exact_reverting @P2MW.S_Thermo47_ico_cos_sq.solution

end

end Thermo47
