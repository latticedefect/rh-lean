-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.square_kissing
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_square_kissing
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- Exactly 4 points of `sqbox 1` satisfy `Nsq p = 1`. -/
@[blueprint "thm:thermo47-square-kissing"]
theorem square_kissing : ((sqbox 1).filter (fun p => Nsq p = 1)).card = 4 := by p2m_exact_reverting @P2MW.S_Thermo47_square_kissing.solution

end

end Thermo47
