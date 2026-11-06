-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.photon_gap_int
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_photon_gap_int
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For an integer `q`, `4 * q < (q + 1) ^ 2` holds exactly when `q ≠ 1`. -/
@[blueprint "thm:thermo47-photon-gap-int"]
theorem photon_gap_int (q : ℤ) : 4 * q < (q + 1) ^ 2 ↔ q ≠ 1 := by p2m_exact_reverting @P2MW.S_Thermo47_photon_gap_int.solution

end

end Thermo47
