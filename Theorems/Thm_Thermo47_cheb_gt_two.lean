-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.cheb_gt_two
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cheb_gt_two
import Definitions.Def_RH_Lattice_ThermoCore
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For an integer c above 2, the Chebyshev-type orbit stays above 2, outside the Ramanujan interval `[-2, 2]`, and is strictly increasing. -/
@[blueprint "thm:thermo47-cheb-gt-two"]
theorem cheb_gt_two {c : ℤ} (hc : 2 < c) (k : ℕ) : 2 < cheb c k ∧ cheb c k < cheb c (k + 1) := by p2m_exact_reverting @P2MW.S_Thermo47_cheb_gt_two.solution

end

end Thermo47
