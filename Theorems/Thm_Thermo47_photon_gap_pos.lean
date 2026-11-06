-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.photon_gap_pos
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_photon_gap_pos
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For real `q > 0` with `q ≠ 1`, `0 < (q + 1) - 2 * √q`. -/
@[blueprint "thm:thermo47-photon-gap-pos"]
theorem photon_gap_pos {q : ℝ} (hq : 0 < q) (h1 : q ≠ 1) : 0 < (q + 1) - 2 * Real.sqrt q := by p2m_exact_reverting @P2MW.S_Thermo47_photon_gap_pos.solution

end

end Thermo47
