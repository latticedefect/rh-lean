-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Core.lean@029fda21 (whole file; commit 029fda21, Thermo47 core: Ihara / photon-gap block and numerology) :: Thermo47.inv_add_inj
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Core.lean; laid out at the pin as module Plans.Oct31.ThermoCore = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_inv_add_inj
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The map $t\mapsto t+1/t$ is injective on $t>1$. -/
@[blueprint "thm:thermo47-inv-add-inj"]
theorem inv_add_inj {t s : ℝ} (ht : 1 < t) (hs : 1 < s) (h : t + t⁻¹ = s + s⁻¹) : t = s := by p2m_exact_reverting @P2MW.S_Thermo47_inv_add_inj.solution

end

end Thermo47
