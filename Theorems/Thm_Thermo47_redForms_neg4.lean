-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.redForms_neg4
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_redForms_neg4
import Definitions.Def_RH_Lattice_ThermoJitter
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- Discriminant -4 has exactly one reduced binary quadratic form class. -/
@[blueprint "thm:thermo47-redforms-neg4"]
theorem redForms_neg4 : (redForms (-4)).card = 1 := by p2m_exact_reverting @P2MW.S_Thermo47_redForms_neg4.solution

end

end Thermo47
