-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.layer_tables_8
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_layer_tables_8
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The norm-8 layers at heights 4, 0, -4 have sizes 3, 6, 3. -/
@[blueprint "thm:thermo47-layer-tables-8"]
theorem layer_tables_8 : (layer 8 4).card = 3 ∧ (layer 8 0).card = 6 ∧ (layer 8 (-4)).card = 3 := by p2m_exact_reverting @P2MW.S_Thermo47_layer_tables_8.solution

end

end Thermo47
