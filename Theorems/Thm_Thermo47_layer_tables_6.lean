-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.layer_tables_6
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_layer_tables_6
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The norm-6 layers at heights 4, 2, 0, -2, -4 have sizes 3, 6, 6, 6, 3. -/
@[blueprint "thm:thermo47-layer-tables-6"]
theorem layer_tables_6 : (layer 6 4).card = 3 ∧ (layer 6 2).card = 6 ∧ (layer 6 0).card = 6 ∧ (layer 6 (-2)).card = 6 ∧ (layer 6 (-4)).card = 3 := by p2m_exact_reverting @P2MW.S_Thermo47_layer_tables_6.solution

end

end Thermo47
