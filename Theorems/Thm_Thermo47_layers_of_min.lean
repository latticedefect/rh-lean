-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.layers_of_min
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_layers_of_min
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- Of the 12 norm-2 vectors of D3, 6 have coordinate sum 0, 3 have sum 2, 3 have sum -2, and none has any other sum. -/
@[blueprint "thm:thermo47-layers-of-min"]
theorem layers_of_min :
    (layer 2 0).card = 6 ∧ (layer 2 2).card = 3 ∧ (layer 2 (-2)).card = 3 ∧
    ((D3shell 2).filter (fun v => ssum v ≠ 0 ∧ ssum v ≠ 2 ∧ ssum v ≠ -2)).card = 0 := by p2m_exact_reverting @P2MW.S_Thermo47_layers_of_min.solution

end

end Thermo47
