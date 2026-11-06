-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.octahedron_card
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_octahedron_card
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- `(Z3shell 1).card = 6`, `(Z3shell 2).card = 12` and `Z3shell 2 = D3shell 2`. -/
@[blueprint "thm:thermo47-octahedron-card"]
theorem octahedron_card : (Z3shell 1).card = 6 ∧ (Z3shell 2).card = 12 ∧ Z3shell 2 = D3shell 2 := by p2m_exact_reverting @P2MW.S_Thermo47_octahedron_card.solution

end

end Thermo47
