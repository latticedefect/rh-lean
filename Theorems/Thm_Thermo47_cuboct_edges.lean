-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.cuboct_edges
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cuboct_edges
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- The number of ordered pairs `(v, w)` of cuboctahedron vertices with `inner v w = 1` is 48. -/
@[blueprint "thm:thermo47-cuboct-edges"]
theorem cuboct_edges : ((cuboct.product cuboct).filter (fun p => inner p.1 p.2 = 1)).card = 48 := by p2m_exact_reverting @P2MW.S_Thermo47_cuboct_edges.solution

end

end Thermo47
