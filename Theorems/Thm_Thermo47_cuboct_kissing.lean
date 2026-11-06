-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.cuboct_kissing
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_cuboct_kissing
import Definitions.Def_RH_Lattice_ThermoPacking
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic

namespace Thermo47

section
open Real

/-- Distinct cuboctahedron vertices have inner product at most 1, so the 12 unit spheres around the central sphere do not overlap. -/
@[blueprint "thm:thermo47-cuboct-kissing"]
theorem cuboct_kissing : ∀ v ∈ cuboct, ∀ w ∈ cuboct, v ≠ w → inner v w ≤ 1 := by p2m_exact_reverting @P2MW.S_Thermo47_cuboct_kissing.solution

end

end Thermo47
