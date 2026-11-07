-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean@d6deb9be (whole file; commit d6deb9be, the lattice ladder as one chain: rh_iff_e8Lines, rh_iff_d4Lines, d2Lines_iff) :: RH.DimensionCollapse.e8Lines_iff_d4Lines
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean; laid out at the pin as module Plans.Nov05.DimensionCollapse = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DimensionCollapse_e8Lines_iff_d4Lines
import Definitions.Def_RH_Tower_DimensionCollapse

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- The E8 lines statement and the Z^4 lines statement are logically equivalent (both are equivalent to RH). Proof path: e8_lines_of_rh and rh_strip_of_e8_lines (RH puts the E8 spectrum on the two lines, and the E8 line statement forces every zero in the critical strip onto Re = 1/2) — the E8 line statement and the Z^4 line statement are equivalent. -/
@[blueprint "thm:rh-dimensioncollapse-e8lines-iff-d4lines"]
theorem e8Lines_iff_d4Lines : E8Lines ↔ D4Lines := by p2m_exact_reverting @P2MW.S_RH_DimensionCollapse_e8Lines_iff_d4Lines.solution

end

end RH.DimensionCollapse
