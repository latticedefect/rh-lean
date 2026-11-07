-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean@d6deb9be (whole file; commit d6deb9be, the lattice ladder as one chain: rh_iff_e8Lines, rh_iff_d4Lines, d2Lines_iff) :: RH.DimensionCollapse.d2Lines_imp_higher
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean; laid out at the pin as module Plans.Nov05.DimensionCollapse = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DimensionCollapse_d2Lines_imp_higher
import Definitions.Def_RH_Tower_DimensionCollapse

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- D2Lines implies both D4Lines and E8Lines. Proof path: e8_lines_of_rh and rh_strip_of_e8_lines (RH puts the E8 spectrum on the two lines, and the E8 line statement forces every zero in the critical strip onto Re = 1/2) — the merged Z^2 line statement implies the Z^4 and E8 line statements. -/
@[blueprint "thm:rh-dimensioncollapse-d2lines-imp-higher"]
theorem d2Lines_imp_higher (h : D2Lines) : D4Lines ∧ E8Lines := by p2m_exact_reverting @P2MW.S_RH_DimensionCollapse_d2Lines_imp_higher.solution

end

end RH.DimensionCollapse
