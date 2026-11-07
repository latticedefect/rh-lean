-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean@d6deb9be (whole file; commit d6deb9be, the lattice ladder as one chain: rh_iff_e8Lines, rh_iff_d4Lines, d2Lines_iff) :: RH.DimensionCollapse.rh_iff_e8Lines
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean; laid out at the pin as module Plans.Nov05.DimensionCollapse = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DimensionCollapse_rh_iff_e8Lines
import Definitions.Def_RH_Tower_DimensionCollapse
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- RiemannHypothesis is equivalent to E8Lines, the statement that every zero in 0<Re s<8 (s not 2) of the regularised Mellin transform of the E8 spectrum lies on Re s = 1 or Re s = 7. Proof path: e8_lines_of_rh and rh_strip_of_e8_lines (RH puts the E8 spectrum on the two lines, and the E8 line statement forces every zero in the critical strip onto Re = 1/2) — RH is equivalent to every zero of the regularised E8 Mellin spectrum lying on Re s = 1 or Re s = 7. -/
@[blueprint "thm:rh-dimensioncollapse-rh-iff-e8lines"]
theorem rh_iff_e8Lines : _root_.RiemannHypothesis ↔ E8Lines := by p2m_exact_reverting @P2MW.S_RH_DimensionCollapse_rh_iff_e8Lines.solution

end

end RH.DimensionCollapse
