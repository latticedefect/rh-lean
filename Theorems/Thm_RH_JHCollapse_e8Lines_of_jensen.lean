-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean@60ba0859 (lines 1-2648, 2668-2672, 2730-2788; commit 60ba0859, the Jensen-polynomial / Turan route and Hardy wired into the dimension collapse (lines 2649-2667, the three open declarations, and 2673-2729, the copy of the DimensionCollapse module, are cut)) :: RH.JHCollapse.e8Lines_of_jensen
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/JensenHardyCollapse.lean; laid out at the pin as module Plans.Nov05.JensenHardyCollapse = config preamble + lines 1-2648, 2668-2672, 2730-2788 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_JHCollapse_e8Lines_of_jensen
import Definitions.Def_RH_Jensen_JensenHardyCollapse
import Definitions.Def_RH_Tower_DimensionCollapse

namespace RH.JHCollapse

section

open RH.Hammer.JensenClosed.RH.Jensen in
/-- If all shift-0 Jensen polynomials of $\Xi$ are hyperbolic, the $E_8$ line statement `E8Lines` holds. Proof path: RH.DLadder e8/d4/d2 lines (rh_strip_of_e8_lines, e8_lines_of_rh ...; dimension-collapse route, batch B1) — (∀d≥1, Hyperbolic(J^{d,0})) → E8Lines (≡ RH by rh_iff_e8Lines): Jensen route restated at E8 lines -/
@[blueprint "thm:rh-jhcollapse-e8lines-of-jensen"]
theorem e8Lines_of_jensen (h : ∀ d, 1 ≤ d → Hyperbolic (jensenPoly d 0)) : RH.DimensionCollapse.E8Lines := by p2m_exact_reverting @P2MW.S_RH_JHCollapse_e8Lines_of_jensen.solution

end

end RH.JHCollapse
