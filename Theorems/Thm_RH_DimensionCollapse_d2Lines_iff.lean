-- GENERATED statement from intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean@d6deb9be (whole file; commit d6deb9be, the lattice ladder as one chain: rh_iff_e8Lines, rh_iff_d4Lines, d2Lines_iff) :: RH.DimensionCollapse.d2Lines_iff
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/DimensionCollapse.lean; laid out at the pin as module Plans.Nov05.DimensionCollapse = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_DimensionCollapse_d2Lines_iff
import Definitions.Def_RH_Tower_DimensionCollapse
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.DimensionCollapse

section
open RH.DLadder

/-- The merged D=2 lines statement (all zeros of the Z^2 spectrum in 0<Re s<2 on Re s=1) is equivalent to RiemannHypothesis together with GRHchi4. Proof path: doors RH.DLadder.* (e8_lines_of_rh, rh_strip_of_e8_lines, d4/d2 ladder) — D=2 merge <-> RH /\ GRH(chi_-4) -/
@[blueprint "thm:rh-dimensioncollapse-d2lines-iff"]
theorem d2Lines_iff : D2Lines ↔ _root_.RiemannHypothesis ∧ GRHchi4 := by p2m_exact_reverting @P2MW.S_RH_DimensionCollapse_d2Lines_iff.solution

end

end RH.DimensionCollapse
