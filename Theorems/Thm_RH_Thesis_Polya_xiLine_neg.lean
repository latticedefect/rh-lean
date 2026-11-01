-- GENERATED statement from intake/raw/plans_2026-11-01/polya/Polya.lean@1b5a8db (whole file; namespace RH.Door3 -> RH.Thesis.Polya; assembled from doors/door3/Door3.lean sections A-B and doors/hzero/HZero.lean sections 1-3 @eb68545, plus the unit-26 bridges) :: RH.Door3.xiLine_neg
-- (intake copy intake/raw/plans_2026-11-01/polya/Polya.lean; laid out at the pin as module Plans.Nov01.Polya = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit26 (Stage 2 spans; namespaces `RH.Door3` -> `RH.Thesis.Polya`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Polya_xiLine_neg
import Definitions.Def_RH_Thesis_Polya
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Thesis.Polya

section
open Complex Filter Topology
open RH.Thesis.Xi (xi)
open MeasureTheory

/-- **`Ξ` is even**: `Ξ(-z) = Ξ(z)`, the sealed reflection `ξ(1 - s) = ξ(s)` read on the critical line. -/
@[blueprint "thm:thesis-polya-xiline-neg"]
theorem xiLine_neg (z : ℂ) : xiLine (-z) = xiLine z := by p2m_exact_reverting @P2MW.S_RH_Thesis_Polya_xiLine_neg.solution

end

end RH.Thesis.Polya
