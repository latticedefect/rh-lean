-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: EvenOddTrace) :: YangMills.EvenOddTrace.p_le_of_dominatedS
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean; laid out at the pin as module Plans.Nov17.EvenOddTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_EvenOddTrace_p_le_of_dominatedS
import Definitions.Def_U64_EvenOddTrace
import Definitions.Def_U64_HolonomyTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {α β : Type*} [Fintype α] [Fintype β] (LB : Letters α) (LF : Letters β)
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- So the doubling defect is at most `2B`, with `B` of the bosonic count. -/
@[blueprint "thm:yangmills-evenoddtrace-p-le-of-dominateds"]
theorem p_le_of_dominatedS {n K : ℕ} (hz : (both LB LF).z n < 1) (h : DominatedS LB LF S n K) :
    S.p n ≤ 2 * (both LB LF).B n := by p2m_exact_reverting @P2MW.S_YangMills_EvenOddTrace_p_le_of_dominatedS.solution

end

end YangMills.EvenOddTrace
