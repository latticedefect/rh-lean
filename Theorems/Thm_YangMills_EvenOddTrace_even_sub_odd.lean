-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: EvenOddTrace) :: YangMills.EvenOddTrace.even_sub_odd
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean; laid out at the pin as module Plans.Nov17.EvenOddTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_EvenOddTrace_even_sub_odd
import Definitions.Def_U64_EvenOddTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- Two copies with the swap inserted, one copy of twice the period: the even trace minus the odd trace. -/
@[blueprint "thm:yangmills-evenoddtrace-even-sub-odd"]
lemma even_sub_odd (n : ℕ) : evenTr S n - oddTr S n = S.Z (2 * n) := by p2m_exact_reverting @P2MW.S_YangMills_EvenOddTrace_even_sub_odd.solution

end

end YangMills.EvenOddTrace
