-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: EvenOddTrace) :: YangMills.EvenOddTrace.odd_div_even_nonneg
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean; laid out at the pin as module Plans.Nov17.EvenOddTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_EvenOddTrace_odd_div_even_nonneg
import Definitions.Def_U64_EvenOddTrace
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- The fraction is nonnegative. -/
@[blueprint "thm:yangmills-evenoddtrace-odd-div-even-nonneg"]
theorem odd_div_even_nonneg (n : ℕ) : 0 ≤ oddTr S n / evenTr S n := by p2m_exact_reverting @P2MW.S_YangMills_EvenOddTrace_odd_div_even_nonneg.solution

end

end YangMills.EvenOddTrace
