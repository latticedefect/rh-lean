-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: EvenOddTrace) :: YangMills.EvenOddTrace.zs_even_le
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/EvenOddTrace.lean; laid out at the pin as module Plans.Nov17.EvenOddTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_EvenOddTrace_zs_even_le
import Definitions.Def_U64_EvenOddTrace
import Definitions.Def_U64_HolonomyTrace
import Mathlib.Algebra.Group.Even
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Real.Basic

namespace YangMills.EvenOddTrace

section
open Finset YangMills.TraceConcentration YangMills.HolonomyTrace
variable {α β : Type*} [Fintype α] [Fintype β] (LB : Letters α) (LF : Letters β)

/-- On an even winding the fermionic letters lower the letter function. -/
@[blueprint "thm:yangmills-evenoddtrace-zs-even-le"]
theorem zs_even_le {n : ℕ} (hn : Even n) : zs LB LF n ≤ LB.z n := by p2m_exact_reverting @P2MW.S_YangMills_EvenOddTrace_zs_even_le.solution

end

end YangMills.EvenOddTrace
