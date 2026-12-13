-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean@32615c0c3 (whole file; commit 32615c0c3, plans 2026-11-17/ym gap newer: KerrOrbits) :: YangMills.KerrOrbits.ladder_ge_four
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/KerrOrbits.lean; laid out at the pin as module Plans.Nov17.KerrOrbits = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_KerrOrbits_ladder_ge_four
import Definitions.Def_U64_KerrOrbits
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace YangMills.KerrOrbits

noncomputable section
open Finset YangMills.TraceConcentration YangMills.EvenOddTrace
variable {x y : ℝ}

/-- The ladder value is at least `4`, the edge of the ladder. -/
@[blueprint "thm:yangmills-kerrorbits-ladder-ge-four"]
theorem ladder_ge_four (hx : 0 < x) (hy : 0 < y) : 4 ≤ ladder x y := by p2m_exact_reverting @P2MW.S_YangMills_KerrOrbits_ladder_ge_four.solution

end

end YangMills.KerrOrbits
