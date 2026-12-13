-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.level167_two_ramanujan
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_level167_two_ramanujan
import Definitions.Def_U64_LatticeClasses
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic

namespace YangMills

noncomputable section
open Finset

/-- **The bound holds at level 167 for the half-steps of norm 2.** For an observable `u` of the fifteen classes
with weighted sum zero, `Σ m_i (B u)_i² ≤ 8 Σ m_i u_i²`: every eigenvalue of `B₂(167)` off the constants is at most
`2√2` in absolute value. The proof is the sum of squares of the certificate. -/
@[blueprint "thm:yangmills-level167-two-ramanujan"]
theorem level167_two_ramanujan : level167_two.Ramanujan := by p2m_exact_reverting @P2MW.S_YangMills_level167_two_ramanujan.solution

end

end YangMills
