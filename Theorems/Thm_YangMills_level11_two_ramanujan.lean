-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.level11_two_ramanujan
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_level11_two_ramanujan
import Definitions.Def_U64_LatticeClasses
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic

namespace YangMills

noncomputable section
open Finset

/-- **The bound holds at level 11 for the half-steps of norm 2.** Off the constants the sum over the half-steps is
multiplication by `−2` (the coefficient `a₂` of the elliptic curve of conductor `11`), and `4 ≤ 8`. -/
@[blueprint "thm:yangmills-level11-two-ramanujan"]
theorem level11_two_ramanujan : level11_two.Ramanujan := by p2m_exact_reverting @P2MW.S_YangMills_level11_two_ramanujan.solution

end

end YangMills
