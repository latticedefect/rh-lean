-- GENERATED statement from intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: LatticeClasses) :: YangMills.oneClass_ramanujan
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean; laid out at the pin as module Plans.Nov17.LatticeClasses = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_YangMills_oneClass_ramanujan
import Definitions.Def_U64_LatticeClasses
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic

namespace YangMills

noncomputable section
open Finset

/-- With one class the bound is empty: an observable of the class with weighted sum zero is zero. -/
@[blueprint "thm:yangmills-oneclass-ramanujan"]
theorem oneClass_ramanujan (q : ℕ) : (oneClass q).Ramanujan := by p2m_exact_reverting @P2MW.S_YangMills_oneClass_ramanujan.solution

end

end YangMills
