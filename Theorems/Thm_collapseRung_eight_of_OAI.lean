-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: collapseRung_eight_of_OAI
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_collapseRung_eight_of_OAI
import Definitions.Def_RH_LineCount_Wire
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- `collapseRung_eight_of_OAI` states that `OAIZeroFree` (ζ(s) ≠ 0 for `Re s > 41999/48000`) implies `CollapseRung 8`, i.e. every zero of `xi` has real part at most 7/8. -/
@[blueprint "thm:collapserung-eight-of-oai"]
theorem collapseRung_eight_of_OAI (h : OAIZeroFree) : CollapseRung 8 := by p2m_exact_reverting @P2MW.S_collapseRung_eight_of_OAI.solution

end
