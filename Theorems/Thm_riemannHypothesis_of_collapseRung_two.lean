-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: riemannHypothesis_of_collapseRung_two
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_riemannHypothesis_of_collapseRung_two
import Definitions.Def_RH_LineCount_Wire
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology

/-- `CollapseRung 2` (all zeros have real part at most 1/2) implies the Riemann Hypothesis. Proof path: riemann_hypothesis_of_zeta_ne_zero (no zero of ζ with real part above 1/2 implies RH) — CollapseRung 2 (all zeros have Re ≤ 1/2) implies RH, via the criterion on Re ξ'/ξ. -/
@[blueprint "thm:riemannhypothesis-of-collapserung-two"]
theorem riemannHypothesis_of_collapseRung_two (h : CollapseRung 2) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_riemannHypothesis_of_collapseRung_two.solution

end
