-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.LineCount.riemannHypothesis_iff_count
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LineCount_riemannHypothesis_iff_count
import Definitions.Def_RH_LineCount_Wire
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.LineCount

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi

/-- The Riemann Hypothesis is equivalent to N0(T) = N(T) for every real T, where N0 counts zeros on the critical line and N counts all zeros in the box, both with multiplicity. Proof path: RH.riemann_hypothesis_of_zeta_ne_zero — [count] RH <-> forall T, N0(T)=N(T) (multiplicities; NEW RH equivalence, not in ROUTES s3); <= via the sealed door RH.riemann_hypothesis_of_zeta_ne_zero -/
@[blueprint "thm:rh-linecount-riemannhypothesis-iff-count"]
theorem riemannHypothesis_iff_count : _root_.RiemannHypothesis ↔ ∀ T : ℝ, N₀ T = N T := by p2m_exact_reverting @P2MW.S_RH_LineCount_riemannHypothesis_iff_count.solution

end

end RH.LineCount
