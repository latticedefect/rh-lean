-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Wire.riemannHypothesis_of_weil_eq_onLine
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Wire_riemannHypothesis_of_weil_eq_onLine
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Wire

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.Thesis.Xi
open RH.Thesis MeasureTheory

/-- `riemannHypothesis_of_weil_eq_onLine` states that if for every window `g` at level `x > 1` with `poleMoment g = 0`, the Weil form `weilForm x g` equals `Σ_ρ (if Re ρ = 1/2 then xiDivisor ρ else 0) * cosTransform g (Im ρ)^2`, then `RiemannHypothesis` holds. It is obtained by feeding the Poisson boundary measure `boundaryMeasure` to `naturalHodge_of_measure` and applying `rh_of_natural`. Proof path: rh_of_natural (a natural Hodge realisation implies RH) — RH from W_x(g) = Σ over on-line zeros of m · cosTransform(γ)² on photon-free windows. -/
@[blueprint "thm:rh-wire-riemannhypothesis-of-weil-eq-online"]
theorem riemannHypothesis_of_weil_eq_onLine
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = ∑' u : XiZeros, (if u.val.re = 1 / 2 then (xiDivisor u.val : ℝ) else 0) *
        cosTransform g u.val.im ^ 2) :
    _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Wire_riemannHypothesis_of_weil_eq_onLine.solution

end

end RH.Wire
