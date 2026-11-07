-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Plans.Hammer.NaturalOfMeasure.naturalHodge_of_density
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalOfMeasure_naturalHodge_of_density
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.NaturalOfMeasure

section
open RH.Thesis Complex Filter Topology
open Complex Real
open RH.Thesis RH.NaturalHodge MeasureTheory

/-- `naturalHodge_of_density` states that a nonnegative measurable density `ρ` on (0, ∞) satisfying the integrability hypothesis `hint` and the identity `hW` (for every window `g` at level `x > 1` with `poleMoment g = 0`, `weilForm x g = (1/π)∫ cosTransform g τ ^ 2 * ρ τ`) yields `Nonempty NaturalHodgeRealisation`. Proof path: rh_of_natural (a natural Hodge realisation implies RH) — a NaturalHodgeRealisation from one positive density ρ at every level. -/
@[blueprint "thm:rh-naturalofmeasure-naturalhodge-of-density"]
theorem naturalHodge_of_density (ρ : ℝ → ℝ) (hρ0 : ∀ τ, 0 < τ → 0 ≤ ρ τ)
    (hρm : AEStronglyMeasurable ρ (volume.restrict (Set.Ioi 0)))
    (hint : ∀ x, 1 < x → ∀ g, IsWindow x g → IntegrableOn (fun τ => cosTransform g τ ^ 2 * ρ τ) (Set.Ioi 0))
    (hW : ∀ x, 1 < x → ∀ g, IsWindow x g → poleMoment g = 0 →
      weilForm x g = (1 / Real.pi) * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ρ τ) :
    Nonempty NaturalHodgeRealisation := by p2m_exact_reverting @P2MW.S_RH_NaturalOfMeasure_naturalHodge_of_density.solution

end

end RH.NaturalOfMeasure
