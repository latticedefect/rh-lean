-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Wire.integrable_boundaryMeasure
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Wire_integrable_boundaryMeasure
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Wire

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi
open RH.Thesis MeasureTheory

/-- For every window, the square of its cosine transform is integrable against the boundary measure. Proof path: RH.NaturalHodge.rh_of_natural — cosTransform^2 integrable against boundary measure mu0=pi sum_{on-line} m delta_gamma, unconditionally (cosTransform_decay + divisor summability) -/
@[blueprint "thm:rh-wire-integrable-boundarymeasure"]
theorem integrable_boundaryMeasure {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    Integrable (fun τ => cosTransform g τ ^ 2) boundaryMeasure := by p2m_exact_reverting @P2MW.S_RH_Wire_integrable_boundaryMeasure.solution

end

end RH.Wire
