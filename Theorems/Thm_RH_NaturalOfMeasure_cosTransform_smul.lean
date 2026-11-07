-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Plans.Hammer.NaturalOfMeasure.cosTransform_smul
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalOfMeasure_cosTransform_smul
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.NaturalOfMeasure

section
open RH.Thesis Complex Filter Topology
open Complex Real
open RH.Thesis MeasureTheory

/-- `cosTransform_smul` states `cosTransform (c • f) τ = c * cosTransform f τ`. Proof path: rh_of_natural (a natural Hodge realisation implies RH) — the cosine transform satisfies cosTransform (c·f) = c · cosTransform f. -/
@[blueprint "thm:rh-naturalofmeasure-costransform-smul"]
lemma cosTransform_smul (c : ℝ) (f : ℝ → ℝ) (τ : ℝ) : cosTransform (c • f) τ = c * cosTransform f τ := by p2m_exact_reverting @P2MW.S_RH_NaturalOfMeasure_cosTransform_smul.solution

end

end RH.NaturalOfMeasure
