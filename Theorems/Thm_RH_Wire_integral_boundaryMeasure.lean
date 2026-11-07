-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Wire.integral_boundaryMeasure
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Wire_integral_boundaryMeasure
import Definitions.Def_RH_LineCount_Wire
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Xi
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Wire

section
open RH.Thesis RH.Thesis.Xi Complex Filter Topology
open Complex Real RH.ArgumentPrinciple RH.Thesis.Xi
open RH.Thesis MeasureTheory

/-- The integral of the squared cosine transform against the boundary measure equals pi times the multiplicity-weighted sum of its values at the on-line zero heights. Proof path: rh_of_natural (a natural Hodge realisation implies RH) — ∫ cosTransform² dμ0 = Σ wt u · cosTransform(γ_u)². -/
@[blueprint "thm:rh-wire-integral-boundarymeasure"]
theorem integral_boundaryMeasure {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    ∫ τ, cosTransform g τ ^ 2 ∂boundaryMeasure = ∑' u : XiZeros, wt u * cosTransform g u.val.im ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Wire_integral_boundaryMeasure.solution

end

end RH.Wire
