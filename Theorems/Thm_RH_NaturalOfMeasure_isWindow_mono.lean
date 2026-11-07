-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Plans.Hammer.NaturalOfMeasure.isWindow_mono
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalOfMeasure_isWindow_mono
import Definitions.Def_RH_Thesis_WeilForm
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

/-- `isWindow_mono` states that if `g` is a window at level `x`, `0 < x` and `x ≤ y`, then `g` is a window at level `y`. Proof path: rh_of_natural (a natural Hodge realisation implies RH) — IsWindow x g implies IsWindow y g for 0 < x ≤ y (the levels nest). -/
@[blueprint "thm:rh-naturalofmeasure-iswindow-mono"]
lemma isWindow_mono {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 0 < x) (hxy : x ≤ y) : IsWindow y g := by p2m_exact_reverting @P2MW.S_RH_NaturalOfMeasure_isWindow_mono.solution

end

end RH.NaturalOfMeasure
