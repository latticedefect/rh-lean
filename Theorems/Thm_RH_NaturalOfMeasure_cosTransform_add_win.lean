-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Plans.Hammer.NaturalOfMeasure.cosTransform_add_win
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalOfMeasure_cosTransform_add_win
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Notation.Pi.Defs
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

/-- `cosTransform_add_win` states that for windows `f`, `g` at level `x`, `cosTransform (f + g) τ = cosTransform f τ + cosTransform g τ`. Proof path: rh_of_natural (a natural Hodge realisation implies RH) — the cosine transform is linear in windows, needed for polarisation. -/
@[blueprint "thm:rh-naturalofmeasure-costransform-add-win"]
lemma cosTransform_add_win {x : ℝ} {f g : ℝ → ℝ} (hf : IsWindow x f) (hg : IsWindow x g) (τ : ℝ) :
    cosTransform (f + g) τ = cosTransform f τ + cosTransform g τ := by p2m_exact_reverting @P2MW.S_RH_NaturalOfMeasure_cosTransform_add_win.solution

end

end RH.NaturalOfMeasure
