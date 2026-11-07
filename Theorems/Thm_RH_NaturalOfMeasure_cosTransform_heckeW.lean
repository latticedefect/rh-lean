-- GENERATED statement from intake/raw/plans_2026-11-05/line_count/Wire.lean@801b020e (whole file; commit 801b020e, Lagarias's criterion, the Poisson formula for Re xi'/xi, the zero count, the rungs, NaturalOfMeasure and the explicit-formula wire on public constants) :: RH.Plans.Hammer.NaturalOfMeasure.cosTransform_heckeW
-- (intake copy intake/raw/plans_2026-11-05/line_count/Wire.lean; laid out at the pin as module Plans.Nov05.Wire = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit39 (Stage 2 spans; namespaces `RH.Plans.Hammer.NaturalOfMeasure` -> `RH.NaturalOfMeasure`, `RH.Plans.Hammer.HodgeOfDensity` -> `RH.HodgeOfDensity`, `RH.Plans.Hammer.DLadderMap` -> `RH.DLadderMap`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_NaturalOfMeasure_cosTransform_heckeW
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.NaturalOfMeasure

section
open RH.Thesis Complex Filter Topology
open Complex Real
open RH.Thesis RH.NaturalHodge MeasureTheory

/-- `cosTransform_heckeW` states that for a window `g` at level `x`, `cosTransform (heckeW p g) τ = 2*√p*cos(τ log p)*cosTransform g τ`. Proof path: rh_of_natural (a natural Hodge realisation implies RH) — the cosine transform of the Hecke window equals 2√p cos(τ log p) times the cosine transform of g (the Ramanujan gap on the natural Hodge structure). -/
@[blueprint "thm:rh-naturalofmeasure-costransform-heckew"]
lemma cosTransform_heckeW {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (p : ℕ) (τ : ℝ) :
    cosTransform (heckeW p g) τ = 2 * Real.sqrt p * Real.cos (τ * Real.log p) * cosTransform g τ := by p2m_exact_reverting @P2MW.S_RH_NaturalOfMeasure_cosTransform_heckeW.solution

end

end RH.NaturalOfMeasure
