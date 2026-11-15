-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean@24957b1d (lines 6-380; commit 24957b1d, the door for averages of the sharp error over dilations) :: RH.OneSided.measurable_dilAvg
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean; laid out at the pin as module Plans.Nov15.DilationDoor = config preamble + lines 6-380 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_measurable_dilAvg
import Definitions.Def_DilationDoor
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

@[blueprint "thm:rh-onesided-measurable-dilavg"]
lemma measurable_dilAvg (k : ℝ → ℝ) (hk : Continuous k) (w : ℝ) (hw1 : 1 < w) :
    Measurable (dilAvg k w) := by p2m_exact_reverting @P2MW.S_RH_OneSided_measurable_dilAvg.solution

end

end RH.OneSided
