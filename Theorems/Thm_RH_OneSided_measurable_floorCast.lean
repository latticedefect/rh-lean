-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/PoleReader.lean@ecb784d8 (lines 7-134; commit ecb784d8, the same door for the pole-compensated error) :: RH.OneSided.measurable_floorCast
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/PoleReader.lean; laid out at the pin as module Plans.Nov15.PoleReader = config preamble + lines 7-134 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_measurable_floorCast
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

@[blueprint "thm:rh-onesided-measurable-floorcast"]
lemma measurable_floorCast : Measurable (fun x : ℝ => ((⌊x⌋₊ : ℕ) : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_OneSided_measurable_floorCast.solution

end

end RH.OneSided
