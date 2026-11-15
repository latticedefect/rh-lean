-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean@9b8df538 (lines 6-159; commit 9b8df538, the one-sided Mertens door) :: RH.OneSided.measurable_mertensReader
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean; laid out at the pin as module Plans.Nov15.MertensOneSided = config preamble + lines 6-159 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_measurable_mertensReader
import Definitions.Def_MertensOneSided
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Thesis.MoebiusDoor

@[blueprint "thm:rh-onesided-measurable-mertensreader"]
lemma measurable_mertensReader : Measurable mertensReader := by p2m_exact_reverting @P2MW.S_RH_OneSided_measurable_mertensReader.solution

end

end RH.OneSided
