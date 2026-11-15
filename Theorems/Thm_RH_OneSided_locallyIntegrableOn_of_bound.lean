-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean@9b8df538 (lines 6-159; commit 9b8df538, the one-sided Mertens door) :: RH.OneSided.locallyIntegrableOn_of_bound
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean; laid out at the pin as module Plans.Nov15.MertensOneSided = config preamble + lines 6-159 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_locallyIntegrableOn_of_bound
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Monotone.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology

/-- A measurable function bounded by a monotone function on `x > 1` is locally integrable there. -/
@[blueprint "thm:rh-onesided-locallyintegrableon-of-bound"]
lemma locallyIntegrableOn_of_bound {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ → ℝ) (hB : Monotone B)
    (hfb : ∀ x : ℝ, 1 < x → |f x| ≤ B x) : LocallyIntegrableOn f (Ioi 1) := by p2m_exact_reverting @P2MW.S_RH_OneSided_locallyIntegrableOn_of_bound.solution

end

end RH.OneSided
