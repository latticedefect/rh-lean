-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean@9b8df538 (lines 6-159; commit 9b8df538, the one-sided Mertens door) :: RH.OneSided.abs_mertensReader_le
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/MertensOneSided.lean; laid out at the pin as module Plans.Nov15.MertensOneSided = config preamble + lines 6-159 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_abs_mertensReader_le
import Definitions.Def_MertensOneSided
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open RH.Thesis.MoebiusDoor

@[blueprint "thm:rh-onesided-abs-mertensreader-le"]
lemma abs_mertensReader_le {x : ℝ} (hx : 1 ≤ x) : |mertensReader x| ≤ x ^ (1 / 2 : ℝ) := by p2m_exact_reverting @P2MW.S_RH_OneSided_abs_mertensReader_le.solution

end

end RH.OneSided
