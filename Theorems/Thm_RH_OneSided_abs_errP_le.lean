-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean@ed6b75ee (lines 5-149; commit ed6b75ee, the Abel bridge from prime sums to the pole-compensated error) :: RH.OneSided.abs_errP_le
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/AbelBridge.lean; laid out at the pin as module Plans.Nov15.AbelBridge = config preamble + lines 5-149 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_abs_errP_le
import Definitions.Def_PoleReader
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- `|errP t| ≤ t² + 1` for `t ≥ 0`. -/
@[blueprint "thm:rh-onesided-abs-errp-le"]
lemma abs_errP_le {t : ℝ} (ht : 0 ≤ t) : |errP t| ≤ t ^ 2 + 1 := by p2m_exact_reverting @P2MW.S_RH_OneSided_abs_errP_le.solution

end

end RH.OneSided
