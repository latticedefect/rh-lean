-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.abs_errK_le
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_abs_errK_le
import Definitions.Def_RieszReader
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

/-- `|errK k x| ≤ x^(k+2)` for `x ≥ 1` (a crude bound; it only fixes where the Mellin integrals converge). -/
@[blueprint "thm:rh-onesided-abs-errk-le"]
lemma abs_errK_le (k : ℕ) : ∀ x : ℝ, 1 ≤ x → |errK k x| ≤ x ^ (k + 2) := by p2m_exact_reverting @P2MW.S_RH_OneSided_abs_errK_le.solution

end

end RH.OneSided
