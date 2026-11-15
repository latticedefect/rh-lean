-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.abs_reader_le
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_abs_reader_le
import Definitions.Def_RieszReader
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- `|reader k x| ≤ x^(3/2)` for `x ≥ 1`. -/
@[blueprint "thm:rh-onesided-abs-reader-le"]
lemma abs_reader_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) : |reader k x| ≤ x ^ (3 / 2 : ℝ) := by p2m_exact_reverting @P2MW.S_RH_OneSided_abs_reader_le.solution

end

end RH.OneSided
