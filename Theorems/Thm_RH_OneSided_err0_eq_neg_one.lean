-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean@94422a6c (lines 5-107; commit 94422a6c, the transform of a dilated reader) :: RH.OneSided.err0_eq_neg_one
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean; laid out at the pin as module Plans.Nov15.DilationAverage = config preamble + lines 5-107 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_err0_eq_neg_one
import Definitions.Def_RieszReader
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

/-- On `[1, 2)` the sharp error is `Λ(1) − 1 = −1`. -/
@[blueprint "thm:rh-onesided-err0-eq-neg-one"]
lemma err0_eq_neg_one {v : ℝ} (h1 : 1 ≤ v) (h2 : v < 2) : err0 v = -1 := by p2m_exact_reverting @P2MW.S_RH_OneSided_err0_eq_neg_one.solution

end

end RH.OneSided
