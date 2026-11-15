-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean@9b8df538 (lines 7-300; commit 9b8df538, the sharp reader and its Mellin relation) :: RH.OneSided.tailFun_reader
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/RieszReader.lean; laid out at the pin as module Plans.Nov15.RieszReader = config preamble + lines 7-300 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_tailFun_reader
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open DesertTargetAudit.V305
open scoped ArithmeticFunction

/-- The Mellin integrand of the reader, in terms of `errK`. -/
@[blueprint "thm:rh-onesided-tailfun-reader"]
lemma tailFun_reader (k : ℕ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    tailFun (reader k) s x = (x : ℂ) ^ (-(s + (k : ℂ) + 1)) * ((errK k x : ℝ) : ℂ) := by p2m_exact_reverting @P2MW.S_RH_OneSided_tailFun_reader.solution

end

end RH.OneSided
