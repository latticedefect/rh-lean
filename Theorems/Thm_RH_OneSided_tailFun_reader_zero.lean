-- GENERATED statement from intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean@94422a6c (lines 5-107; commit 94422a6c, the transform of a dilated reader) :: RH.OneSided.tailFun_reader_zero
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean; laid out at the pin as module Plans.Nov15.DilationAverage = config preamble + lines 5-107 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_OneSided_tailFun_reader_zero
import Definitions.Def_DilationAverage
import Definitions.Def_NonnegativeMellinBoundary
import Definitions.Def_RieszReader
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

@[blueprint "thm:rh-onesided-tailfun-reader-zero"]
lemma tailFun_reader_zero (s : ℂ) {x : ℝ} (hx : 0 < x) : tailFun (reader 0) s x = gfun s x := by p2m_exact_reverting @P2MW.S_RH_OneSided_tailFun_reader_zero.solution

end

end RH.OneSided
