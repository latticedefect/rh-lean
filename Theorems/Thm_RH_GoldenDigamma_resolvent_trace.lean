-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.resolvent_trace
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_resolvent_trace
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- `(resolvent c).trace = 8 * resA c - 4 * resB c`. -/
@[blueprint "thm:rh-goldendigamma-resolvent-trace"]
theorem resolvent_trace (c : ℝ) : (resolvent c).trace = 8 * resA c - 4 * resB c := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_resolvent_trace.solution

end

end RH.GoldenDigamma
