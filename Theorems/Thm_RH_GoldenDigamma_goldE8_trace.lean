-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.goldE8_trace
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_goldE8_trace
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- `goldE8.trace = -4`. -/
@[blueprint "thm:rh-goldendigamma-golde8-trace"]
theorem goldE8_trace : goldE8.trace = -4 := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_goldE8_trace.solution

end

end RH.GoldenDigamma
