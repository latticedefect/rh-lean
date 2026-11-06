-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.resolvent_right
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_resolvent_right
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- If `c ^ 2 + c / 2 - 1 / 4 ≠ 0` then `resolvent c * (c • 1 - (1/2) • gR) = 1`. -/
@[blueprint "thm:rh-goldendigamma-resolvent-right"]
theorem resolvent_right {c : ℝ} (hD : c ^ 2 + c / 2 - 1 / 4 ≠ 0) :
    resolvent c * (c • (1 : Matrix (Fin 8) (Fin 8) ℝ) - (1 / 2 : ℝ) • gR) = 1 := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_resolvent_right.solution

end

end RH.GoldenDigamma
