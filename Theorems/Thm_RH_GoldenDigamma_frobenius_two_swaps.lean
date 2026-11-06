-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.frobenius_two_swaps
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_frobenius_two_swaps
import Definitions.Def_RH_Lattice_GoldenDigamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- Squaring the exponent sends the first period to the second and the second to the first. -/
@[blueprint "thm:rh-goldendigamma-frobenius-two-swaps"]
theorem frobenius_two_swaps :
    zeta5 ^ 2 + (zeta5 ^ 4) ^ 2 = period2 ∧ (zeta5 ^ 2) ^ 2 + (zeta5 ^ 3) ^ 2 = period1 := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_frobenius_two_swaps.solution

end

end RH.GoldenDigamma
