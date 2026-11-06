-- GENERATED statement from intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean@348a7cff (whole file; commit 348a7cff, golden digamma (canonical; the SheetSwap.GD block in B6 is a partial copy)) :: RH.Plans.GoldenDigamma.gauss_five_coefficients_conjugate
-- (intake copy intake/raw/plans_2026-11-03/golden_digamma/GoldenDigamma.lean; laid out at the pin as module Plans.Nov03.GoldenDigamma = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GoldenDigamma_gauss_five_coefficients_conjugate
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace RH.GoldenDigamma

section
open Real
open scoped goldenRatio

/-- Minus the conjugate golden ratio equals the inverse golden ratio. -/
@[blueprint "thm:rh-goldendigamma-gauss-five-coefficients-conjugate"]
theorem gauss_five_coefficients_conjugate : -Real.goldenConj = φ⁻¹ := by p2m_exact_reverting @P2MW.S_RH_GoldenDigamma_gauss_five_coefficients_conjugate.solution

end

end RH.GoldenDigamma
