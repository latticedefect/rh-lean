-- GENERATED statement from intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean@1fa2b209 (whole file; commit 1fa2b209, primes in Q(sqrt5) and chi5 arithmetic) :: GoldenIcosian.norm_form_real
-- (intake copy intake/raw/plans_2026-10-31/golden_icosian/GoldenSplit.lean; laid out at the pin as module Plans.Oct31.GoldenSplit = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_GoldenIcosian_norm_form_real
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Real.GoldenRatio

namespace GoldenIcosian

section

/-- For real a and b, $(a+b\varphi)(a+b\psi)=a^2+ab-b^2$ where $\varphi,\psi$ are the two golden ratios. -/
@[blueprint "thm:goldenicosian-norm-form-real"]
theorem norm_form_real (a b : ℝ) :
    (a + b * Real.goldenRatio) * (a + b * Real.goldenConj)
      = a ^ 2 + a * b - b ^ 2 := by p2m_exact_reverting @P2MW.S_GoldenIcosian_norm_form_real.solution

end

end GoldenIcosian
