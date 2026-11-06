-- GENERATED statement from intake/raw/plans_2026-10-31/thermo_47/Jitter.lean@029fda21 (whole file; commit 029fda21, golden-angle jitter and class-number-one counts) :: Thermo47.commensurable_iff_rational
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Jitter.lean; laid out at the pin as module Plans.Oct31.ThermoJitter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_Thermo47_commensurable_iff_rational
import Mathlib.Data.Real.Basic

namespace Thermo47

section
open Real

/-- For real `t`, there is a nonzero real `c` with `c = a` and `c * t = b` for integers `a, b` iff `t` is the image of a rational number. -/
@[blueprint "thm:thermo47-commensurable-iff-rational"]
theorem commensurable_iff_rational (t : ℝ) :
    (∃ c : ℝ, c ≠ 0 ∧ ∃ a b : ℤ, c = a ∧ c * t = b) ↔ ∃ q : ℚ, (q : ℝ) = t := by p2m_exact_reverting @P2MW.S_Thermo47_commensurable_iff_rational.solution

end

end Thermo47
