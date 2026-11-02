-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.BalanceResidue.log_pi_lt
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean; laid out at the pin as module Plans.Nov02.BalanceResidue = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_BalanceResidue_log_pi_lt
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Basic

namespace RH.Plans.DigammaFix.BalanceResidue

section

/-- `log π < 1.1448` (true value `1.14473…`). -/
@[blueprint "thm:rh-plans-digammafix-balanceresidue-log-pi-lt"]
theorem log_pi_lt : Real.log Real.pi < 1.1448 := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_BalanceResidue_log_pi_lt.solution

end

end RH.Plans.DigammaFix.BalanceResidue
