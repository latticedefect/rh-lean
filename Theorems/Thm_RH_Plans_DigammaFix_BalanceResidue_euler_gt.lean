-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.BalanceResidue.euler_gt
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean; laid out at the pin as module Plans.Nov02.BalanceResidue = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_BalanceResidue_euler_gt
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace RH.Plans.DigammaFix.BalanceResidue

section

/-- `γ > 0.5615` (true value `0.5772…`), from `H₃₁ = 290774257297357/72201776446800`. -/
@[blueprint "thm:rh-plans-digammafix-balanceresidue-euler-gt"]
theorem euler_gt : (0.5615 : ℝ) < Real.eulerMascheroniConstant := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_BalanceResidue_euler_gt.solution

end

end RH.Plans.DigammaFix.BalanceResidue
