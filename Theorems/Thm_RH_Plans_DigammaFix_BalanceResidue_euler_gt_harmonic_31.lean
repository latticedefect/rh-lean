-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.BalanceResidue.euler_gt_harmonic_31
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean; laid out at the pin as module Plans.Nov02.BalanceResidue = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_BalanceResidue_euler_gt_harmonic_31
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace RH.Plans.DigammaFix.BalanceResidue

section

/-- `H₃₁ − 5 log 2 < γ`: the increasing sequence `H_n − log(n+1)` at `n = 31`, `32 = 2⁵`. -/
@[blueprint "thm:rh-plans-digammafix-balanceresidue-euler-gt-harmonic-31"]
theorem euler_gt_harmonic_31 :
    ((harmonic 31 : ℚ) : ℝ) - 5 * Real.log 2 < Real.eulerMascheroniConstant := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_BalanceResidue_euler_gt_harmonic_31.solution

end

end RH.Plans.DigammaFix.BalanceResidue
