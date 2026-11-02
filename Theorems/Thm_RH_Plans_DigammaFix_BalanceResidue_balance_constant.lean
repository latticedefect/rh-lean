-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.BalanceResidue.balance_constant
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean; laid out at the pin as module Plans.Nov02.BalanceResidue = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_BalanceResidue_balance_constant
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Plans.DigammaFix.BalanceResidue

section

/-- The four renormalised balance-sheet lines sum to `2 + g − log 4π` (pole `2L`, comb `2L − 2g − 2`, thermal `−g − log π`, tower
`−2 log 2`), for every `L` and `g`; with `g = γ` this is the ledger's line-by-line identity. -/
@[blueprint "thm:rh-plans-digammafix-balanceresidue-balance-constant"]
theorem balance_constant (L g : ℝ) :
    (2 * L) - (2 * L - 2 * g - 2) + (-g - Real.log Real.pi) + (-2 * Real.log 2)
      = 2 + g - Real.log (4 * Real.pi) := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_BalanceResidue_balance_constant.solution

end

end RH.Plans.DigammaFix.BalanceResidue
