-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.BalanceResidue.balance_residue_pos
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean; laid out at the pin as module Plans.Nov02.BalanceResidue = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_BalanceResidue_balance_residue_pos
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace RH.Plans.DigammaFix.BalanceResidue

section

/-- **The residue is positive with the actual Euler–Mascheroni constant:** `2λ₁ = 2 + γ − log(4π) > 0`. The margin
is a harmonic-number inequality (`γ > H₃₁ − log 32`). -/
@[blueprint "thm:rh-plans-digammafix-balanceresidue-balance-residue-pos"]
theorem balance_residue_pos : 0 < 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_BalanceResidue_balance_residue_pos.solution

end

end RH.Plans.DigammaFix.BalanceResidue
