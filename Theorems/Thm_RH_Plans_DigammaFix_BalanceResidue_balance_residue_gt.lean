-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.BalanceResidue.balance_residue_gt
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/BalanceResidue.lean; laid out at the pin as module Plans.Nov02.BalanceResidue = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_BalanceResidue_balance_residue_gt
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace RH.Plans.DigammaFix.BalanceResidue

section

/-- **The quantitative margin:** `0.03 < 2 + γ − log 4π` (true value `0.0461914…`, the thesis's `2λ₁`). -/
@[blueprint "thm:rh-plans-digammafix-balanceresidue-balance-residue-gt"]
theorem balance_residue_gt : (0.03 : ℝ) < 2 + Real.eulerMascheroniConstant - Real.log (4 * Real.pi) := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_BalanceResidue_balance_residue_gt.solution

end

end RH.Plans.DigammaFix.BalanceResidue
