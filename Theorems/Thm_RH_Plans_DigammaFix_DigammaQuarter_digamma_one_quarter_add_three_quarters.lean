-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.DigammaQuarter.digamma_one_quarter_add_three_quarters
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean; laid out at the pin as module Plans.Nov02.DigammaQuarter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_DigammaQuarter_digamma_one_quarter_add_three_quarters
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init

namespace RH.Plans.DigammaFix.DigammaQuarter

section
open Complex

/-- `ψ(¼) + ψ(¾) = 2ψ(½) − 2 log 2` (the duplication step). -/
@[blueprint "thm:rh-plans-digammafix-digammaquarter-digamma-one-quarter-add-three-quarters"]
theorem digamma_one_quarter_add_three_quarters :
    digamma (1/4:ℂ) + digamma (3/4:ℂ) = 2 * digamma (1/2:ℂ) - 2 * Complex.log 2 := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_DigammaQuarter_digamma_one_quarter_add_three_quarters.solution

end

end RH.Plans.DigammaFix.DigammaQuarter
