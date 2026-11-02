-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.DigammaQuarter.digamma_one_quarter_re
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean; laid out at the pin as module Plans.Nov02.DigammaQuarter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_DigammaQuarter_digamma_one_quarter_re
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace RH.Plans.DigammaFix.DigammaQuarter

section
open Complex

/-- Real-part corollary of `digamma_one_quarter` — exactly the `hGauss` hypothesis of
`RiemannHypothesis.ArchKernelZetaResidue.archKernel_zero_shares_eulerMascheroni_of_digamma_quarter`. -/
@[blueprint "thm:rh-plans-digammafix-digammaquarter-digamma-one-quarter-re"]
theorem digamma_one_quarter_re :
    (Complex.digamma (1 / 4 : ℂ)).re =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_DigammaQuarter_digamma_one_quarter_re.solution

end

end RH.Plans.DigammaFix.DigammaQuarter
