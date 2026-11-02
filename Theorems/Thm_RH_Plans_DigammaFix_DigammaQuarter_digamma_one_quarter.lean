-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.DigammaQuarter.digamma_one_quarter
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean; laid out at the pin as module Plans.Nov02.DigammaQuarter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_DigammaQuarter_digamma_one_quarter
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace RH.Plans.DigammaFix.DigammaQuarter

section
open Complex

/-- **Gauss's digamma theorem at `¼`.** Classical (duplication + reflection, both at
`s = ¼`, through `logDeriv`); NOT previously in Mathlib or in this project
(`RiemannHypothesis/ArchKernelZetaResidue.lean` names exactly this gap). -/
@[blueprint "thm:rh-plans-digammafix-digammaquarter-digamma-one-quarter"]
theorem digamma_one_quarter :
    Complex.digamma (1 / 4 : ℂ) =
      -(Real.eulerMascheroniConstant : ℂ) - (Real.pi : ℂ) / 2 - 3 * Complex.log 2 := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_DigammaQuarter_digamma_one_quarter.solution

end

end RH.Plans.DigammaFix.DigammaQuarter
