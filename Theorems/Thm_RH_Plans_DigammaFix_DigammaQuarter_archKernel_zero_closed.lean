-- GENERATED statement from intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.DigammaQuarter.archKernel_zero_closed
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/DigammaQuarter.lean; laid out at the pin as module Plans.Nov02.DigammaQuarter = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_closed
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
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

/-- **The archimedean kernel at `τ = 0`, closed.** `k(0) = Re ψ(¼) − log π = −γ − π/2 − 3 log 2 − log π` (`≈ −5.3722`). -/
@[blueprint "thm:rh-plans-digammafix-digammaquarter-archkernel-zero-closed"]
theorem archKernel_zero_closed :
    RH.Thesis.archKernel 0 =
      -Real.eulerMascheroniConstant - Real.pi / 2 - 3 * Real.log 2 - Real.log Real.pi := by p2m_exact_reverting @P2MW.S_RH_Plans_DigammaFix_DigammaQuarter_archKernel_zero_closed.solution

end

end RH.Plans.DigammaFix.DigammaQuarter
