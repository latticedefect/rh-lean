-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean@72a9cb8d (whole file; commit 72a9cb8d, the periodized ground state in the critical strip via the theta kernel) :: RH.Plans.BerryKeating.Theta.completedRiemannZeta_eq_mellin_periodizedReg
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean; laid out at the pin as module Plans.Nov02.BKTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Theta_completedRiemannZeta_eq_mellin_periodizedReg
import Definitions.Def_RH_BerryKeating_Theta
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.BerryKeating.Theta

section
open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- **(b), strip form, solved for `Λ`.** For `0 < Re s < 1`,
`Λ(s) = (2/2^{1/4}) · 𝓜(P(u) − 2^{1/4}/(2u))(s)`. -/
@[blueprint "thm:rh-berrykeating-theta-completedriemannzeta-eq-mellin-periodizedreg"]
theorem completedRiemannZeta_eq_mellin_periodizedReg {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    completedRiemannZeta s =
      ((2 / 2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * mellin (fun u => ((periodizedReg u : ℝ) : ℂ)) s := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Theta_completedRiemannZeta_eq_mellin_periodizedReg.solution

end

end RH.BerryKeating.Theta
