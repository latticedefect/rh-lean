-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean@72a9cb8d (whole file; commit 72a9cb8d, the periodized ground state in the critical strip via the theta kernel) :: RH.Plans.BerryKeating.Theta.hasMellin_thetaReg
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKTheta.lean; laid out at the pin as module Plans.Nov02.BKTheta = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Theta_hasMellin_thetaReg
import Definitions.Def_RH_BerryKeating_Theta
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
import Mathlib.Topology.Instances.AddCircle.Real

namespace RH.BerryKeating.Theta

section
open Real MeasureTheory RH.Thesis.Throat HurwitzZeta

/-- Strip form of the theta Mellin transform: for `0 < Re s < 1/2`, `Λ`-half of `ϑ − 1 − t^{-1/2}`. -/
@[blueprint "thm:rh-berrykeating-theta-hasmellin-thetareg"]
theorem hasMellin_thetaReg {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1 / 2) :
    HasMellin thetaReg s ((hurwitzEvenFEPair 0).Λ s) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Theta_hasMellin_thetaReg.solution

end

end RH.BerryKeating.Theta
