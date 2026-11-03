-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean@ae5c0c8c (whole file except the chunks of the pasted duplicates (config spans); commit ae5c0c8c, the throat spectral side by Mellin-Plancherel) :: RH.Plans.BerryKeating.Plancherel.throat_spectral_gamma
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean; laid out at the pin as module Plans.Nov02.BKPlancherel = config preamble + lines 1-37, 56-56, 64-496 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Plancherel_throat_spectral_gamma
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Plancherel

section
open Real MeasureTheory
open scoped FourierTransform

/-- **The spectral side of the throat, Gamma form.** For real `x`,
`1/√cosh x = (√2 / (4π√π)) ∫_ℝ ‖Γ(¼ + it/2)‖² cos(x t) dt` (`= (2π)^{−3/2} ∫ |Γ(¼+it/2)|² cos(xt) dt`). -/
@[blueprint "thm:rh-berrykeating-plancherel-throat-spectral-gamma"]
theorem throat_spectral_gamma (x : ℝ) :
    1 / √(cosh x) = (√2 / (4 * π * √π)) *
      ∫ t : ℝ, ‖Complex.Gamma (1 / 4 + ((t / 2 : ℝ) : ℂ) * Complex.I)‖ ^ 2 * Real.cos (x * t) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Plancherel_throat_spectral_gamma.solution

end

end RH.BerryKeating.Plancherel
