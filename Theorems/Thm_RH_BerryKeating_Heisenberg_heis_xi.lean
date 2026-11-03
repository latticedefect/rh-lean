-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean@59d54587 (whole file except the chunks of the pasted duplicates (config spans); commit 59d54587, the Heisenberg logarithmic uncertainty operator and the Tate multiplier) :: RH.Plans.BerryKeating.Heisenberg.heis_xi
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean; laid out at the pin as module Plans.Nov02.BKHeisenberg = config preamble + lines 1-207, 226-284, 298-343, 351-351, 354-354, 371-371, 375-375, 381-381, 385-385, 394-394, 402-402, 405-405, 408-408, 412-412, 421-421, 433-433, 443-443, 471-471, 486-486, 505-505, 508-508, 513-513, 521-522, 529-530, 533-534, 543-544, 547-548, 551-551, 558-1082, 1097-1127 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Heisenberg_heis_xi
import Definitions.Def_RH_BerryKeating_Heisenberg
import Definitions.Def_RH_BerryKeating_Plancherel
import Definitions.Def_RH_Thesis_Throat_Dilate
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating RH.BerryKeating.Plancherel
open Real MeasureTheory RH.Thesis RH.Thesis.Throat
open scoped FourierTransform

/-- **Item (3): the operator identity for the Gaussian ground state.**
`∫ ln|u| ξ(u)² du + ∫ ln|w| (𝓕ξ)(w)² dw = (1/π) ∫_ℝ archKernel(t) ‖𝓜ξ(½+it)‖² dt`:
the quadratic form of Heisenberg's `ln|x| + ln|p|` on `ξ` is the quadratic form of the Mellin multiplier
`archKernel`. Constants: `∫ ‖𝓜ξ‖² = π` (`integral_specM_sq`), `‖ξ‖₂ = 1`, so the right side is
`archKernel` averaged against the probability density `‖𝓜ξ‖²/π`. -/
@[blueprint "thm:rh-berrykeating-heisenberg-heis-xi"]
theorem heis_xi : heis xi = (1 / π) * ∫ t : ℝ, archKernel t * ‖specM t‖ ^ 2 := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Heisenberg_heis_xi.solution

end

end RH.BerryKeating.Heisenberg
