-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean@59d54587 (whole file except the chunks of the pasted duplicates (config spans); commit 59d54587, the Heisenberg logarithmic uncertainty operator and the Tate multiplier) :: RH.Plans.BerryKeating.Heisenberg.heis_dilate
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean; laid out at the pin as module Plans.Nov02.BKHeisenberg = config preamble + lines 1-207, 226-284, 298-343, 351-351, 354-354, 371-371, 375-375, 381-381, 385-385, 394-394, 402-402, 405-405, 408-408, 412-412, 421-421, 433-433, 443-443, 471-471, 486-486, 505-505, 508-508, 513-513, 521-522, 529-530, 533-534, 543-544, 547-548, 551-551, 558-1082, 1097-1127 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Heisenberg_heis_dilate
import Definitions.Def_RH_BerryKeating_Heisenberg
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis RH.Thesis.Throat
open scoped FourierTransform

/-- **Dilation invariance of Heisenberg's logarithmic functional.** `ln|u|` shifts by `−x` and `ln|w|` by `+x`
under `U_x`, so the sum `∫ ln|u| f² + ∫ ln|w| (𝓕f)²` is invariant, given Plancherel `‖𝓕f‖₂ = ‖f‖₂` and the
integrability of the four integrands. -/
@[blueprint "thm:rh-berrykeating-heisenberg-heis-dilate"]
theorem heis_dilate (x : ℝ) {f : ℝ → ℝ} (h2 : Integrable (fun u => f u ^ 2))
    (hl : Integrable (fun u => Real.log |u| * f u ^ 2))
    (h2' : Integrable (fun u => fhat f u ^ 2))
    (hl' : Integrable (fun u => Real.log |u| * fhat f u ^ 2))
    (hP : ∫ u, fhat f u ^ 2 = ∫ u, f u ^ 2) : heis (dilate x f) = heis f := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Heisenberg_heis_dilate.solution

end

end RH.BerryKeating.Heisenberg
