-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean@59d54587 (whole file except the chunks of the pasted duplicates (config spans); commit 59d54587, the Heisenberg logarithmic uncertainty operator and the Tate multiplier) :: RH.Plans.BerryKeating.Heisenberg.heis_dilate_xi_eq_specQuad
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean; laid out at the pin as module Plans.Nov02.BKHeisenberg = config preamble + lines 1-207, 226-284, 298-343, 351-351, 354-354, 371-371, 375-375, 381-381, 385-385, 394-394, 402-402, 405-405, 408-408, 412-412, 421-421, 433-433, 443-443, 471-471, 486-486, 505-505, 508-508, 513-513, 521-522, 529-530, 533-534, 543-544, 547-548, 551-551, 558-1082, 1097-1127 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Heisenberg_heis_dilate_xi_eq_specQuad
import Definitions.Def_RH_BerryKeating_Heisenberg
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis RH.Thesis.Throat
open scoped FourierTransform

/-- **Item (3) on the whole family `U_x ξ`:** for every width `x`,
`∫ ln|u| (U_xξ)² + ∫ ln|w| (𝓕U_xξ)² = (1/π) ∫ archKernel(t) ‖𝓜(U_xξ)(½+it)‖² dt`. -/
@[blueprint "thm:rh-berrykeating-heisenberg-heis-dilate-xi-eq-specquad"]
theorem heis_dilate_xi_eq_specQuad (x : ℝ) : heis (dilate x xi) = specQuad (dilate x xi) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Heisenberg_heis_dilate_xi_eq_specQuad.solution

end

end RH.BerryKeating.Heisenberg
