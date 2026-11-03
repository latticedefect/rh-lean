-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean@59d54587 (whole file except the chunks of the pasted duplicates (config spans); commit 59d54587, the Heisenberg logarithmic uncertainty operator and the Tate multiplier) :: RH.Plans.BerryKeating.Heisenberg.norm_tate_critical
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean; laid out at the pin as module Plans.Nov02.BKHeisenberg = config preamble + lines 1-207, 226-284, 298-343, 351-351, 354-354, 371-371, 375-375, 381-381, 385-385, 394-394, 402-402, 405-405, 408-408, 412-412, 421-421, 433-433, 443-443, 471-471, 486-486, 505-505, 508-508, 513-513, 521-522, 529-530, 533-534, 543-544, 547-548, 551-551, 558-1082, 1097-1127 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Heisenberg_norm_tate_critical
import Definitions.Def_RH_BerryKeating_Heisenberg
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- **The Tate multiplier is unitary on the critical line**: `|γ(½+it)| = 1`. -/
@[blueprint "thm:rh-berrykeating-heisenberg-norm-tate-critical"]
theorem norm_tate_critical (t : ℝ) : ‖tate (1 / 2 + (t : ℂ) * Complex.I)‖ = 1 := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Heisenberg_norm_tate_critical.solution

end

end RH.BerryKeating.Heisenberg
