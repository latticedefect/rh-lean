-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean@59d54587 (whole file except the chunks of the pasted duplicates (config spans); commit 59d54587, the Heisenberg logarithmic uncertainty operator and the Tate multiplier) :: RH.Plans.BerryKeating.Heisenberg.tate_gaussC
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKHeisenberg.lean; laid out at the pin as module Plans.Nov02.BKHeisenberg = config preamble + lines 1-207, 226-284, 298-343, 351-351, 354-354, 371-371, 375-375, 381-381, 385-385, 394-394, 402-402, 405-405, 408-408, 412-412, 421-421, 433-433, 443-443, 471-471, 486-486, 505-505, 508-508, 513-513, 521-522, 529-530, 533-534, 543-544, 547-548, 551-551, 558-1082, 1097-1127 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Heisenberg_tate_gaussC
import Definitions.Def_RH_BerryKeating_Heisenberg
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Heisenberg

section
open RH.BerryKeating
open Real MeasureTheory RH.Thesis
open scoped FourierTransform

/-- **Tate's local functional equation for the dilated Gaussians.** For `c > 0` and `0 < Re s < 1`,
`𝓜(ĝ)(s) = [Γℝ(s)/Γℝ(1−s)] · 𝓜(g)(1−s)` with `g = e^{−πc²u²}` (Mellin transform on `(0,∞)`,
Fourier transform `e^{−2πixξ}`). The multiplier is `tate s = Γℝ(s)/Γℝ(1−s) = π^{½−s} Γ(s/2)/Γ((1−s)/2)`
(the brief wrote the inverse `Γℝ(1−s)/Γℝ(s)`; that is the multiplier in `𝓜g(1−s) = γ·𝓜ĝ(s)`). -/
@[blueprint "thm:rh-berrykeating-heisenberg-tate-gaussc"]
theorem tate_gaussC {c : ℝ} (hc : 0 < c) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin (𝓕 (gaussC c)) s = tate s * mellin (gaussC c) (1 - s) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Heisenberg_tate_gaussC.solution

end

end RH.BerryKeating.Heisenberg
