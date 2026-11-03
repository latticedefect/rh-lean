-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean@ae5c0c8c (whole file except the chunks of the pasted duplicates (config spans); commit ae5c0c8c, the throat spectral side by Mellin-Plancherel) :: RH.Plans.BerryKeating.Plancherel.norm_Gamma_le
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKPlancherel.lean; laid out at the pin as module Plans.Nov02.BKPlancherel = config preamble + lines 1-37, 56-56, 64-496 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Plancherel_norm_Gamma_le
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating.Plancherel

section
open Real MeasureTheory
open scoped FourierTransform

/-- `‖Γ(z)‖ ≤ Γ(Re z)` for `Re z > 0`. -/
@[blueprint "thm:rh-berrykeating-plancherel-norm-gamma-le"]
theorem norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Plancherel_norm_Gamma_le.solution

end

end RH.BerryKeating.Plancherel
