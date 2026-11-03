-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean@a5dbafdd (whole file; commit a5dbafdd, Berry-Keating on the throat: the generator, the Mellin spectrum, the semiclassical count) :: RH.Plans.BerryKeating.mellin_dilate
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean; laid out at the pin as module Plans.Nov02.BerryKeating = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_mellin_dilate
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating

section
open Real MeasureTheory RH.Thesis.Throat

/-- The Mellin transform diagonalises the dilation flow: `𝓜(U_x f)(s) = e^{x(½ − s)} 𝓜f(s)`. -/
@[blueprint "thm:rh-berrykeating-mellin-dilate"]
theorem mellin_dilate (x : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    mellin (fun u => ((dilate x f u : ℝ) : ℂ)) s =
      Complex.exp (x * (1 / 2 - s)) * mellin (fun u => ((f u : ℝ) : ℂ)) s := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_mellin_dilate.solution

end

end RH.BerryKeating
