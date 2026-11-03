-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean@a5dbafdd (whole file; commit a5dbafdd, Berry-Keating on the throat: the generator, the Mellin spectrum, the semiclassical count) :: RH.Plans.BerryKeating.mellin_xi
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean; laid out at the pin as module Plans.Nov02.BerryKeating = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_mellin_xi
import Definitions.Def_RH_Thesis_Throat_Dilate
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.BerryKeating

section
open Real MeasureTheory RH.Thesis.Throat

/-- The throat's ground state `ξ` has Mellin spectrum `2^{1/4} Γℝ(s)/2`. -/
@[blueprint "thm:rh-berrykeating-mellin-xi"]
theorem mellin_xi {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u => ((xi u : ℝ) : ℂ)) s = ((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2) := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_mellin_xi.solution

end

end RH.BerryKeating
