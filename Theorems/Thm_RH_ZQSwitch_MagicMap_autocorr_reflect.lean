-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.autocorr_reflect
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_autocorr_reflect
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis
open scoped ArithmeticFunction

/-- **A jump and its reflection about the midpoint read at most the whole window**: `A_g(u) + A_g(log x − u) ≤ ‖g‖²` for
`0 ≤ u ≤ log x`. A jump `u` and its reflection `log x − u` together move at least all of the window's mass off itself. -/
@[blueprint "thm:rh-zqswitch-magicmap-autocorr-reflect"]
theorem autocorr_reflect {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ}
    (hu0 : 0 ≤ u) (huL : u ≤ Real.log x) :
    autocorr g u + autocorr g (Real.log x - u) ≤ ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_autocorr_reflect.solution

end

end RH.ZQSwitch.MagicMap
