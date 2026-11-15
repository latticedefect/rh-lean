-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.weilForm_mass
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_weilForm_mass
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **The mass form of the Weil form at level `x`**: on every level-`x` window (`x > 1`),
`weilForm x g = 2M₀² + nearEnergy (log x) g + combEnergy x g + (k(0) − 2 ∑_{m ≤ x} Λ(m)/√m + farMass (log x)) · ‖g‖²`,
with `nearEnergy ≥ 0` and `combEnergy ≥ 0`. The far archimedean jumps have moved into the mass. -/
@[blueprint "thm:rh-zqswitch-magicmap-weilform-mass"]
theorem weilForm_mass {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = 2 * poleMoment g ^ 2 + nearEnergy (Real.log x) g + combEnergy x g
      + (archKernel 0 - 2 * combMass x + farMass (Real.log x)) * ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_weilForm_mass.solution

end

end RH.ZQSwitch.MagicMap
