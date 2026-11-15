-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.weilForm_ge_of_rungMass_nonneg
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_weilForm_ge_of_rungMass_nonneg
import Definitions.Def_MagicMap
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **A nonnegative rung mass closes the rung outright**, pole included: if `rungMass n ≥ 0` (`n ≥ 2`), then
`weilForm n g ≥ 2M₀² ≥ 0` on every level-`(n+1)` window. -/
@[blueprint "thm:rh-zqswitch-magicmap-weilform-ge-of-rungmass-nonneg"]
theorem weilForm_ge_of_rungMass_nonneg {n : ℕ} (hn : 2 ≤ n) (h : 0 ≤ rungMass n) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) : 2 * poleMoment g ^ 2 ≤ weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_weilForm_ge_of_rungMass_nonneg.solution

end

end RH.ZQSwitch.MagicMap
