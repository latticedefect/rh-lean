-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.farTerm_le_geom
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_farTerm_le_geom
import Definitions.Def_MagicMap
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- Each far Lévy term is bounded by a geometric term: `farTerm L k ≤ 4 e^{−L/2} (e^{−2L})ᵏ`. -/
@[blueprint "thm:rh-zqswitch-magicmap-farterm-le-geom"]
theorem farTerm_le_geom (L : ℝ) (k : ℕ) : farTerm L k ≤ 4 * Real.exp (-L / 2) * Real.exp (-2 * L) ^ k := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_farTerm_le_geom.solution

end

end RH.ZQSwitch.MagicMap
