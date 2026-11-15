-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.levyTerm_split
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_levyTerm_split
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
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **A far jump is exact mass.** On a level-`x` window (`x > 1`), the `k`-th archimedean Lévy term is its near part plus
`farTerm (log x) k · ‖g‖²`: a jump longer than `log x` moves the window off itself, so it costs `‖g‖²` exactly. This is the
Lévy-form reading of a cosine beyond `log x` reading nothing on level-`x` windows. -/
@[blueprint "thm:rh-zqswitch-magicmap-levyterm-split"]
theorem levyTerm_split {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (k : ℕ) :
    levyTerm g k = nearTerm (Real.log x) g k + farTerm (Real.log x) k * ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_levyTerm_split.solution

end

end RH.ZQSwitch.MagicMap
