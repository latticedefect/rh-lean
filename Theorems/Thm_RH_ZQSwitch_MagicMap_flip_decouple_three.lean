-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.flip_decouple_three
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_flip_decouple_three
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis
open scoped ArithmeticFunction

/-- **The flip at level 3 on photon-free windows**: `|flip pairing| ≤ (2 log 3/25) ‖g‖²` (about `0.088 ‖g‖²`),
with `c = 7/32`: on `[−log 3, log 3]`, `(1/4)/cosh(t/2)` is within `1/25` of `(7/32) cosh(t/2)`. -/
@[blueprint "thm:rh-zqswitch-magicmap-flip-decouple-three"]
theorem flip_decouple_three {g : ℝ → ℝ} (hg : IsWindow 3 g) (hM : poleMoment g = 0) :
    |(1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.HornWick.Wick.flipKernel τ)|
      ≤ 2 * Real.log 3 * (1 / 25) * ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_flip_decouple_three.solution

end

end RH.ZQSwitch.MagicMap
