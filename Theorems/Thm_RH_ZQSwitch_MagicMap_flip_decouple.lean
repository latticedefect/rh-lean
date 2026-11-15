-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.flip_decouple
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_flip_decouple
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Trigonometric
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
import Mathlib.Data.Set.Defs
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

/-- **The flip decouples on photon-free windows.** On a photon-free level-`x` window, for any `c` and `B` with
`|(1/4)/cosh(t/2) − c cosh(t/2)| ≤ B` on `[−log x, log x]`, the flip pairing is at most `2 log x · B · ‖g‖²` in size: the pole term
reads `cosh(t/2)` (`photon_pairing`), so a photon-free window sees only the flip minus its best photon multiple. -/
@[blueprint "thm:rh-zqswitch-magicmap-flip-decouple"]
theorem flip_decouple {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (hM : poleMoment g = 0) (c B : ℝ)
    (hB : ∀ t ∈ Set.Icc (-Real.log x) (Real.log x), |1 / 4 * (1 / Real.cosh (t / 2)) - c * Real.cosh (t / 2)| ≤ B) :
    |(1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * RH.HornWick.Wick.flipKernel τ)|
      ≤ 2 * Real.log x * B * ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_flip_decouple.solution

end

end RH.ZQSwitch.MagicMap
