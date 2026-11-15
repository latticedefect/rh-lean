-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.flipKernel_eq_density
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_flipKernel_eq_density
import Definitions.Def_RH_Triangle_HornWick
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory
open scoped ArithmeticFunction

/-- **The flip as a cosine density**: `flipKernel τ = ∫ (1/4)(1/cosh(u/2)) cos(τu) du`. -/
@[blueprint "thm:rh-zqswitch-magicmap-flipkernel-eq-density"]
theorem flipKernel_eq_density (τ : ℝ) :
    RH.HornWick.Wick.flipKernel τ = ∫ u in Set.univ, (1 / 4 * (1 / Real.cosh (u / 2))) * Real.cos (τ * u) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_flipKernel_eq_density.solution

end

end RH.ZQSwitch.MagicMap
