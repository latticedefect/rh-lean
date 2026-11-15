-- GENERATED statement from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.integral_sech_half_cos
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_ZQSwitch_MagicMap_integral_sech_half_cos
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory
open scoped ArithmeticFunction

/-- **The flip's cosine density**: `∫ cos(τu)/cosh(u/2) du = 2π/cosh(πτ)`, from `sech_fourier` at the complex angle
`ω = 2πiτ` (`1/cos(ω/2) = 1/cosh(πτ)`) and `u = 2πr`. -/
@[blueprint "thm:rh-zqswitch-magicmap-integral-sech-half-cos"]
theorem integral_sech_half_cos (τ : ℝ) :
    ∫ u : ℝ, (1 / Real.cosh (u / 2)) * Real.cos (τ * u) = 2 * Real.pi / Real.cosh (Real.pi * τ) := by p2m_exact_reverting @P2MW.S_RH_ZQSwitch_MagicMap_integral_sech_half_cos.solution

end

end RH.ZQSwitch.MagicMap
