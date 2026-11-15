-- GENERATED definitions from intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean@62cea0a8 (whole file; commit 62cea0a8, the Poincare form of the widening step) :: RH.ZQSwitch.MagicMap.nearTerm, RH.ZQSwitch.MagicMap.farTerm, RH.ZQSwitch.MagicMap.nearEnergy, RH.ZQSwitch.MagicMap.farMass, RH.ZQSwitch.MagicMap.rungMass, RH.ZQSwitch.MagicMap.overlapMass, RH.ZQSwitch.MagicMap.surfaceMass2, RH.ZQSwitch.MagicMap.jumpDensity, RH.ZQSwitch.MagicMap.photonFreeMass2
-- (intake copy intake/raw/plans_2026-11-07/zq_switch/MagicMap.lean; laid out at the pin as module Plans.Nov07.MagicMap = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit61 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_LevyEnergy
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- The near part of the `k`-th archimedean Lévy term: `∫_{(0, L]} 2e^{−(2k+½)u}(‖g‖² − A_g(u)) du`, the jumps of length at most `L`. -/
noncomputable def nearTerm (L : ℝ) (g : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ u in Set.Ioc (0:ℝ) L, 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * ((∫ w, g w ^ 2) - autocorr g u)

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- The far mass of the `k`-th archimedean Lévy term: `2e^{−(2k+½)L}/(2k+½) = ∫_L^∞ 2e^{−(2k+½)u} du`. -/
noncomputable def farTerm (L : ℝ) (k : ℕ) : ℝ :=
  2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * L) / (2 * (k : ℝ) + 1 / 2)

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- The near archimedean jump energy `∑ₖ nearTerm L g k`. -/
noncomputable def nearEnergy (L : ℝ) (g : ℝ → ℝ) : ℝ := ∑' k : ℕ, nearTerm L g k

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- The far archimedean Lévy mass `∑ₖ farTerm L k = ∫_L^∞ 2e^{−u/2}/(1 − e^{−2u}) du`. -/
noncomputable def farMass (L : ℝ) : ℝ := ∑' k : ℕ, farTerm L k

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **The rung mass at `n`**: `k(0) − 2 ∑_{m ≤ n} Λ(m)/√m + farMass (log(n+1))`, the diagonal coefficient of `weilForm n` on
level-`(n+1)` windows. The prime `n + 1` does not enter it. -/
noncomputable def rungMass (n : ℕ) : ℝ := archKernel 0 - 2 * combMass (n : ℝ) + farMass (Real.log ((n : ℝ) + 1))

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- The window's `L²` mass on `[−a, a − u]`, `a = (log x)/2`: what the shift by `u` leaves overlapping. -/
noncomputable def overlapMass (x : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ w in (-(Real.log x / 2))..(Real.log x / 2 - u), g w ^ 2

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **The surface mass at rung 2**: `k(0) − (log 2)/√2 + farMass ((log 3)/2)`. The prime `2` enters at half strength: its jump
`log 2` exceeds the half-window `(log 3)/2`, so it moves at least half the window off itself. -/
noncomputable def surfaceMass2 : ℝ := archKernel 0 - Real.log 2 / Real.sqrt 2 + farMass (Real.log 3 / 2)

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- The archimedean Lévy density at `L`: `∑ₖ 2e^{−(2k+½)L} = 2e^{−L/2}/(1 − e^{−2L})`. -/
noncomputable def jumpDensity (L : ℝ) : ℝ := ∑' k : ℕ, 2 * Real.exp (-(2 * (k : ℝ) + 1 / 2) * L)

end

end RH.ZQSwitch.MagicMap

namespace RH.ZQSwitch.MagicMap

section
open MeasureTheory RH.Thesis RH.Thesis.LevyEnergy
open scoped ArithmeticFunction

/-- **The photon-free mass at rung 2**: `k(0) − (log 2)/√2 + farMass (log 3) + 2 tanh((log 3)/2) · jumpDensity (log 3)`. -/
noncomputable def photonFreeMass2 : ℝ :=
  archKernel 0 - Real.log 2 / Real.sqrt 2 + farMass (Real.log 3)
    + 2 * Real.sinh (Real.log 3 / 2) / Real.cosh (Real.log 3 / 2) * jumpDensity (Real.log 3)

end

end RH.ZQSwitch.MagicMap
