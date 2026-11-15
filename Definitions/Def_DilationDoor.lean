-- GENERATED definitions from intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean@24957b1d (lines 6-380; commit 24957b1d, the door for averages of the sharp error over dilations) :: RH.OneSided.dilAvg, RH.OneSided.dilReader, RH.OneSided.dilMult
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationDoor.lean; laid out at the pin as module Plans.Nov15.DilationDoor = config preamble + lines 6-380 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RieszReader
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- The sharp error averaged over dilations with weight `k` on `[1, w]`. -/
def dilAvg (k : ℝ → ℝ) (w x : ℝ) : ℝ := ∫ u in (1 : ℝ)..w, err0 (x * u) * k u

end

end RH.OneSided

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- The dilation average in the Mellin normalisation. -/
def dilReader (k : ℝ → ℝ) (w x : ℝ) : ℝ := dilAvg k w x * x ^ (-(1 / 2 : ℝ))

end

end RH.OneSided

namespace RH.OneSided

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ArithmeticFunction

/-- The multiplier of the weight: `∫₁^w k(u) u^s du`. -/
def dilMult (k : ℝ → ℝ) (w : ℝ) (s : ℂ) : ℂ := ∫ u in (1 : ℝ)..w, ((k u : ℝ) : ℂ) * (u : ℂ) ^ s

end

end RH.OneSided
