-- GENERATED definitions from intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean@94422a6c (lines 5-107; commit 94422a6c, the transform of a dilated reader) :: RH.OneSided.gfun
-- (intake copy intake/raw/plans_2026-11-15/one_sided_riesz/DilationAverage.lean; laid out at the pin as module Plans.Nov15.DilationAverage = config preamble + lines 5-107 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit62 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RieszReader
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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

/-- The integrand of the sharp reader's transform. -/
def gfun (s : ℂ) (v : ℝ) : ℂ := (v : ℂ) ^ (-(s + 1)) * ((err0 v : ℝ) : ℂ)

end

end RH.OneSided
