-- GENERATED definitions from intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean@a3f53b2a (whole file; commit a3f53b2a, the Gaussian gives equality in the d=2 Turan and d=3 inequalities) :: RH.Plans.Hammer.GaussBoundary.bG
-- (intake copy intake/raw/plans_2026-11-05/hammer/GaussBoundary.lean; laid out at the pin as module Plans.Nov05.GaussBoundary = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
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

namespace RH.Hammer.GaussBoundary

section
open Real MeasureTheory

noncomputable def bG (m : ℕ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m : ℝ) * exp (-1 * u ^ (2 : ℝ))

end

end RH.Hammer.GaussBoundary
