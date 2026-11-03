-- GENERATED definitions from intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean@a5dbafdd (whole file; commit a5dbafdd, Berry-Keating on the throat: the generator, the Mellin spectrum, the semiclassical count) :: RH.Plans.BerryKeating.bk
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BerryKeating.lean; laid out at the pin as module Plans.Nov02.BerryKeating = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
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
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.BerryKeating

section
open Real MeasureTheory

/-- The Berry–Keating generator `A f = u f′ + f/2`; `H = −iA = ½(xp + px)`. -/
noncomputable def bk (f : ℝ → ℝ) (u : ℝ) : ℝ := u * deriv f u + f u / 2

end

end RH.BerryKeating
