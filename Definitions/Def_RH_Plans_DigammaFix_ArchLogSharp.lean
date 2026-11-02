-- GENERATED definitions from intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean@6b0a461e (whole file; digamma_fix, commit 6b0a461e) :: RH.Plans.DigammaFix.ArchLogSharp.tailB
-- (intake copy intake/raw/plans_2026-11-02/digamma_fix/ArchLogSharp.lean; laid out at the pin as module Plans.Nov02.ArchLogSharp = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit27 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Real.Basic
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
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Plans.DigammaFix.ArchLogSharp

section
open Filter Topology

/-- The tail error `∑ₘ 2/((m − ¼)² + y²)`. -/
noncomputable def tailB (y : ℝ) : ℝ := ∑' m : ℕ, 2 / (((m : ℝ) - 1 / 4) ^ 2 + y ^ 2)

end

end RH.Plans.DigammaFix.ArchLogSharp
