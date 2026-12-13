-- GENERATED definitions from intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: HolonomyTrace) :: YangMills.HolonomyTrace.Letters, YangMills.HolonomyTrace.Letters.rec, YangMills.HolonomyTrace.Letters.casesOn, YangMills.HolonomyTrace.Letters.noConfusion, YangMills.HolonomyTrace.Letters.mk, YangMills.HolonomyTrace.Letters.mk.noConfusion, YangMills.HolonomyTrace.Letters.x, YangMills.HolonomyTrace.Letters.nonneg, YangMills.HolonomyTrace.Letters.z, YangMills.HolonomyTrace.Letters.confined, YangMills.HolonomyTrace.Letters.B, YangMills.HolonomyTrace.Dominated
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/HolonomyTrace.lean; laid out at the pin as module Plans.Nov17.HolonomyTrace = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_U64_TraceConcentration
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.RelClasses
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

namespace YangMills.HolonomyTrace

section
open Finset MeasureTheory

/-- **Letters**: finitely many single-particle modes with weights `x_a ≥ 0` (for a thermal trace,
`x_a = e^{−E_a}` per unit of time). -/
structure Letters (α : Type*) [Fintype α] where
  x : α → ℝ
  nonneg : ∀ a, 0 ≤ x a

end

end YangMills.HolonomyTrace

namespace YangMills.HolonomyTrace.Letters

section
open Finset MeasureTheory
variable {α : Type*} [Fintype α] (L : Letters α)

/-- **The letter function** at time period `n`: `z n = Σ_a x_aⁿ`. -/
def z (n : ℕ) : ℝ := ∑ a, L.x a ^ n

end

end YangMills.HolonomyTrace.Letters

namespace YangMills.HolonomyTrace.Letters

section
open Finset MeasureTheory
variable {α : Type*} [Fintype α] (L : Letters α)

/-- **The confined partition function** at time period `n`, with the windings `1, …, K`:
`∏_{k=1}^{K} (1 − z (k n))⁻¹`. -/
noncomputable def confined (K n : ℕ) : ℝ := ∏ k ∈ range K, (1 - L.z ((k + 1) * n))⁻¹

end

end YangMills.HolonomyTrace.Letters

namespace YangMills.HolonomyTrace.Letters

section
open Finset MeasureTheory
variable {α : Type*} [Fintype α] (L : Letters α)

/-- The bound of the confined partition function: `B n = z n/(1 − z n)²`. -/
noncomputable def B (n : ℕ) : ℝ := L.z n / (1 - L.z n) ^ 2

end

end YangMills.HolonomyTrace.Letters

namespace YangMills.HolonomyTrace

section
open Finset MeasureTheory
open TraceConcentration
variable {α : Type*} [Fintype α] (L : Letters α) {ι : Type*} [Fintype ι] (S : Spectrum ι)

/-- **The trace is dominated by the confined holonomy integral** at time period `n` with `K` windings:
`Z n ≤ λ₁ⁿ · ∏_{k=1}^{K} (1 − z (k n))⁻¹`. -/
def Dominated (n K : ℕ) : Prop := S.Z n ≤ S.lam S.top ^ n * L.confined K n

end

end YangMills.HolonomyTrace
