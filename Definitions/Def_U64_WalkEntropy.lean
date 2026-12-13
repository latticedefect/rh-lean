-- GENERATED definitions from intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean@ead650685 (whole file; commit ead650685, plans 2026-11-17/ym gap newer: WalkEntropy) :: YangMills.Walk.casesOn, YangMills.Walk.rec, YangMills.Walk, YangMills.Walk.noConfusion, YangMills.Walk.mk.noConfusion, YangMills.Walk.mk, YangMills.Walk.π, YangMills.Walk.P, YangMills.Walk.ofRowSum, YangMills.Walk.c, YangMills.Walk.step, YangMills.Walk.R, YangMills.Walk.loss, YangMills.Walk.dissipation
-- (intake copy intake/raw/plans_2026-11-17/ym_gap_newer/WalkEntropy.lean; laid out at the pin as module Plans.Nov17.WalkEntropy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Group.Unbundled.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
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
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace YangMills

noncomputable section
open Finset

/-- **A reversible walk.** Positive weights `π`, a nonnegative kernel `P` with row sums one (the Ward identity:
the constants are fixed), and detailed balance (the kernel is self-adjoint for the weights). -/
structure Walk (ι : Type*) [Fintype ι] where
  π : ι → ℝ
  P : ι → ι → ℝ
  π_pos : ∀ i, 0 < π i
  P_nonneg : ∀ i j, 0 ≤ P i j
  ward : ∀ i, ∑ j, P i j = 1
  balance : ∀ i j, π i * P i j = π j * P j i

end

end YangMills

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The walk of a Hecke operator.** A nonnegative matrix `B` with constant row sum `c > 0` (Ward) that is
self-adjoint for positive masses `m` (Eichler) is `c` times a reversible walk. -/
def ofRowSum (m : ι → ℝ) (B : ι → ι → ℝ) (c : ℝ) (hm : ∀ i, 0 < m i) (hB : ∀ i j, 0 ≤ B i j)
    (hc : 0 < c) (hrow : ∀ i, ∑ j, B i j = c) (hbal : ∀ i j, m i * B i j = m j * B j i) : Walk ι where
  π := m
  P := fun i j => B i j / c
  π_pos := hm
  P_nonneg := fun i j => div_nonneg (hB i j) hc.le
  ward := fun i => by rw [← Finset.sum_div, hrow i, div_self hc.ne']
  balance := fun i j => by rw [← mul_div_assoc, ← mul_div_assoc, hbal i j]

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- The conductance of the pair `i`, `j`. -/
def c (i j : ι) : ℝ := w.π i * w.P i j

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- One step of the walk on a function. -/
def step (f : ι → ℝ) (i : ι) : ℝ := ∑ j, w.P i j * f j

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The reverse relative entropy** `R(f) = D(π ‖ πf) = −Σ π_i log f_i` of a positive density `f`. -/
def R (f : ι → ℝ) : ℝ := -∑ i, w.π i * Real.log (f i)

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The loss**: the Dirichlet form `½ Σ c_ij (u_i − u_j)²`. -/
def loss (u : ι → ℝ) : ℝ := (1 / 2) * ∑ i, ∑ j, w.c i j * (u i - u j) ^ 2

end

end YangMills.Walk

namespace YangMills.Walk

noncomputable section
open Finset
variable {ι : Type*} [Fintype ι] (w : Walk ι)

/-- **The entropy dissipation**: `½ Σ c_ij (f_i − f_j)² / (f_i f_j)`. -/
def dissipation (f : ι → ℝ) : ℝ := (1 / 2) * ∑ i, ∑ j, w.c i j * ((f i - f j) ^ 2 / (f i * f j))

end

end YangMills.Walk
