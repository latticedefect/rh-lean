-- GENERATED definitions from intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean@3a1e6d34 (whole file; commit 3a1e6d34, the Keiper-Li door: RH iff bounds on the Li coefficients) :: RH.Plans.DoorDeBruijn.Li.wOf, RH.Plans.DoorDeBruijn.Li.ZeroData, RH.Plans.DoorDeBruijn.Li.ZeroData.mk, RH.Plans.DoorDeBruijn.Li.ZeroData.ρ, RH.Plans.DoorDeBruijn.Li.ZeroData.m, RH.Plans.DoorDeBruijn.Li.ZeroData.lam, RH.Plans.DoorDeBruijn.LiXi.xiZeroData, RH.Plans.DoorDeBruijn.LiXi.liCoeff
-- (intake copy intake/raw/plans_2026-11-03/door_debruijn/DoorDeBruijn.lean; laid out at the pin as module Plans.Nov03.DoorDeBruijn = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_Hadamard
import Definitions.Def_RH_Thesis_Xi
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Meromorphic.Divisor
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Max
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Order.Basic
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.CoeSort
import Mathlib.Data.Set.Defs
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.IsEmpty.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Filter.Tendsto
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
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
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.LocallyFinsupp
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.UniformSpace.Defs
import Mathlib.Topology.UniformSpace.Real
import Theorems.Thm_RH_Thesis_Xi_xiZeros_summable_divisor_inv_sq
import Theorems.Thm_RH_Thesis_Xi_xi_zero_iff
import Vendor.Nov01.Hadamard
import Vendor.Nov01.Xi

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- The Li variable `w = 1 - 1/ρ`.  `|w| = 1 ↔ Re ρ = 1/2`. -/
noncomputable def wOf (ρ : ℂ) : ℂ := 1 - ρ⁻¹

end

end RH.DoorDeBruijn.Li

namespace RH.DoorDeBruijn.Li

section
open Complex Finset Filter Topology

/-- Abstract data of a zero set: points `ρ i ≠ 0` with `|Re ρ i| ≤ 1`, multiplicities `m i ≥ 1`, and
`Σ m/‖ρ‖² < ∞`.  (For `ξ`: `ρ` the zeros, `m` = `xiDivisor`.) -/
structure ZeroData (ι : Type*) where
  ρ : ι → ℂ
  m : ι → ℕ
  ne_zero : ∀ i, ρ i ≠ 0
  re_abs_le : ∀ i, |(ρ i).re| ≤ 1
  one_le_m : ∀ i, 1 ≤ m i
  summable : Summable (fun i => (m i : ℝ) / ‖ρ i‖ ^ 2)

end

end RH.DoorDeBruijn.Li

namespace RH.DoorDeBruijn.Li.ZeroData

section
open Complex Finset Filter Topology
variable {ι : Type*} (D : ZeroData ι)

/-- **The Li coefficient** `λ_n = Σ_ρ m_ρ Re (1 - (1 - 1/ρ)^n)` (real parts termwise; since the zero set is closed
under `ρ ↦ ρ̄` this is the usual `Σ_ρ [1 - (1-1/ρ)^n]`, and unlike the latter it converges absolutely). -/
noncomputable def lam (n : ℕ) : ℝ := ∑' i, (D.m i : ℝ) * (1 - wOf (D.ρ i) ^ n).re

end

end RH.DoorDeBruijn.Li.ZeroData

namespace RH.DoorDeBruijn.LiXi

section
open Complex Finset Filter Topology
open RH.Thesis RH.Thesis.Xi

/-- ξ's zeros with multiplicity, as `ZeroData`. -/
noncomputable def xiZeroData : Li.ZeroData XiZeros where
  ρ u := u.val
  m u := (xiDivisor u.val).toNat
  ne_zero u := by
    intro h
    have := u.property
    rw [h, xi_zero] at this
    norm_num at this
  re_abs_le u := by
    have h := ((xi_zero_iff u.val).1 u.property).2
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  one_le_m u := by
    have h1 := one_le_ball_divisor (R := ‖u.val‖) u.property le_rfl
    have h2 := xiDivisor_eq_ball_divisor (R := ‖u.val‖) (z := u.val) le_rfl
    omega
  summable := by
    refine (xiZeros_summable_divisor_inv_sq).congr (fun u => ?_)
    have h1 := one_le_ball_divisor (R := ‖u.val‖) u.property le_rfl
    have h2 := xiDivisor_eq_ball_divisor (R := ‖u.val‖) (z := u.val) le_rfl
    have h3 : (xiDivisor u.val : ℝ) = (((xiDivisor u.val).toNat : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg (by omega)).symm
    show (xiDivisor u.val : ℝ) / ‖u.val‖ ^ 2 = (((xiDivisor u.val).toNat : ℕ) : ℝ) / ‖u.val‖ ^ 2
    rw [← h3]

end

end RH.DoorDeBruijn.LiXi

namespace RH.DoorDeBruijn.LiXi

section
open Complex Finset Filter Topology
open RH.Thesis RH.Thesis.Xi

/-- **The Keiper–Li coefficient** `λ_n = Σ_ρ m_ρ Re (1 - (1 - 1/ρ)^n)` over the zeros of ξ. -/
noncomputable def liCoeff (n : ℕ) : ℝ := xiZeroData.lam n

end

end RH.DoorDeBruijn.LiXi
