-- GENERATED definitions from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/DeBruijnBudget.lean@677706748 :: RHClose.DeBruijnBudget.HeckeInnerProduct, RHClose.DeBruijnBudget.heightGram
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/DeBruijnBudget.lean; laid out at the pin as module RHClose.HeightGram = config preamble + lines 522-700 of the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit10 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Basic
import Mathlib.Order.Basic

namespace RH.Thesis.DeBruijnBudget

open Matrix RH.Thesis.HeckeLOperator

noncomputable section

/-- **A Hecke-self-adjoint inner product** on the Brandt module (the Petersson / height form): positive definite, and every `T n`
self-adjoint for it. -/
structure HeckeInnerProduct {H N : ℕ} (S : HeckeTower H N) where
  ip : (Fin H → ℝ) → (Fin H → ℝ) → ℝ
  symm : ∀ v w, ip v w = ip w v
  add_left : ∀ u v w, ip (u + v) w = ip u w + ip v w
  smul_left : ∀ (c : ℝ) v w, ip (c • v) w = c * ip v w
  pos : ∀ v, v ≠ 0 → 0 < ip v v
  selfAdjoint : ∀ n v w, ip ((S.T n).map (Int.cast : ℤ → ℝ) *ᵥ v) w = ip v ((S.T n).map (Int.cast : ℤ → ℝ) *ᵥ w)

/-- The height Gram over Hecke indices: `⟨T_m v, T_n v⟩`. -/
def heightGram {H N : ℕ} {S : HeckeTower H N} (P : HeckeInnerProduct S) (v : Fin H → ℝ) (m n : ℕ) : ℝ :=
  P.ip ((S.T m).map (Int.cast : ℤ → ℝ) *ᵥ v) ((S.T n).map (Int.cast : ℤ → ℝ) *ᵥ v)

end

end RH.Thesis.DeBruijnBudget
