-- GENERATED definitions from intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean@e58ddee4f (whole file; commit e58ddee4f, plans 2026-12-13/rank16 holonomy: Rank16Reduction) :: RH.Rank16Holonomy.diagRep, RH.Rank16Holonomy.twistRep, RH.Rank16Holonomy.sumRep
-- (intake copy intake/raw/plans_2026-12-13/rank16_holonomy/Rank16Reduction.lean; laid out at the pin as module Plans.Dec13.Rank16Reduction = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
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

namespace RH.Rank16Holonomy

section

/-- `σ ↦ diag(χ(σ)^{e i})`: the direct sum of the powers `χ^{e i}` of a character. -/
noncomputable def diagRep {G K ι : Type*} [Group G] [Field K] [Fintype ι] [DecidableEq ι] (χ : G →* Kˣ)
    (e : ι → ℕ) : G →* Matrix ι ι K where
  toFun σ := Matrix.diagonal fun i => (χ σ : K) ^ (e i)
  map_one' := by simp
  map_mul' a b := by simp [Matrix.diagonal_mul_diagonal, mul_pow]

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section

/-- `σ ↦ blockDiag(χ(σ)^k ρ(σ))_{k < 4}`: the twist `ρ ⊗ (1 ⊕ χ ⊕ χ² ⊕ χ³)`. -/
noncomputable def twistRep {G K : Type*} [Group G] [Field K] (χ : G →* Kˣ)
    (ρ : G →* Matrix (Fin 2) (Fin 2) K) : G →* Matrix (Fin 2 × Fin 4) (Fin 2 × Fin 4) K where
  toFun σ := Matrix.blockDiagonal fun k : Fin 4 => ((χ σ : K) ^ (k : ℕ)) • ρ σ
  map_one' := by simp; exact Matrix.blockDiagonal_one
  map_mul' a b := by
    rw [← Matrix.blockDiagonal_mul]
    congr 1; funext k
    simp only [map_mul, Units.val_mul, mul_pow, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1; ring

end

end RH.Rank16Holonomy

namespace RH.Rank16Holonomy

section

/-- `σ ↦ ρ₁(σ) ⊕ ρ₂(σ)`: the direct sum of two matrix representations. -/
noncomputable def sumRep {G K m n : Type*} [Group G] [Field K] [Fintype m] [DecidableEq m] [Fintype n]
    [DecidableEq n] (ρ₁ : G →* Matrix m m K) (ρ₂ : G →* Matrix n n K) : G →* Matrix (m ⊕ n) (m ⊕ n) K where
  toFun σ := Matrix.fromBlocks (ρ₁ σ) 0 0 (ρ₂ σ)
  map_one' := by simp [Matrix.fromBlocks_one]
  map_mul' a b := by simp [Matrix.fromBlocks_multiply]

end

end RH.Rank16Holonomy
