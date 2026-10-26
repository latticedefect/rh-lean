-- GENERATED from new-physics/brandt_bridge/BrandtBridge/Spectral.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.Op_mul
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_Op_mul.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_Op_toE'].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Theorems.Thm_RH_BrandtTower_Op_toE
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from Spectral.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

lemma _root_.P2MW.S_RH_BrandtTower_Op_mul.solution {m n : ℕ} (h : Nat.Coprime m n) (x : EuclideanSpace ℂ (Fin B.H)) :
    B.Op (m * n) x = B.Op m (B.Op n x) := by
  have e : B.Op n x = B.toE (B.T n *ᵥ B.fromE x) := rfl
  have e2 : B.Op (m * n) x = B.toE (B.T (m * n) *ᵥ B.fromE x) := rfl
  rw [e, Op_toE, e2, B.T_mul m n h, Matrix.mulVec_mulVec]

end BrandtTower

end

end RH
