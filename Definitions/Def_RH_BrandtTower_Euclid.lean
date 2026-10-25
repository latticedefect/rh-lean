-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 677706748
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). Def bundle Def_RH_BrandtTower_Euclid: toE, fromE, Op, K.
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Set.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

/-- `v ↦ (v_i / √w_i)`: the Eichler inner product becomes the standard one. -/
def toE : (Fin B.H → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin B.H) where
  toFun v := WithLp.toLp 2 (fun i => v i / (B.sq i : ℂ))
  map_add' u v := by ext i; simp [add_div]
  map_smul' a v := by ext i; simp [mul_div_assoc]

/-- The inverse of `toE`: `x ↦ (√w_i x_i)`. -/
def fromE : EuclideanSpace ℂ (Fin B.H) →ₗ[ℂ] (Fin B.H → ℂ) where
  toFun x := fun i => (B.sq i : ℂ) * x i
  map_add' u v := by ext i; simp [mul_add]
  map_smul' a v := by ext i; simp; ring

/-- `T n` in the Euclidean model: `toE ∘ T n ∘ fromE`. -/
def Op (n : ℕ) : EuclideanSpace ℂ (Fin B.H) →ₗ[ℂ] EuclideanSpace ℂ (Fin B.H) :=
  B.toE ∘ₗ Matrix.mulVecLin (B.T n) ∘ₗ B.fromE

/-- The cusp space in the Euclidean model: the orthogonal complement of the photon. -/
def K : Submodule ℂ (EuclideanSpace ℂ (Fin B.H)) := (ℂ ∙ B.toE (photon B.H))ᗮ

end BrandtTower

end

end RH
