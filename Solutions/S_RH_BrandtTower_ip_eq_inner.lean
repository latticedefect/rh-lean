-- GENERATED from new-physics/brandt_bridge/BrandtBridge/BrandtTower.lean @ 677706748 :: BrandtBridge.Bridge.BrandtTower.ip_eq_inner
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_def', 'sq_mul_sq', 'sq_pos', 'toE_apply'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_ip_eq_inner.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.CStarAlgebra.Module.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.WithLp
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from BrandtTower.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### The Eichler inner product -/

private lemma ip_def (u v : Fin B.H → ℂ) :
    B.ip u v = ∑ i, (starRingEnd ℂ) (u i) * v i * (((B.weight i)⁻¹ : ℝ) : ℂ) := rfl

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

private lemma sq_pos (i : Fin B.H) : 0 < B.sq i := Real.sqrt_pos.2 (B.weight_pos i)

private lemma sq_mul_sq (i : Fin B.H) : B.sq i * B.sq i = B.weight i :=
  Real.mul_self_sqrt (B.weight_pos i).le

private lemma toE_apply (v : Fin B.H → ℂ) (i : Fin B.H) : B.toE v i = v i / (B.sq i : ℂ) := rfl

lemma _root_.P2MW.S_RH_BrandtTower_ip_eq_inner.solution (u v : Fin B.H → ℂ) : B.ip u v = inner ℂ (B.toE u) (B.toE v) := by
  rw [ip_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, toE_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (B.sq i : ℂ) ≠ 0 := by exact_mod_cast (B.sq_pos i).ne'
  have hw : ((B.weight i : ℝ) : ℂ) = (B.sq i : ℂ) * (B.sq i : ℂ) := by
    rw [← Complex.ofReal_mul, B.sq_mul_sq]
  change (starRingEnd ℂ) (u i) * v i * (((B.weight i)⁻¹ : ℝ) : ℂ) =
    v i / (B.sq i : ℂ) * star (u i / (B.sq i : ℂ))
  simp only [Complex.star_def, map_div₀, Complex.conj_ofReal]
  push_cast
  rw [hw]
  field_simp

end BrandtTower

end

end RH
