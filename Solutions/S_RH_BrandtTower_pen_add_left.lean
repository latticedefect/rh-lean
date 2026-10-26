-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PontryaginPencil.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.pen_add_left
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['ip_add_left'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_pen_add_left.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_def'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Theorems.Thm_RH_BrandtTower_ip_def
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Init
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

private lemma ip_add_left (u v w : Fin B.H → ℂ) : B.ip (u + v) w = B.ip u w + B.ip v w := by
  simp only [ip_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-! ### Self-adjointness and the photon -/

/-! ### The exact photon/cusp split -/

/-! ### The Chebyshev bound for a symmetric operator (real-variable and spectral parts) -/

/-! ### Transport to Mathlib's Euclidean space -/

end BrandtTower

end

end RH


-- ---- from PontryaginPencil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The pencil form -/

lemma _root_.P2MW.S_RH_BrandtTower_pen_add_left.solution (ℓ : ℕ) (u u' v : Fin B.H → ℂ) :
    B.pen ℓ (u + u') v = B.pen ℓ u v + B.pen ℓ u' v := by
  simp only [pen, Matrix.mulVec_add, ip_add_left]; ring

/-! ### 2. Nonnegative on the cusp space -/

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-! ### 7. Gram matrices -/

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH
