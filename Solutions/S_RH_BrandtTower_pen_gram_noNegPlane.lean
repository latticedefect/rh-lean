-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PontryaginPencil.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.pen_gram_noNegPlane
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['gram_noNegPlane_brandt', 'pen_zero_zero'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_pen_gram_noNegPlane.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_gram_noNegPlane', 'RH_BrandtTower_pen_noNegPlane', 'RH_BrandtTower_pen_zero_left'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Theorems.Thm_RH_BrandtTower_gram_noNegPlane
import Theorems.Thm_RH_BrandtTower_pen_noNegPlane
import Theorems.Thm_RH_BrandtTower_pen_zero_left
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from PontryaginPencil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix

namespace BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The pencil form -/

private lemma pen_zero_zero (ℓ : ℕ) : B.pen ℓ 0 0 = 0 := B.pen_zero_left ℓ 0

/-! ### 2. Nonnegative on the cusp space -/

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-! ### 7. Gram matrices -/

/-- The Brandt-module version: `NoNegPlane B f` for `f` with `f 0 0 = 0`. -/
private theorem gram_noNegPlane_brandt (f : (Fin B.H → ℂ) → (Fin B.H → ℂ) → ℂ) (h0 : f 0 0 = 0)
    (hf : NoNegPlane B f) {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, ¬ (LinearIndependent ℂ ![a, b] ∧
      ∀ c d : ℂ, (c, d) ≠ 0 → (gramForm f vec (c • a + d • b) (c • a + d • b)).re < 0) :=
  gram_noNegPlane f h0 hf vec

/-- **Corollary for the pencil**: the Gram form of any finite family of Brandt vectors under `pen ℓ` has no
negative-definite plane. -/
theorem _root_.P2MW.S_RH_BrandtTower_pen_gram_noNegPlane.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, ¬ (LinearIndependent ℂ ![a, b] ∧
      ∀ c d : ℂ, (c, d) ≠ 0 → (gramForm (B.pen ℓ) vec (c • a + d • b) (c • a + d • b)).re < 0) :=
  B.gram_noNegPlane_brandt (B.pen ℓ) (B.pen_zero_zero ℓ) (B.pen_noNegPlane ℓ hℓ hℓp hH) vec

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH
