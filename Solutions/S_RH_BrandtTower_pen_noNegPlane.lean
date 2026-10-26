-- GENERATED from new-physics/brandt_bridge/BrandtBridge/PontryaginPencil.lean @ 406163015 :: BrandtBridge.Bridge.BrandtTower.pen_noNegPlane
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_BrandtTower_pen_noNegPlane.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_add_right', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_pen_cusp_nonneg'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Theorems.Thm_RH_BrandtTower_ip_add_right
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_pen_cusp_nonneg
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Order.Defs.PartialOrder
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

/-! ### 2. Nonnegative on the cusp space -/

/-! ### 3. The photon is an eigenvector at a prime -/

/-! ### 4. Negative on the photon -/

/-! ### 5. Negative planes -/

/-! ### 6. The theorem: one negative square -/

/-- **The Brandt module with the pencil form has one negative square**: no 2-dimensional subspace is
negative definite. A plane meets the cusp hyperplane `ip 𝟙 · = 0` in a nonzero vector, where `pen ≥ 0`. -/
theorem _root_.P2MW.S_RH_BrandtTower_pen_noNegPlane.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H) :
    ∀ u v, ¬ NegPlane B (B.pen ℓ) u v := by
  intro u v ⟨_, hneg⟩
  set α := B.ip (photon B.H) u with hα
  set β := B.ip (photon B.H) v with hβ
  -- a nonzero (a, b) with a α + b β = 0
  obtain ⟨a, b, hab, hz⟩ : ∃ a b : ℂ, (a, b) ≠ 0 ∧ a * α + b * β = 0 := by
    by_cases h : α = 0 ∧ β = 0
    · exact ⟨1, 0, by simp, by rw [h.1]; simp⟩
    · refine ⟨β, -α, ?_, by ring⟩
      intro h0
      apply h
      have h1 : β = 0 := congrArg Prod.fst h0
      have h2 : -α = 0 := congrArg Prod.snd h0
      exact ⟨neg_eq_zero.1 h2, h1⟩
  have hw : B.ip (photon B.H) (a • u + b • v) = 0 := by
    rw [ip_add_right, ip_smul_right, ip_smul_right]; exact hz
  have h1 := B.pen_cusp_nonneg ℓ hℓ hℓp _ hw
  have h2 := hneg a b hab
  linarith

/-! ### 7. Gram matrices -/

/-! ### 8. Hermitian matrices: negative eigenvalues give negative planes -/

end BrandtTower

end

end RH
