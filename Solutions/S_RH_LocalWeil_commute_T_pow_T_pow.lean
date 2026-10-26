-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015 :: BrandtBridge.Bridge.LocalWeil.commute_T_pow_T_pow
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['commute_T_T_pow'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_LocalWeil_commute_T_pow_T_pow.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_LocalWeil_T_pow_one', 'RH_LocalWeil_T_pow_zero', 'RH_LocalWeil_T_rec_nat'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit3.json, wave <= 1 (gen.py --units unit2,unit3 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Euclid
import Definitions.Def_RH_BrandtProbe_RowFamily
import Definitions.Def_RH_BrandtProbe_DualRow
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTendsto
import Definitions.Def_RH_WeilWindow_VonMangoldt
import Definitions.Def_RH_WeilWindow_EtaCoeff
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Definitions.Def_RH_BrandtTower_NegPlane
import Definitions.Def_RH_BrandtTower_GramForm
import Theorems.Thm_RH_LocalWeil_T_pow_one
import Theorems.Thm_RH_LocalWeil_T_pow_zero
import Theorems.Thm_RH_LocalWeil_T_rec_nat
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from LocalWeil.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace LocalWeil
open BrandtTower WeilWindow BrandtProbe CMStrip

variable {p : ℕ} (B : BrandtTower p)

/-! ### 0. Small inner-product lemmas -/

/-! ### 1. Pole-paid positivity -/

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

section Hecke
variable {ℓ : ℕ}

private lemma commute_T_T_pow (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (k : ℕ) :
    Commute (B.T ℓ) (B.T (ℓ ^ k)) := by
  have key : ∀ k, Commute (B.T ℓ) (B.T (ℓ ^ k)) ∧ Commute (B.T ℓ) (B.T (ℓ ^ (k + 1))) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [T_pow_zero]; exact Commute.one_right _, by rw [T_pow_one]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [T_rec_nat B hℓ hℓp k]
      exact ((Commute.refl _).mul_right ih.2).sub_right (ih.1.smul_right _)
  exact (key k).1

/-- All the `T(ℓ^j)` commute with each other. -/
lemma _root_.P2MW.S_RH_LocalWeil_commute_T_pow_T_pow.solution (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j k : ℕ) :
    Commute (B.T (ℓ ^ j)) (B.T (ℓ ^ k)) := by
  have key : ∀ j, Commute (B.T (ℓ ^ j)) (B.T (ℓ ^ k)) ∧ Commute (B.T (ℓ ^ (j + 1))) (B.T (ℓ ^ k)) := by
    intro j
    induction j with
    | zero => exact ⟨by rw [T_pow_zero]; exact Commute.one_left _, by rw [T_pow_one]; exact commute_T_T_pow B hℓ hℓp k⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      rw [T_rec_nat B hℓ hℓp j]
      exact ((commute_T_T_pow B hℓ hℓp k).mul_left ih.2).sub_left (ih.1.smul_left _)
  exact (key j).1

end Hecke

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-! ### 4. Positivity of the orbit Gram matrix -/

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
