-- GENERATED from new-physics/brandt_bridge/BrandtBridge/KreinLanger.lean @ 406163015 :: BrandtBridge.Bridge.KreinLanger.T_comm_prime
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['T_comm_self_pow'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_KreinLanger_T_comm_prime.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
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
import Definitions.Def_RH_KreinLanger_Ham
import Definitions.Def_RH_KreinLanger_Kernel
import Definitions.Def_RH_KreinLanger_Realisation
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Semiconj.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- ---- from KreinLanger.lean
namespace RH

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace KreinLanger
open BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The Hamiltonian -/

/-! ### 3. W -/

/-! ### 2a. Hecke commutation -/

private lemma T_comm_self_pow (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (k : ℕ) :
    Commute (B.T ℓ) (B.T (ℓ ^ k)) ∧ Commute (B.T ℓ) (B.T (ℓ ^ (k + 1))) := by
  induction k with
  | zero => exact ⟨by simp [B.T_one], by simp⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [B.T_rec ℓ k hℓ hℓp]
    exact ((Commute.refl _).mul_right ih.2).sub_right (ih.1.smul_right _)

/-- **`T ℓ` commutes with every `T n`, `n > 0`**, for a prime `ℓ` prime to the level. (`T 0` is unconstrained by the
structure fields, so `n = 0` is excluded.) -/
theorem _root_.P2MW.S_RH_KreinLanger_T_comm_prime.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    ∀ n : ℕ, 0 < n → Commute (B.T ℓ) (B.T n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow q k hq hk =>
    intro _
    by_cases hqℓ : q = ℓ
    · subst hqℓ; exact (T_comm_self_pow B q hq hℓp k).1
    · have hc : Nat.Coprime ℓ (q ^ k) := ((Nat.coprime_primes hℓ hq).2 (Ne.symm hqℓ)).pow_right k
      have h1 := B.T_mul ℓ (q ^ k) hc
      have h2 := B.T_mul (q ^ k) ℓ hc.symm
      rw [mul_comm] at h2
      unfold Commute SemiconjBy
      rw [← h1, ← h2]
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; simp [B.T_one]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [B.T_mul a b hab]
    exact (iha (by omega)).mul_right (ihb (by omega))

/-! ### 2b. The flow -/

/-! ### 2c. The flow on the Brandt module -/

/-! ### 4. Kernels of isometric orbits -/

/-! ### 5. Realisations -/

/-! ### 6. The Brandt flow as a realisation datum -/

end KreinLanger
end
end RH
