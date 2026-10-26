-- GENERATED from new-physics/brandt_bridge/BrandtBridge/LocalWeil.lean @ 406163015 :: BrandtBridge.Bridge.LocalWeil.pen_orbit_eq
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers ['T_sq_eq', 'ip_sum_right', 'pen_orbit_matrix'] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_LocalWeil_pen_orbit_eq.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_BrandtTower_ip_add_right', 'RH_BrandtTower_ip_def', 'RH_BrandtTower_ip_mulVec_left', 'RH_BrandtTower_ip_smul_right', 'RH_BrandtTower_ip_sub_right', 'RH_LocalWeil_T_pow_mul_T_pow', 'RH_LocalWeil_T_pow_one', 'RH_LocalWeil_T_pow_zero', 'RH_LocalWeil_T_rec_nat', 'RH_LocalWeil_commute_T_pow_T_pow'].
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
import Theorems.Thm_RH_BrandtTower_ip_add_right
import Theorems.Thm_RH_BrandtTower_ip_def
import Theorems.Thm_RH_BrandtTower_ip_mulVec_left
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_ip_sub_right
import Theorems.Thm_RH_LocalWeil_T_pow_mul_T_pow
import Theorems.Thm_RH_LocalWeil_T_pow_one
import Theorems.Thm_RH_LocalWeil_T_pow_zero
import Theorems.Thm_RH_LocalWeil_T_rec_nat
import Theorems.Thm_RH_LocalWeil_commute_T_pow_T_pow
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Ring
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

private lemma ip_sum_right {ι : Type*} (s : Finset ι) (u : Fin B.H → ℂ) (w : ι → (Fin B.H → ℂ)) :
    B.ip u (∑ i ∈ s, w i) = ∑ i ∈ s, B.ip u (w i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ip_def]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, ip_add_right, ih]

/-! ### 1. Pole-paid positivity -/

/-! ### 2. The Fricke-odd sector and photon-free vectors -/

/-! ### 3. The Hecke relation at a prime `ℓ ∤ p` -/

section Hecke
variable {ℓ : ℕ}

/-- **`T ℓ² = T(ℓ²) + ℓ`.** -/
private theorem T_sq_eq (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    B.T ℓ * B.T ℓ = B.T (ℓ ^ 2) + (ℓ : ℂ) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) := by
  have := T_rec_nat B hℓ hℓp 0
  rw [T_pow_zero, T_pow_one] at this
  rw [this]; abel

end Hecke

/-! ### 3b. The pencil Gram of a Hecke orbit is a local Weil (Chebyshev) form -/

section Orbit
variable {ℓ : ℕ}

/-- The pencil Gram entry of two Hecke translates as one Eichler pairing against `v`:
`pen ℓ (T(ℓ^j) v) (T(ℓ^k) v) = ⟪v, (3ℓ − T(ℓ²)) T(ℓ^j) T(ℓ^k) v⟫`. -/
private lemma pen_orbit_matrix (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (j k : ℕ) :
    B.pen ℓ (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) =
      B.ip v ((((3 * (ℓ : ℂ)) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) - B.T (ℓ ^ 2)) *
        (B.T (ℓ ^ j) * B.T (ℓ ^ k))) *ᵥ v) := by
  have hmat : (4 * (ℓ : ℂ)) • (B.T (ℓ ^ j) * B.T (ℓ ^ k)) -
      B.T (ℓ ^ j) * (B.T ℓ * (B.T ℓ * B.T (ℓ ^ k))) =
      ((3 * (ℓ : ℂ)) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) - B.T (ℓ ^ 2)) *
        (B.T (ℓ ^ j) * B.T (ℓ ^ k)) := by
    have h2 : B.T ℓ * (B.T ℓ * B.T (ℓ ^ k)) =
        (B.T (ℓ ^ 2) + (ℓ : ℂ) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ)) * B.T (ℓ ^ k) := by
      rw [← mul_assoc, T_sq_eq B hℓ hℓp]
    have hc : B.T (ℓ ^ j) * B.T (ℓ ^ 2) = B.T (ℓ ^ 2) * B.T (ℓ ^ j) :=
      (commute_T_pow_T_pow B hℓ hℓp j 2).eq
    rw [h2, add_mul, smul_mul_assoc, one_mul, mul_add, ← mul_assoc (B.T (ℓ ^ j)) (B.T (ℓ ^ 2)), hc,
      mul_assoc (B.T (ℓ ^ 2)) (B.T (ℓ ^ j)), mul_smul_comm, sub_mul, smul_mul_assoc, one_mul]
    module
  have e1 : B.ip (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) = B.ip v (B.T (ℓ ^ j) *ᵥ (B.T (ℓ ^ k) *ᵥ v)) :=
    ip_mulVec_left B _ _ _
  have e2 : B.ip (B.T ℓ *ᵥ (B.T (ℓ ^ j) *ᵥ v)) (B.T ℓ *ᵥ (B.T (ℓ ^ k) *ᵥ v)) =
      B.ip v (B.T (ℓ ^ j) *ᵥ (B.T ℓ *ᵥ (B.T ℓ *ᵥ (B.T (ℓ ^ k) *ᵥ v)))) := by
    rw [ip_mulVec_left, ip_mulVec_left]
  rw [← hmat]
  simp only [pen, e1, e2, Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ip_sub_right,
    ip_smul_right]

/-- **The pencil Gram of the `ℓ`-power Hecke orbit is an explicit local Weil (Chebyshev) form** in the row
coefficients. The identity is as stated in the work package; checked on paper:
`pen ℓ (T_j v) (T_k v) = ⟪v, [4ℓ T_j T_k − T_j T_ℓ² T_k] v⟫`, `T_ℓ² = T(ℓ²) + ℓ`, so the bracket is
`(3ℓ − T(ℓ²)) T_j T_k`, and `T_j T_k = Σ_{i ≤ min(j,k)} ℓ^i T(ℓ^{j+k−2i})` (`T_pow_mul_T_pow`). The constant `3ℓ` and
the index set `range (min j k + 1)` are correct. -/
theorem _root_.P2MW.S_RH_LocalWeil_pen_orbit_eq.solution (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (j k : ℕ) :
    B.pen ℓ (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i *
        (3 * ℓ * B.ip v (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v) -
          B.ip v (B.T (ℓ ^ 2) *ᵥ (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v))) := by
  rw [pen_orbit_matrix B hℓ hℓp v j k, T_pow_mul_T_pow B hℓ hℓp j k, Finset.mul_sum, Matrix.sum_mulVec,
    ip_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, Matrix.smul_mulVec, ip_smul_right, sub_mul, Matrix.sub_mulVec, ip_sub_right,
    smul_mul_assoc, one_mul, Matrix.smul_mulVec, ip_smul_right, ← Matrix.mulVec_mulVec]

/-! ### 4. Positivity of the orbit Gram matrix -/

/-! ### 5. The named recipe: Fricke-parity Gram (a definition, not a theorem) -/

end Orbit

end LocalWeil

end

end RH
