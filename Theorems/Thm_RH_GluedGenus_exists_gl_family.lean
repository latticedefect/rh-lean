-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: HeckeCosets) :: RH.GluedGenus.exists_gl_family
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean; laid out at the pin as module Plans.Dec12.HeckeCosets = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_gl_family
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.GluedGenus

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType
variable {K : Type*} [Field K]

/-- For `L ≠ 0` with `L⁻¹ ∉ O`, and `d⁻¹ ∈ O` for `0 < d < ℓ`, there are `ℓ + 1` matrices `G i`, each
`k₁ · diag(1, L) · k₂` with `k₁, k₂` integral with integral inverses, such that `(G i)⁻¹ G j` is not integral for
`i < j`. On the proof path these are the local components at `ℓ` of the `ℓ + 1` Hecke representatives (step 5), and
the non-integrality is what separates their cosets (step 8). -/
@[blueprint "thm:rh-gluedgenus-exists-gl-family"]
theorem exists_gl_family [CharZero K] (O : ValuationSubring K) (ℓ : ℕ) (L : K) (hL0 : L ≠ 0) (hLi : L⁻¹ ∉ O)
    (hd : ∀ d : ℕ, 0 < d → d < ℓ → ((d : K))⁻¹ ∈ O) :
    ∃ G : Fin (ℓ + 1) → GL (Fin 2) K,
      (∀ i, ∃ k₁ k₂ : GL (Fin 2) K,
        (∀ p q, (k₁ : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (∀ p q, ((k₁⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (∀ p q, (k₂ : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (∀ p q, ((k₂⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) p q ∈ O) ∧
        (G i : Matrix (Fin 2) (Fin 2) K) =
          (k₁ : Matrix (Fin 2) (Fin 2) K) * Matrix.diagonal ![(1 : K), L] * (k₂ : Matrix (Fin 2) (Fin 2) K)) ∧
      ∀ i j : Fin (ℓ + 1), (i : ℕ) < j →
        ¬ ∀ p q, (((G i)⁻¹ * G j : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) p q ∈ O := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_gl_family.solution

end

end RH.GluedGenus
