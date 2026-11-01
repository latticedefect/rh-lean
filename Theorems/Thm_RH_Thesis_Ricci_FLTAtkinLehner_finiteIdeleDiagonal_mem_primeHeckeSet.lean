-- GENERATED statement from intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean@6299256 (namespace RH.Thesis.Ricci.FLTAtkinLehner; lines 914-1668, Part II; its copies of the FLT files and of CMOrders.lean left out) :: RH.Thesis.Ricci.FLTAtkinLehner.finiteIdeleDiagonal_mem_primeHeckeSet
-- (intake copy intake/raw/plans_2026-10-31/ricci/FLTAtkinLehner.lean; laid out at the pin as module Plans.Oct31.FLTAtkinLehner = config preamble + lines 914-1668 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Thesis_Ricci_FLTAtkinLehner_finiteIdeleDiagonal_mem_primeHeckeSet
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_QuaternionAlgebra_Order
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic

namespace RH.Thesis.Ricci.FLTAtkinLehner

section
open scoped Quaternion
open _root_.QuaternionAlgebra
open scoped TensorProduct
open IsDedekindDomain NumberField
variable {a b : ℚ}

/-- **The diagonal copy of a unit `u ∈ Bˣ` lies in FLT's `primeHeckeSet Λ p`** as soon as the four box conditions
hold in `B`:  `u ∈ Λ`, `p u⁻¹ ∈ Λ`, `u⁻¹ ∉ Λ`, `p⁻¹ u ∉ Λ`  (they transfer from `B` to the adelic box by
`tmul_one_mem_finiteAdeleBox_iff`). -/
@[blueprint "thm:thesis-ricci-fltatkinlehner-finiteidelediagonal-mem-primeheckeset"]
theorem finiteIdeleDiagonal_mem_primeHeckeSet {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hΛ : IsOrder Λ) (p : ℕ)
    (u : (ℍ[ℚ, a, b])ˣ) (h1 : (u : ℍ[ℚ, a, b]) ∈ Λ) (h2 : (p : ℚ) • ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ∈ Λ)
    (h3 : ((u⁻¹ : (ℍ[ℚ, a, b])ˣ) : ℍ[ℚ, a, b]) ∉ Λ) (h4 : (p : ℚ)⁻¹ • (u : ℍ[ℚ, a, b]) ∉ Λ) :
    Submodule.finiteIdeleDiagonal ℍ[ℚ, a, b] u ∈ primeHeckeSet Λ p := by p2m_exact_reverting @P2MW.S_RH_Thesis_Ricci_FLTAtkinLehner_finiteIdeleDiagonal_mem_primeHeckeSet.solution

end

end RH.Thesis.Ricci.FLTAtkinLehner
