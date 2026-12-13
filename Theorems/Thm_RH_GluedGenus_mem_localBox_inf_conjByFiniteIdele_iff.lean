-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: HeckeCosets) :: RH.GluedGenus.mem_localBox_inf_conjByFiniteIdele_iff
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean; laid out at the pin as module Plans.Dec12.HeckeCosets = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_mem_localBox_inf_conjByFiniteIdele_iff
import Definitions.Def_QuaternionAlgebra_Order
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Vendor.FLT.Definitions.Def_Submodule_LocalBox

namespace RH.GluedGenus

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld
open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType

/-- If `φ` identifies the local box of the order `Λ₁` at `v` with the integral matrices and the component of `m` at
`v` is a unit of that box, then `φ` identifies the local box of `Λ₁ ⊓ m Λ₁ m⁻¹` at `v` with the integral matrices too.
On the proof path it is the local frame of the Eichler order `R` at the place over `ℓ` (step 4), which the Hecke
membership criterion and the stabiliser criterion read. -/
@[blueprint "thm:rh-gluedgenus-mem-localbox-inf-conjbyfiniteidele-iff"]
theorem mem_localBox_inf_conjByFiniteIdele_iff {a b : ℚ} (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (v : HeightOneSpectrum (𝓞 ℚ))
    (φ : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ ≃+* Matrix (Fin 2) (Fin 2) (v.adicCompletion ℚ))
    (h₁ : ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ,
      z ∈ Submodule.localBox Λ₁ v ↔ ∀ i j, φ z i j ∈ v.adicCompletionIntegers ℚ)
    (hmv : Units.map (Submodule.finiteAdeleEvalAt ℍ[ℚ, a, b] v).toRingHom.toMonoidHom m ∈
      Submodule.localBoxUnits Λ₁ v) :
    ∀ z : ℍ[ℚ, a, b] ⊗[ℚ] v.adicCompletion ℚ,
      z ∈ Submodule.localBox (Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m) v ↔
        ∀ i j, φ z i j ∈ v.adicCompletionIntegers ℚ := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_mem_localBox_inf_conjByFiniteIdele_iff.solution

end

end RH.GluedGenus
