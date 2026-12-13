-- GENERATED statement from intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean@d21f353fc (whole file; commit d21f353fc, plans 2026-12-12/glued genus: HeckeCosets) :: RH.GluedGenus.exists_primeHeckeSet_injective_cosets
-- (intake copy intake/raw/plans_2026-12-12/glued_genus/HeckeCosets.lean; laid out at the pin as module Plans.Dec12.HeckeCosets = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_GluedGenus_exists_primeHeckeSet_injective_cosets
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Quotient
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.Logic.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic
import Vendor.FLT.Definitions.Def_QuaternionAlgebra_EichlerOrder

namespace RH.GluedGenus

section
open scoped TensorProduct Quaternion
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld

open P2MW.S_QuaternionAlgebra_IsMaximalOrder_localBoxUnits_and_exists_eq_mul_diagonal_mul_of_relIndex_inf_conjByFiniteIdele_eq.LocalType in
/-- **The `ℓ + 1` cosets.** For `ℓ ≠ q'` prime, `ℓ ∤ N`, the `ℓ`-Hecke set of the Eichler order `R = Λ₁ ⊓ m Λ₁ m⁻¹` has `ℓ + 1` elements in pairwise distinct left cosets of `R̂^×`. On the proof path it is the record's open input (L4) of the match of the Brandt matrix at `ℓ` with the supersingular Hecke correspondence, which `hecke_eq_heckeAt_brandtGenus_of_geom` applies to `brandtGenus`. -/
@[blueprint "thm:rh-gluedgenus-exists-primeheckeset-injective-cosets"]
theorem exists_primeHeckeSet_injective_cosets {a b : ℚ} (q' : ℕ) [Fact q'.Prime]
    (hdef : IsDefiniteRamifiedExactlyAt a b q')
    (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsMaximalOrder Λ₁) (N : ℕ) [NeZero N]
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
      (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓq' : ℓ ≠ q') (hℓN : ¬ ℓ ∣ N) :
    ∃ s : Fin (ℓ + 1) → (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
      (∀ i, s i ∈ primeHeckeSet R ℓ) ∧ Function.Injective (fun i => (s i :
        (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ Submodule.finiteIdeleStabilizer R)) := by p2m_exact_reverting @P2MW.S_RH_GluedGenus_exists_primeHeckeSet_injective_cosets.solution

end

end RH.GluedGenus
