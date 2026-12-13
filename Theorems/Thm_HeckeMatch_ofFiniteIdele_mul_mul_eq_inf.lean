-- GENERATED statement from intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean@221d40752 (lines 1-724, 726-869; commit 221d40752, plans 2026-11-07/weil positivity: HeckeMatch) :: HeckeMatch.ofFiniteIdele_mul_mul_eq_inf
-- (intake copy intake/raw/plans_2026-11-07/weil_positivity/HeckeMatch.lean; laid out at the pin as module Plans.Nov07.HeckeMatch = config preamble + lines 1-724, 726-869 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit64 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_HeckeMatch_ofFiniteIdele_mul_mul_eq_inf
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_QuaternionAlgebra_Order
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic
import Vendor.FLT.Definitions.Def_ModularCurve_ClassicalModularPolynomials

namespace HeckeMatch

section
open scoped Quaternion TensorProduct NumberField Pointwise
open QuaternionAlgebra CerednikDrinfeld ModularCurve AlgebraicCurve
open P2MW.S_CerednikDrinfeld_forall_exists_natCard_eq_image_setOf_comp_eq_star_smul_ofFiniteIdele_mul_of_mem_primeHeckeSet.Ws3.StepDictBody (mul_mem_finiteAdeleBox mem_ofFiniteIdele_iff' mem_finiteAdeleBox_of_mem_finiteIdeleStabilizer)
variable {a b : ℚ}

/-- (L5) For `ℓ ∤ N` and `h` in the `ℓ`-Hecke set of `R`: `L(x h m) = L(x h) ⊓ L(x m)`. -/
@[blueprint "thm:heckematch-offiniteidele-mul-mul-eq-inf"]
theorem ofFiniteIdele_mul_mul_eq_inf (Λ₁ : Submodule ℤ ℍ[ℚ, a, b]) (hΛ₁ : IsOrder Λ₁) (N : ℕ)
    (m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)
    (hm₁ : ((m : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (hmN : ((N : ℕ) : ℚ) • ((m⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ Submodule.finiteAdeleBox Λ₁)
    (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : R = Λ₁ ⊓ Submodule.conjByFiniteIdele Λ₁ m)
    (ℓ : ℕ) (hcop : Nat.Coprime ℓ N) :
    ∀ x : (ℍ[ℚ, a, b] ⊗[ℚ] IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ, ∀ h ∈ primeHeckeSet R ℓ,
      Submodule.ofFiniteIdele Λ₁ (x * h * m) =
        Submodule.ofFiniteIdele Λ₁ (x * h) ⊓ Submodule.ofFiniteIdele Λ₁ (x * m) := by p2m_exact_reverting @P2MW.S_HeckeMatch_ofFiniteIdele_mul_mul_eq_inf.solution

end

end HeckeMatch
