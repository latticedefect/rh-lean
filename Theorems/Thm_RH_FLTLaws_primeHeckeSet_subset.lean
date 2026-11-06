-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.primeHeckeSet_subset
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_primeHeckeSet_subset
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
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
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Notation
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Defs
import Mathlib.RingTheory.TensorProduct.Basic

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

/-- **hsub: the Hecke set of the Eichler order lies in that of the maximal order** at `ℓ ∤ N`. `Λ' ≤ R`, `N R ⊆ Λ'`,
and no place divides both `ℓ` and `N`. -/
@[blueprint "thm:rh-fltlaws-primeheckeset-subset"]
theorem primeHeckeSet_subset (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg' : Λ'.FG) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (N ℓ : ℕ) (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal) :
    primeHeckeSet Λ' ℓ ⊆ primeHeckeSet R ℓ := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_primeHeckeSet_subset.solution

end

end RH.FLTLaws
