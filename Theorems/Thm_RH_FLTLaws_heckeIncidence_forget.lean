-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.heckeIncidence_forget
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_heckeIncidence_forget
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Quotient
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Set.Defs
import Mathlib.GroupTheory.Coset.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.Defs.PartialOrder
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}
variable {a b : ℚ}

/-- **Hecke compatibility of the forgetful map `ClassSet U' → ClassSet U`** (double-coset counting, no data).
Hecke set `S'` at level `U'`, `S` at level `U`. If `S' ⊆ S`, distinct `U'`-cosets of `S'` stay distinct modulo `U`
(`hsep`), and every `U`-coset of `S` meets `S'` (`hsurj`), then the level-`U` Hecke count from `x` to `y` is the sum of
the level-`U'` counts from `x` to the classes above `y`. -/
@[blueprint "thm:rh-fltlaws-heckeincidence-forget"]
theorem heckeIncidence_forget (U' U : Subgroup ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (hUU : U' ≤ U) (S' S : Set ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (hsub : S' ⊆ S)
    (hsep : ∀ h ∈ S', ∀ h' ∈ S', (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U) = h' → (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U') = h')
    (hsurj : ∀ h ∈ S, ∃ h' ∈ S', (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U) = h')
    (x : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (y : ClassSet U) [Fintype (ClassSet U')] [DecidableEq (ClassSet U)]
    [∀ y', Finite (HeckeIncidence U' S' x y')] :
    Nat.card (HeckeIncidence U S x y) =
      ∑ y' : {y' : ClassSet U' // ClassSet.map hUU y' = y}, Nat.card (HeckeIncidence U' S' x y'.1) := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_heckeIncidence_forget.solution

end

end RH.FLTLaws
