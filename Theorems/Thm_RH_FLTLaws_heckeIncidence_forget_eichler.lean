-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.heckeIncidence_forget_eichler
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_heckeIncidence_forget_eichler
import Definitions.Def_RH_CosetConditions
import Definitions.Def_QuaternionAlgebra_ClassSetHecke
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Finite.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Sets
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Rat.Defs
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
import Mathlib.SetTheory.Cardinal.Finite

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}
variable {a b : ℚ}

/-- **The Hecke law for the forgetful map of FLT's class sets, at `ℓ ∤ N`.** For an Eichler order `Λ' ≤ R` with
`N R ⊆ Λ'`, the level-`R` Hecke count (`primeHeckeSet R ℓ`) from `x` to `y` is the sum of the level-`Λ'` counts
(`primeHeckeSet Λ' ℓ`) to the classes above `y`. -/
@[blueprint "thm:rh-fltlaws-heckeincidence-forget-eichler"]
theorem heckeIncidence_forget_eichler (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg' : Λ'.FG) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (hone' : (1 : ℍ[ℚ, a, b]) ∈ Λ')
    (hmul' : ∀ x ∈ Λ', ∀ y ∈ Λ', x * y ∈ Λ') (hmulR : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R)
    (N ℓ : ℕ) (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal)
    (x : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (y : ClassSet (finiteIdeleStabilizer R))
    [Fintype (ClassSet (finiteIdeleStabilizer Λ'))] [DecidableEq (ClassSet (finiteIdeleStabilizer R))]
    [∀ y', Finite (HeckeIncidence (finiteIdeleStabilizer Λ') (primeHeckeSet Λ' ℓ) x y')] :
    Nat.card (HeckeIncidence (finiteIdeleStabilizer R) (primeHeckeSet R ℓ) x y) =
      ∑ y' : {y' : ClassSet (finiteIdeleStabilizer Λ') //
          ClassSet.map (stabilizer_le Λ' R hle hfg hspan' hone' hmulR) y' = y},
        Nat.card (HeckeIncidence (finiteIdeleStabilizer Λ') (primeHeckeSet Λ' ℓ) x y'.1) := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_heckeIncidence_forget_eichler.solution

end

end RH.FLTLaws
