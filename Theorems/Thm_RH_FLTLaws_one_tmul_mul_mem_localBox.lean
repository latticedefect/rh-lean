-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.one_tmul_mul_mem_localBox
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_one_tmul_mul_mem_localBox
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring
import Vendor.FLT.Definitions.Def_Submodule_LocalBox

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

/-- The local box is stable under multiplication by `1 ⊗ c`, `c` integral at `v`. -/
@[blueprint "thm:rh-fltlaws-one-tmul-mul-mem-localbox"]
theorem one_tmul_mul_mem_localBox {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D}
    {v : HeightOneSpectrum (𝓞 ℚ)} {c : v.adicCompletion ℚ}
    (hc : c ∈ v.adicCompletionIntegers ℚ) {x : D ⊗[ℚ] v.adicCompletion ℚ} (hx : x ∈ localBox Λ v) :
    ((1 : D) ⊗ₜ[ℚ] c) * x ∈ localBox Λ v := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_one_tmul_mul_mem_localBox.solution

end

end RH.FLTLaws
