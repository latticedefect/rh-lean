-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/ClassWeight.lean@8d421c36 (whole file; commit 8d421c36, FLT's classWeight is |Gamma cap xUx^-1|/2 (classWeight_eq)) :: RH.FLTLaws.box_mul_mem
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/ClassWeight.lean; laid out at the pin as module Plans.Nov06.ClassWeight = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_box_mul_mem
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.TensorProduct.Basic

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

@[blueprint "thm:rh-fltlaws-box-mul-mem"]
theorem box_mul_mem {Λ : Submodule ℤ ℍ[ℚ, a, b]} (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) {p q : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)}
    (hp : p ∈ finiteAdeleBox Λ) (hq : q ∈ finiteAdeleBox Λ) : p * q ∈ finiteAdeleBox Λ := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_box_mul_mem.solution

end

end RH.FLTLaws
