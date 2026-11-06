-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.rat_smul_eq_one_tmul_mul
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_rat_smul_eq_one_tmul_mul
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Defs
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic
import Vendor.FLT.Definitions.Def_Submodule_LocalBox

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

/-- A rational scalar on `D ⊗ K_v` is multiplication by `1 ⊗ q`. -/
@[blueprint "thm:rh-fltlaws-rat-smul-eq-one-tmul-mul"]
theorem rat_smul_eq_one_tmul_mul {D : Type*} [Ring D] [Algebra ℚ D] {v : HeightOneSpectrum (𝓞 ℚ)} (q : ℚ)
    (w : D ⊗[ℚ] v.adicCompletion ℚ) : q • w = ((1 : D) ⊗ₜ[ℚ] (q : v.adicCompletion ℚ)) * w := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_rat_smul_eq_one_tmul_mul.solution

end

end RH.FLTLaws
