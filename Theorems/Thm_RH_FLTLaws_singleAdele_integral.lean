-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.singleAdele_integral
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_singleAdele_integral
import Definitions.Def_RH_CosetConditions
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Valuation.ValuationSubring

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

@[blueprint "thm:rh-fltlaws-singleadele-integral"]
theorem singleAdele_integral {v : HeightOneSpectrum (𝓞 ℚ)} {c : v.adicCompletion ℚ}
    (hc : c ∈ v.adicCompletionIntegers ℚ) (w : HeightOneSpectrum (𝓞 ℚ)) :
    singleAdele v c w ∈ w.adicCompletionIntegers ℚ := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_singleAdele_integral.solution

end

end RH.FLTLaws
