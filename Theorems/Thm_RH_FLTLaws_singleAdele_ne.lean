-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean@8d421c36 (whole file; commit 8d421c36, FLT's Hecke incidence under the forgetful map ClassSet U' -> ClassSet U at l not dividing the level: the coset conditions hsub, hsep, hsurj and heckeIncidence_forget_eichler) :: RH.FLTLaws.singleAdele_ne
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/CosetConditions.lean; laid out at the pin as module Plans.Nov06.CosetConditions = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_singleAdele_ne
import Definitions.Def_RH_CosetConditions
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

namespace RH.FLTLaws

section
open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule
variable {a b : ℚ}

open Classical in
@[blueprint "thm:rh-fltlaws-singleadele-ne"]
theorem singleAdele_ne {v w : HeightOneSpectrum (𝓞 ℚ)} (hw : w ≠ v) (c : v.adicCompletion ℚ) :
    singleAdele v c w = 0 := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_singleAdele_ne.solution

end

end RH.FLTLaws
