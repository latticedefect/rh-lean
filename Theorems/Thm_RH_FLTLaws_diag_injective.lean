-- GENERATED statement from intake/raw/plans_2026-11-06/flt_laws/ClassWeight.lean@8d421c36 (whole file; commit 8d421c36, FLT's classWeight is |Gamma cap xUx^-1|/2 (classWeight_eq)) :: RH.FLTLaws.diag_injective
-- (intake copy intake/raw/plans_2026-11-06/flt_laws/ClassWeight.lean; laid out at the pin as module Plans.Nov06.ClassWeight = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit33 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_FLTLaws_diag_injective
import Definitions.Def_Submodule_FiniteAdeleBox
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Units.Defs
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.FunLike.Basic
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

@[blueprint "thm:rh-fltlaws-diag-injective"]
theorem diag_injective : Function.Injective (finiteIdeleDiagonal ℍ[ℚ, a, b]) := by p2m_exact_reverting @P2MW.S_RH_FLTLaws_diag_injective.solution

end

end RH.FLTLaws
