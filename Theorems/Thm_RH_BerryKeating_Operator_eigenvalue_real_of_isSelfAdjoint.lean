-- GENERATED statement from intake/raw/plans_2026-11-02/berrykeating/BKOperator.lean@24718412 (whole file; commit 24718412, a self-adjoint operator with the Berry-Keating property gives RH) :: RH.Plans.BerryKeating.Operator.eigenvalue_real_of_isSelfAdjoint
-- (intake copy intake/raw/plans_2026-11-02/berrykeating/BKOperator.lean; laid out at the pin as module Plans.Nov02.BKOperator = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_BerryKeating_Operator_eigenvalue_real_of_isSelfAdjoint
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy

namespace RH.BerryKeating.Operator

section
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- An eigenvalue of an unbounded self-adjoint operator is real. -/
@[blueprint "thm:rh-berrykeating-operator-eigenvalue-real-of-isselfadjoint"]
theorem eigenvalue_real_of_isSelfAdjoint {A : E →ₗ.[ℂ] E} (hA : IsSelfAdjoint A)
    {μ : ℂ} (v : A.domain) (hv : (v : E) ≠ 0) (hAv : A v = μ • (v : E)) : μ.im = 0 := by p2m_exact_reverting @P2MW.S_RH_BerryKeating_Operator_eigenvalue_real_of_isSelfAdjoint.solution

end

end RH.BerryKeating.Operator
