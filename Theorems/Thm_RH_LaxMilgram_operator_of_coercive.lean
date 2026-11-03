-- GENERATED statement from intake/raw/plans_2026-11-02/lax_milgram/LaxMilgram.lean@8931fbe1 (whole file; commit 8931fbe1, Lax-Milgram on a real Hilbert space) :: RH.Plans.LaxMilgram.operator_of_coercive
-- (intake copy intake/raw/plans_2026-11-02/lax_milgram/LaxMilgram.lean; laid out at the pin as module Plans.Nov02.LaxMilgram = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LaxMilgram_operator_of_coercive
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LaxMilgram

section
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The operator of a coercive form: `⟪T v, w⟫ = B v w`, `T` invertible, with the coercivity margin. -/
@[blueprint "thm:rh-laxmilgram-operator-of-coercive"]
theorem operator_of_coercive {B : V →L[ℝ] V →L[ℝ] ℝ} (coercive : IsCoercive B) :
    ∃ T : V ≃L[ℝ] V, (∀ v w, ⟪T v, w⟫_ℝ = B v w) ∧ ∃ C > 0, ∀ v, C * ‖v‖ ^ 2 ≤ ⟪T v, v⟫_ℝ := by p2m_exact_reverting @P2MW.S_RH_LaxMilgram_operator_of_coercive.solution

end

end RH.LaxMilgram
