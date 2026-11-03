-- GENERATED statement from intake/raw/plans_2026-11-02/lax_milgram/LaxMilgram.lean@8931fbe1 (whole file; commit 8931fbe1, Lax-Milgram on a real Hilbert space) :: RH.Plans.LaxMilgram.norm_realisation_of_coercive
-- (intake copy intake/raw/plans_2026-11-02/lax_milgram/LaxMilgram.lean; laid out at the pin as module Plans.Nov02.LaxMilgram = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit30 (Stage 2 spans; namespaces `RH.Plans.BerryKeating` -> `RH.BerryKeating`, `RH.Plans.LaxMilgram` -> `RH.LaxMilgram`, `RH.Plans.LPMargin` -> `RH.LPMargin`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LaxMilgram_norm_realisation_of_coercive
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.LaxMilgram

section
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

omit [CompleteSpace V] in
/-- A coercive form is a squared norm: `C‖v‖² ≤ B v v`, and `B v v = 0` only at `v = 0`. -/
@[blueprint "thm:rh-laxmilgram-norm-realisation-of-coercive"]
theorem norm_realisation_of_coercive {B : V →L[ℝ] V →L[ℝ] ℝ} (coercive : IsCoercive B) :
    ∃ C > 0, (∀ v, C * ‖v‖ ^ 2 ≤ B v v) ∧ ∀ v, B v v = 0 ↔ v = 0 := by p2m_exact_reverting @P2MW.S_RH_LaxMilgram_norm_realisation_of_coercive.solution

end

end RH.LaxMilgram
