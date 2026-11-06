-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.norm_theta_tail_le
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_norm_theta_tail_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- The transformed series is bounded by its value at `δ = 1`, for `δ ≤ 1`. -/
@[blueprint "thm:rh-hardy-norm-theta-tail-le"]
lemma norm_theta_tail_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖jacobiTheta₂ (-I / (2 * δ)) (I / δ)‖ ≤ ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖ := by p2m_exact_reverting @P2MW.S_RH_Hardy_norm_theta_tail_le.solution

end

end RH.Hardy
