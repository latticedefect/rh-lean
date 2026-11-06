-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.theta4_tendsto_zero
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_theta4_tendsto_zero
import Definitions.Def_RH_Hardy
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Defs
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- **Hardy's engine: `θ₄(δ) → 0` as `δ → 0⁺`.** -/
@[blueprint "thm:rh-hardy-theta4-tendsto-zero"]
theorem theta4_tendsto_zero : Tendsto theta4 (𝓝[>] 0) (𝓝 0) := by p2m_exact_reverting @P2MW.S_RH_Hardy_theta4_tendsto_zero.solution

end

end RH.Hardy
