-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.theta4_eq_packet_at_cusp
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_theta4_eq_packet_at_cusp
import Definitions.Def_RH_Hardy
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- `θ₄(δ) = Σ e^{−πn²(i + δ)}`: the packet's full theta series at `i + δ`, in Mathlib's variables. -/
@[blueprint "thm:rh-hardy-theta4-eq-packet-at-cusp"]
theorem theta4_eq_packet_at_cusp (δ : ℝ) : theta4 δ = jacobiTheta₂ 0 (I * δ - 1) := by p2m_exact_reverting @P2MW.S_RH_Hardy_theta4_eq_packet_at_cusp.solution

end

end RH.Hardy
