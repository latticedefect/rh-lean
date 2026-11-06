-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.theta_shift_half
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_theta_shift_half
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- **The packet's series at the cusp point `i` is the alternating series**: `θ₂(0, τ − 1) = θ₂(½, τ)`,
since `e^{−πin²} = (−1)ⁿ = e^{πin}`. With `τ = iδ`: `Σ e^{−πn²(i + δ)} = θ₄(δ)`. -/
@[blueprint "thm:rh-hardy-theta-shift-half"]
theorem theta_shift_half (τ : ℂ) : jacobiTheta₂ 0 (τ - 1) = jacobiTheta₂ (1 / 2) τ := by p2m_exact_reverting @P2MW.S_RH_Hardy_theta_shift_half.solution

end

end RH.Hardy
