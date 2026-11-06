-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.edge_sigma_eq
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_edge_sigma_eq
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- At `w = iy + ζ` the θ-argument of Φ, moved to the cusp, is `1 − e^{−2i(π/4 − y) + 2ζ}`. -/
@[blueprint "thm:rh-hardy-edge-sigma-eq"]
theorem edge_sigma_eq (y : ℝ) (ζ : ℂ) :
    I * cexp (2 * (I * y + ζ)) + 1 = 1 - cexp (-2 * I * ((π / 4 - y : ℝ) : ℂ) + 2 * ζ) := by p2m_exact_reverting @P2MW.S_RH_Hardy_edge_sigma_eq.solution

end

end RH.Hardy
