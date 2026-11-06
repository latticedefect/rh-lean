-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.sigma_sector
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_sigma_sector
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real

/-- **The cusp sector near the edge**: for `ε ≤ 1/40` and `‖η‖ ≤ ε/4`, `σ = 1 − e^{−2iε + η}` has
`ε ≤ Im σ ≤ 3ε`, `Im σ ≤ 2/25` and `‖σ‖ ≤ 2 Im σ`. -/
@[blueprint "thm:rh-hardy-sigma-sector"]
theorem sigma_sector {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 40) {η : ℂ} (hη : ‖η‖ ≤ ε / 4) :
    ε ≤ (1 - cexp (-2 * I * ε + η)).im ∧ (1 - cexp (-2 * I * ε + η)).im ≤ 3 * ε ∧
      (1 - cexp (-2 * I * ε + η)).im ≤ 2 / 25 ∧
      ‖1 - cexp (-2 * I * ε + η)‖ ≤ 2 * (1 - cexp (-2 * I * ε + η)).im := by p2m_exact_reverting @P2MW.S_RH_Hardy_sigma_sector.solution

end

end RH.Hardy
