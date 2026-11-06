-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.not_eventually_signed
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_not_eventually_signed
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH.Hardy

section
open Complex Filter Topology Real
open scoped FourierTransform

/-- **Hardy's contradiction**: `Ξ` cannot keep one sign on a half-line. If `σ B(ξ) > 0` for all `ξ > T`
(`σ = ±1`), the `2n`-th moments of `B` against `e^{−2πξy}` stay above a fixed `D > 0` for some `n` and all
`0 ≤ y < π/4`, while `Φ^{(2n)}(iy) → 0` at the edge. -/
@[blueprint "thm:rh-hardy-not-eventually-signed"]
theorem not_eventually_signed {σ : ℝ} (hσ : |σ| = 1) {T : ℝ} (hT : 1 ≤ T)
    (hpos : ∀ ξ, T < ξ → 0 < σ * Bx ξ) : False := by p2m_exact_reverting @P2MW.S_RH_Hardy_not_eventually_signed.solution

end

end RH.Hardy
