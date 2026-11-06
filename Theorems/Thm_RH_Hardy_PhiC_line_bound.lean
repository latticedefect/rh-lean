-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.PhiC_line_bound
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_PhiC_line_bound
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Fourier.Notation
import Mathlib.Analysis.Normed.Group.Defs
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
open scoped FourierTransform

/-- Φ on a horizontal line inside the strip is dominated by `K · 2/(1+u²)`. -/
@[blueprint "thm:rh-hardy-phic-line-bound"]
theorem PhiC_line_bound {y₁ : ℝ} (hy0 : 0 ≤ y₁) (hy1 : y₁ < π / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u t : ℝ, |t| ≤ y₁ → ‖PhiC (u + t * I)‖ ≤ K * (2 * (1 + u ^ 2)⁻¹) := by p2m_exact_reverting @P2MW.S_RH_Hardy_PhiC_line_bound.solution

end

end RH.Hardy
