-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.norm_theta4_le
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_norm_theta4_le
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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

/-- **The flip bound for complex `τ`** (Hardy step 1, disc form): with `Y = Im(−1/τ) ≥ 1`,
`‖θ₂(½, τ)‖ ≤ ‖τ‖^{−½} e^{−πY/4} C`, `C = Σ_n ‖θ-term at (−i/2, i)‖`. -/
@[blueprint "thm:rh-hardy-norm-theta4-le"]
theorem norm_theta4_le {τ : ℂ} (hτ : 0 < τ.im) (hY : 1 ≤ (-1 / τ).im) :
    ‖jacobiTheta₂ (1 / 2) τ‖ ≤ ‖τ‖ ^ (-(1 / 2 : ℝ)) * Real.exp (-(π / 4) * (-1 / τ).im) *
      ∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖ := by p2m_exact_reverting @P2MW.S_RH_Hardy_norm_theta4_le.solution

end

end RH.Hardy
