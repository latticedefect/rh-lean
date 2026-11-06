-- GENERATED statement from intake/raw/plans_2026-11-05/hardy/Hardy.lean@49c7f89e (whole file; commit 49c7f89e, Hardy's theorem: infinitely many zeros of zeta on the critical line) :: RH.Plans.Hardy.norm_PhiC_near_edge
-- (intake copy intake/raw/plans_2026-11-05/hardy/Hardy.lean; laid out at the pin as module Plans.Nov05.Hardy = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit32 (Stage 2 spans; namespaces `RH.Plans.Hardy` -> `RH.Hardy`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hardy_norm_PhiC_near_edge
import Definitions.Def_RH_Hardy
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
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

/-- **Φ is exponentially small near its edge point `iπ/4`**: within `ε/8` of `i(π/4 − ε)`,
`‖Φ(w)‖ ≤ 4e C₀ (2/ε)³ e^{−π/(150ε)}` (and `w` is inside Φ's strip). -/
@[blueprint "thm:rh-hardy-norm-phic-near-edge"]
theorem norm_PhiC_near_edge {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 40) {w : ℂ}
    (hw : ‖w - I * ((π / 4 - ε : ℝ) : ℂ)‖ ≤ ε / 8) :
    0 < (I * cexp (2 * w)).im ∧
      ‖PhiC w‖ ≤ 4 * Real.exp 1 * (∑' n : ℤ, ‖jacobiTheta₂_term n (-I / 2) I‖) * (2 / ε) ^ 3 *
        Real.exp (-(π / 150) * (1 / ε)) := by p2m_exact_reverting @P2MW.S_RH_Hardy_norm_PhiC_near_edge.solution

end

end RH.Hardy
