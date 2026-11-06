-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenEps.lean@a3f53b2a (whole file; commit a3f53b2a, the dilation comparison is a knife edge) :: RH.Plans.Hammer.WidenEps.kernel_ineq_eventually_eps
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenEps.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenEps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenEps_kernel_ineq_eventually_eps
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Hammer.WidenEps

section
open RH.Thesis RH.Thesis.GoldenNotEventually

/-- For `λ ≥ 1` and `0 < ε ≤ 1` there is `τ₁` such that for all `τ ≥ τ₁`, `(1 - ε) * (archKernel τ - 2 * primeCos 1 x τ) ≤ archKernel (τ / λ) - 2 * primeCos λ y τ`. Proof path: widen_core dilation route (obstruction analysis) — the no-go is an eps=0 knife edge: for eps>0 the stretched kernel eventually dominates (1-eps)*original at large tau -/
@[blueprint "thm:rh-hammer-wideneps-kernel-ineq-eventually-eps"]
theorem kernel_ineq_eventually_eps {lam x y ε : ℝ} (hl : 1 ≤ lam) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ →
      (1 - ε) * (archKernel τ - 2 * primeCos 1 x τ) ≤ archKernel (τ / lam) - 2 * primeCos lam y τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenEps_kernel_ineq_eventually_eps.solution

end

end RH.Hammer.WidenEps
