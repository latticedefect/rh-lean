-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenKernelNoGo.lean@c7492c41 (whole file; commit c7492c41, every stretch fails in kernel form) :: RH.Plans.Hammer.WidenKernelNoGo.kernel_ineq_not_eventually_lam
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenKernelNoGo.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenKernelNoGo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenKernelNoGo_kernel_ineq_not_eventually_lam
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.WidenKernelNoGo

section
open MeasureTheory RH.Thesis RH.Thesis.GoldenNotEventually

/-- For $\lambda>1$ and $y\ge2$ there is no $\tau_1$ with $\tfrac12(k(\tau)-k(\tau/\lambda))\le P_{1,x}(\tau)-P_{\lambda,y}(\tau)$ for all $\tau\ge\tau_1$. Proof path: widen_core dilation route (refutes a PROOF STRATEGY, not widen_core) — golden no-go for ANY stretch lam>1 and y>=2: pointwise kernel domination of the stretched step fails eventually -/
@[blueprint "thm:rh-hammer-widenkernelnogo-kernel-ineq-not-eventually-lam"]
theorem kernel_ineq_not_eventually_lam {lam x y : ℝ} (hl : 1 < lam) (hy : 2 ≤ y) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ → (archKernel τ - archKernel (τ / lam)) / 2
      ≤ primeCos 1 x τ - primeCos lam y τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenKernelNoGo_kernel_ineq_not_eventually_lam.solution

end

end RH.Hammer.WidenKernelNoGo
