-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenKernelNoGo.lean@c7492c41 (whole file; commit c7492c41, every stretch fails in kernel form) :: RH.Plans.Hammer.WidenKernelNoGo.widen_step_kernel_fails
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenKernelNoGo.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenKernelNoGo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenKernelNoGo_widen_step_kernel_fails
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

namespace RH.Hammer.WidenKernelNoGo

section
open MeasureTheory RH.Thesis RH.Thesis.GoldenNotEventually

/-- For $n\ge2$ the previous statement fails for the integer step $\lambda=\log(n+1)/\log n$, $y=n+1$: no $\tau_1$ makes the kernel inequality hold for all $\tau\ge\tau_1$. Proof path: widen_core dilation route (refutes a PROOF STRATEGY, not widen_core) — the integer step of widen_core cannot be proved by pointwise kernel domination -/
@[blueprint "thm:rh-hammer-widenkernelnogo-widen-step-kernel-fails"]
theorem widen_step_kernel_fails (n : ℕ) (hn : 2 ≤ n) (x : ℝ) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ →
      (archKernel τ - archKernel (τ / (Real.log ((n : ℝ) + 1) / Real.log n))) / 2
        ≤ primeCos 1 x τ - primeCos (Real.log ((n : ℝ) + 1) / Real.log n) ((n : ℝ) + 1) τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenKernelNoGo_widen_step_kernel_fails.solution

end

end RH.Hammer.WidenKernelNoGo
