-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenEps.lean@a3f53b2a (whole file; commit a3f53b2a, the dilation comparison is a knife edge) :: RH.Plans.Hammer.WidenEps.kernel_ineq_fails_at_zero
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenEps.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenEps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenEps_kernel_ineq_fails_at_zero
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.Hammer.WidenEps

section
open RH.Thesis RH.Thesis.GoldenNotEventually

/-- If `Λ(n+1) > 0`, `ε ≥ 0`, then `archKernel (0/λ) - 2 * primeCos λ (n+1) 0 < (1 - ε) * (archKernel 0 - 2 * primeCos 1 n 0)` for every `λ`. Proof path: widen_core dilation route (obstruction analysis) — at tau=0 the pointwise comparison fails for every eps>=0 and every stretch when Lambda(n+1)>0 (pointwise kernel domination is dead at both ends) -/
@[blueprint "thm:rh-hammer-wideneps-kernel-ineq-fails-at-zero"]
theorem kernel_ineq_fails_at_zero {lam ε : ℝ} (n : ℕ) (hε : 0 ≤ ε)
    (hΛ : 0 < ArithmeticFunction.vonMangoldt (n + 1)) :
    archKernel (0 / lam) - 2 * primeCos lam ((n : ℝ) + 1) 0 < (1 - ε) * (archKernel 0 - 2 * primeCos 1 (n : ℝ) 0) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenEps_kernel_ineq_fails_at_zero.solution

end

end RH.Hammer.WidenEps
