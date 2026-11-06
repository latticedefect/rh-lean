-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenEps.lean@a3f53b2a (whole file; commit a3f53b2a, the dilation comparison is a knife edge) :: RH.Plans.Hammer.WidenEps.abs_primeCos_le
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenEps.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenEps = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenEps_abs_primeCos_le
import Definitions.Def_RH_Thesis_GoldenNotEventually
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat

namespace RH.Hammer.WidenEps

section
open RH.Thesis RH.Thesis.GoldenNotEventually

/-- $\big|P_{\lambda,y}(\tau)\big|\le\sum_{n\le y}\Lambda(n)/\sqrt n$ for all real $\lambda,y,\tau$. Proof path: widen_core dilation route (obstruction analysis) — |P_{lam,y}(tau)| <= sum_{n<=y} Lambda(n)/sqrt n -/
@[blueprint "thm:rh-hammer-wideneps-abs-primecos-le"]
lemma abs_primeCos_le (lam y τ : ℝ) :
    |primeCos lam y τ| ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenEps_abs_primeCos_le.solution

end

end RH.Hammer.WidenEps
