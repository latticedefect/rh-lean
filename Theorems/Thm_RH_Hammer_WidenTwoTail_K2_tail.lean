-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean@c7492c41 (whole file; commit c7492c41, K2 >= 0.02 for tau >= 24) :: RH.Plans.Hammer.WidenTwoTail.K2_tail
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwoTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenTwoTail_K2_tail
import Definitions.Def_RH_Widen_WidenTwoTail
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Hammer.WidenTwoTail

section
open RH.Thesis

/-- For $\tau\ge24$, $K_2(\tau)\ge0.02$. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the case n = 2: K2(τ) ≥ 0.02 for τ ≥ 24, so the tail of the n = 2 integrand is positive. -/
@[blueprint "thm:rh-hammer-widentwotail-k2-tail"]
theorem K2_tail {τ : ℝ} (hτ : 24 ≤ τ) : 0.02 ≤ K2 τ := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenTwoTail_K2_tail.solution

end

end RH.Hammer.WidenTwoTail
