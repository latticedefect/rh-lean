-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean@c7492c41 (whole file; commit c7492c41, K2 >= 0.02 for tau >= 24) :: RH.Plans.Hammer.WidenTwoTail.partial_24
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwoTail.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwoTail = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenTwoTail_partial_24
import Definitions.Def_RH_Thesis_CC
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic

namespace RH.Hammer.WidenTwoTail

section
open RH.Thesis RH.Thesis.CC

/-- The first 20 terms of the series `Σ termK n 24` sum to at least 6.4. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the case n = 2: numeric bound: the first 20 terms of the k-series at τ = 24 sum to at least 6.4. -/
@[blueprint "thm:rh-hammer-widentwotail-partial-24"]
lemma partial_24 : (6.4 : ℝ) ≤ ∑ n ∈ Finset.range 20, termK n 24 := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenTwoTail_partial_24.solution

end

end RH.Hammer.WidenTwoTail
