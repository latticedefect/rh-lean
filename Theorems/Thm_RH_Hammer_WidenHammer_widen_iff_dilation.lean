-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenHammer.lean@c7492c41 (whole file; commit c7492c41, the dilation family: widen_core as a dilation step) :: RH.Plans.Hammer.WidenHammer.widen_iff_dilation
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenHammer.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenHammer = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenHammer_widen_iff_dilation
import Definitions.Def_RH_Widen_WidenHammer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic

namespace RH.Hammer.WidenHammer

section
open RH.Thesis RH.Thesis.Fib

/-- For `n ≥ 2`, nonnegativity of `weilForm n g` on every level-`(n+1)` window with zero pole moment is equivalent to `DilationStep n`. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the dilation reformulation: the widening step at n is equivalent to DilationStep n, an exact reformulation. -/
@[blueprint "thm:rh-hammer-widenhammer-widen-iff-dilation"]
theorem widen_iff_dilation (n : ℕ) (hn : 2 ≤ n) :
    (∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔ DilationStep n := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenHammer_widen_iff_dilation.solution

end

end RH.Hammer.WidenHammer
