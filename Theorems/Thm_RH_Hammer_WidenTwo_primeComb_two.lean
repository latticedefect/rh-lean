-- GENERATED statement from intake/raw/plans_2026-11-05/hammer/WidenTwo.lean@c7492c41 (whole file; commit c7492c41, the n = 2 kernel K2 and Weil's form at level 3) :: RH.Plans.Hammer.WidenTwo.primeComb_two
-- (intake copy intake/raw/plans_2026-11-05/hammer/WidenTwo.lean; laid out at the pin as module Plans.Nov05.Hammer.WidenTwo = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit36 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `SonnetGrind.SquareWave` -> `RH.SquareWave`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Hammer_WidenTwo_primeComb_two
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.Hammer.WidenTwo

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction

/-- For every `g`, `primeComb 2 g = (log 2 / √2) * autocorr g (log 2)`. Proof path: riemannHypothesis_of_widen_core (the widening step 0 ≤ weilForm n g for every integer n ≥ 2 with photon-free positivity at level n and every pole-free level-(n+1) window g implies RH) — the case n = 2: the prime comb at x = 2 is the single term (log 2/√2)·A_g(log 2). -/
@[blueprint "thm:rh-hammer-widentwo-primecomb-two"]
lemma primeComb_two (g : ℝ → ℝ) : primeComb 2 g = Real.log 2 / Real.sqrt 2 * autocorr g (Real.log 2) := by p2m_exact_reverting @P2MW.S_RH_Hammer_WidenTwo_primeComb_two.solution

end

end RH.Hammer.WidenTwo
