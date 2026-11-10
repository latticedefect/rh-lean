-- GENERATED statement from intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean@50b52f6e (whole file; commit 50b52f6e, the shell route: the widening step at n ≥ 10^10 from the cross-term inequality) :: RH.Connections.WidenShell.primeComb_shell
-- (intake copy intake/raw/plans_2026-11-08/widen_shell/WidenShell.lean; laid out at the pin as module Plans.Nov08.WidenShell = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit56 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Connections_WidenShell_primeComb_shell
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace RH.Connections.WidenShell

section
open MeasureTheory Set RH.Thesis
open scoped ArithmeticFunction

/-- If a window `g` of some level vanishes off `r ≤ |w| ≤ R` with `R − r < log 2` and `log(n − 1) < 2r` (`n ≥ 2`), then `|primeComb n g| ≤ Λ(n)/√n · ∫ g²`. Proof path: riemannHypothesis_of_crossBound (the step at 3 ≤ n < 10^10 and the cross-term inequality above give RH) — the shell route on the widening step: on a shell window the prime comb meets only the term `n`. -/
@[blueprint "thm:rh-connections-widenshell-primecomb-shell"]
lemma primeComb_shell {n : ℕ} (hn : 2 ≤ n) {y r R : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g)
    (hin : ∀ w, |w| < r → g w = 0) (hout : ∀ w, R < |w| → g w = 0)
    (hw : R - r < Real.log 2) (hlow : Real.log ((n : ℝ) - 1) < 2 * r) :
    |primeComb (n : ℝ) g| ≤ Λ n / Real.sqrt (n : ℝ) * ∫ w, g w ^ 2 := by p2m_exact_reverting @P2MW.S_RH_Connections_WidenShell_primeComb_shell.solution

end

end RH.Connections.WidenShell
