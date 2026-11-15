-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.riemannHypothesis_of_cross
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_riemannHypothesis_of_cross
import Definitions.Def_U63_LevinsonStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

/-- **The Levinson door.** Stationary positivity at length `log m` (`m ≥ 2`) and, for every `n ≥ m`, the cross Cauchy–Schwarz
inequality between the two translated copies of the length-`log n` interval inside the length-`log (n + 1)` interval give RH.
Proof path: the widening step in Levinson's form. -/
@[blueprint "thm:rh-levinsonstep-riemannhypothesis-of-cross"]
theorem riemannHypothesis_of_cross {m : ℕ} (hm : 2 ≤ m) (hb : StatPos (Real.log (m : ℝ)))
    (hc : ∀ n : ℕ, m ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_riemannHypothesis_of_cross.solution

end

end RH.LevinsonStep
