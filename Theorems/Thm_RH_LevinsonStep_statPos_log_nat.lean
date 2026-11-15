-- GENERATED statement from intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean@b64d42b5 (whole file; commit b64d42b5, plans 2026-11-13/levinson step: LevinsonStep) :: RH.LevinsonStep.statPos_log_nat
-- (intake copy intake/raw/plans_2026-11-13/levinson_step/LevinsonStep.lean; laid out at the pin as module Plans.Nov13.LevinsonStep = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit63 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_LevinsonStep_statPos_log_nat
import Definitions.Def_U63_LevinsonStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.NumberTheory.ArithmeticFunction.Defs

namespace RH.LevinsonStep

section
open RH.Thesis MeasureTheory
open scoped ArithmeticFunction
variable {a b a' b' t : ℝ} {u v : ℝ → ℝ}

@[blueprint "thm:rh-levinsonstep-statpos-log-nat"]
theorem statPos_log_nat {m : ℕ} (hm : 2 ≤ m) (hb : StatPos (Real.log (m : ℝ)))
    (hc : ∀ n : ℕ, m ≤ n → Cross (Real.log (n : ℝ)) (Real.log ((n : ℝ) + 1))) :
    ∀ n : ℕ, m ≤ n → StatPos (Real.log (n : ℝ)) := by p2m_exact_reverting @P2MW.S_RH_LevinsonStep_statPos_log_nat.solution

end

end RH.LevinsonStep
