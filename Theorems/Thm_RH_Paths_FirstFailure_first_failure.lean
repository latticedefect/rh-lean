-- GENERATED statement from intake/raw/plans_2026-11-01/paths/FirstFailure.lean@4930be7f (whole file; commit 4930be7f, rh_of_allLevels and the first-failure form of widen_core) :: RH.Paths.FirstFailure.first_failure
-- (intake copy intake/raw/plans_2026-11-01/paths/FirstFailure.lean; laid out at the pin as module Plans.Nov01.FirstFailure = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_FirstFailure_first_failure
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.FirstFailure

section
open RH.Thesis

/-- If `RiemannHypothesis` fails, there is `n ≥ 2` with `PFLevel m` for all integers `2 ≤ m ≤ n` and a level-`(n+1)` window `g` with zero pole moment and `weilForm n g < 0`. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — if RH fails, there is a first integer level n ≥ 2 at which positivity holds up to n and fails at n+1. -/
@[blueprint "thm:rh-paths-firstfailure-first-failure"]
theorem first_failure (hRH : ¬ _root_.RiemannHypothesis) :
    ∃ n : ℕ, 2 ≤ n ∧ RH.Thesis.Transfer.PFLevel (n : ℝ) ∧
      (∀ m : ℕ, 2 ≤ m → m ≤ n → RH.Thesis.Transfer.PFLevel (m : ℝ)) ∧
      ∃ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g ∧ poleMoment g = 0 ∧ weilForm (n : ℝ) g < 0 := by p2m_exact_reverting @P2MW.S_RH_Paths_FirstFailure_first_failure.solution

end

end RH.Paths.FirstFailure
