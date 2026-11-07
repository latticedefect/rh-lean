-- GENERATED statement from intake/raw/plans_2026-11-01/paths/FirstFailure.lean@4930be7f (whole file; commit 4930be7f, rh_of_allLevels and the first-failure form of widen_core) :: RH.Paths.FirstFailure.rh_of_allLevels
-- (intake copy intake/raw/plans_2026-11-01/paths/FirstFailure.lean; laid out at the pin as module Plans.Nov01.FirstFailure = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit42 (Stage 2 spans; namespaces `ConnesVS` -> `RH.ConnesVS`, `Doubling` -> `RH.Doubling`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_Paths_FirstFailure_rh_of_allLevels
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

namespace RH.Paths.FirstFailure

section
open RH.Thesis

/-- If `PFLevel n` holds for every integer `n ≥ 2`, then `RiemannHypothesis` holds. Proof path: widen_core (positivity of the Weil form at level n ≥ 2 on windows of level n+1 with vanishing pole moment, given photon-free positivity at level n) — rh_of_allLevels (photon-free positivity at every integer level n ≥ 2 implies RH), the same statement as an induction over integer levels. -/
@[blueprint "thm:rh-paths-firstfailure-rh-of-alllevels"]
theorem rh_of_allLevels (h : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ)) : _root_.RiemannHypothesis := by p2m_exact_reverting @P2MW.S_RH_Paths_FirstFailure_rh_of_allLevels.solution

end

end RH.Paths.FirstFailure
