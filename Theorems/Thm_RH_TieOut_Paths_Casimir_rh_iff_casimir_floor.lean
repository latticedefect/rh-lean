-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Paths.Casimir.rh_iff_casimir_floor
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Paths_Casimir_rh_iff_casimir_floor
import Definitions.Def_RH_Thesis_GraphCasimir
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Paths.Casimir.rh_iff_casimir_floor`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.Paths.Casimir.rh_iff_casimir_floor` to the root's statement. -/
@[blueprint "thm:rh-tieout-paths-casimir-rh-iff-casimir-floor"]
theorem RH.TieOut.Paths.Casimir.rh_iff_casimir_floor (h : RiemannHypothesis) :
    ∀ (s : ℂ),
      riemannZeta s = 0 →
        (¬∃ (n : ℕ), s = -2 * ((↑n : ℂ) + 1)) →
          s ≠ 1 → (RH.Thesis.GraphCasimir.casimir s).im = 0 ∧ 1 / 4 ≤ (RH.Thesis.GraphCasimir.casimir s).re := by p2m_exact_reverting @P2MW.S_RH_TieOut_Paths_Casimir_rh_iff_casimir_floor.solution

end
