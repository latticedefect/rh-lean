-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Thesis_GraphCasimir_rh_iff_casimir_ge_quarter
import Definitions.Def_RH_Thesis_GraphCasimir
import Definitions.Def_RH_Thesis_Zeros
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Connections.Wire.widen_core_iff_thesisRH`. On the proof path it ties `RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter` to the root's statement. -/
@[blueprint "thm:rh-tieout-thesis-graphcasimir-rh-iff-casimir-ge-quarter"]
theorem RH.TieOut.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter (h : RiemannHypothesis) :
    ∀ (s : ℂ),
      RH.Thesis.IsNontrivialZero s →
        (RH.Thesis.GraphCasimir.casimir s).im = 0 ∧ 1 / 4 ≤ (RH.Thesis.GraphCasimir.casimir s).re := by p2m_exact_reverting @P2MW.S_RH_TieOut_Thesis_GraphCasimir_rh_iff_casimir_ge_quarter.solution

end
