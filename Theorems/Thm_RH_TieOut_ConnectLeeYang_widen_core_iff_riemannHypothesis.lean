-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis` to the root's statement. -/
@[blueprint "thm:rh-tieout-connectleeyang-widen-core-iff-riemannhypothesis"]
theorem RH.TieOut.ConnectLeeYang.widen_core_iff_riemannHypothesis (h : RiemannHypothesis) :
    ∀ (n : ℕ),
      2 ≤ n →
        RH.Thesis.Transfer.PFLevel (↑n : ℝ) →
          ∀ (g : ℝ → ℝ),
            RH.Thesis.IsWindow ((↑n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_TieOut_ConnectLeeYang_widen_core_iff_riemannHypothesis.solution

end
