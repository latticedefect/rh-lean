-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.ZQSwitch.OneWindow.rh_iff_bddBelow
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_ZQSwitch_OneWindow_rh_iff_bddBelow
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.ZQSwitch.OneWindow.rh_iff_bddBelow`; its other side comes from `RiemannHypothesis`. On the proof path it ties `RH.ZQSwitch.OneWindow.rh_iff_bddBelow` to the root's statement. -/
@[blueprint "thm:rh-tieout-zqswitch-onewindow-rh-iff-bddbelow"]
theorem RH.TieOut.ZQSwitch.OneWindow.rh_iff_bddBelow (h : RiemannHypothesis) :
    ∀ (n : ℕ),
      2 ≤ n →
        ∃ (m : ℝ),
          ∀ (g : ℝ → ℝ),
            RH.Thesis.IsWindow ((↑n : ℝ) + 1) g → RH.Thesis.poleMoment g = 1 → m ≤ RH.Thesis.weilForm (↑n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_TieOut_ZQSwitch_OneWindow_rh_iff_bddBelow.solution

end
