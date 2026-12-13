-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Bootstrap.CriticalDuality.step_iff_no_critical_below
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Bootstrap_CriticalDuality_step_iff_no_critical_below
import Definitions.Def_RH_Connections_NullWindow
import Definitions.Def_RH_Thesis_Transfer
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Bootstrap.CriticalDuality.step_iff_no_critical_below`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`. On the proof path it ties `RH.Bootstrap.CriticalDuality.step_iff_no_critical_below` to the root's statement. -/
@[blueprint "thm:rh-tieout-bootstrap-criticalduality-step-iff-no-critical-below"]
theorem RH.TieOut.Bootstrap.CriticalDuality.step_iff_no_critical_below (h : RiemannHypothesis) :
    ∀ {n : ℕ},
      2 ≤ n →
        RH.Thesis.Transfer.PFLevel (↑n : ℝ) →
          ∀ (ystar : ℝ),
            (↑n : ℝ) ≤ ystar →
              ystar < (↑n : ℝ) + 1 →
                RH.Connections.NullWindow.PosAt (↑n : ℝ) ystar →
                  ¬∀ (y : ℝ), ystar < y → ¬RH.Connections.NullWindow.PosAt (↑n : ℝ) y := by p2m_exact_reverting @P2MW.S_RH_TieOut_Bootstrap_CriticalDuality_step_iff_no_critical_below.solution

end
