-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in1
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_Connections_WidenShell_riemannHypothesis_of_crossBound_in1
import Definitions.Def_RH_Connections_WidenShell
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `hC` of the door `RH.Connections.WidenShell.riemannHypothesis_of_crossBound`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-connections-widenshell-riemannhypothesis-of-crossbound-in1"]
theorem RH.TieOut.Door.Connections.WidenShell.riemannHypothesis_of_crossBound.in1 (h : RiemannHypothesis) :
    (∀ (n : ℕ),
        3 ≤ n →
          n < 10 ^ 10 →
            RH.Thesis.Transfer.PFLevel (↑n : ℝ) →
              ∀ (g : ℝ → ℝ),
                RH.Thesis.IsWindow ((↑n : ℝ) + 1) g →
                  RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n : ℝ) g) →
      ∀ (n : ℕ), 10 ^ 10 ≤ n → RH.Thesis.Transfer.PFLevel (↑n : ℝ) → RH.Connections.WidenShell.CrossBound n := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_Connections_WidenShell_riemannHypothesis_of_crossBound_in1.solution

end
