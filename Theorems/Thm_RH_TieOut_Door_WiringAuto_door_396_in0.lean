-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Door.WiringAuto.door_396.in0
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Door_WiringAuto_door_396_in0
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the hypothesis `a` of the door `RH.WiringAuto.door_396`, for the binders before it. On the proof path it ties the door's input to the root's statement. -/
@[blueprint "thm:rh-tieout-door-wiringauto-door-396-in0"]
theorem RH.TieOut.Door.WiringAuto.door_396.in0 (h : RiemannHypothesis) :
    ∀ (n : ℕ),
      3 ≤ n →
        n < 10 ^ 10 →
          RH.Thesis.Transfer.PFLevel (↑n : ℝ) →
            ∀ (g : ℝ → ℝ),
              RH.Thesis.IsWindow ((↑n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm (↑n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_TieOut_Door_WiringAuto_door_396_in0.solution

end
