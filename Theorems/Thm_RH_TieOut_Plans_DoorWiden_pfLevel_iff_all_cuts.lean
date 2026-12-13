-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean@ (whole file; commit , the tie-outs: every statement equivalent to RH or GRH, every door input and open statement that follows, each from RH or GRH) :: RH.TieOut.Plans.DoorWiden.pfLevel_iff_all_cuts
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOut.lean; laid out at the pin as module Plans.Dec13.TieOut = config preamble + the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit65 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Plans_DoorWiden_pfLevel_iff_all_cuts
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives this side of the equivalence `RH.Plans.DoorWiden.pfLevel_iff_all_cuts`; its other side comes from `RiemannHypothesis` through `RH.TieOut.Hub.leaf_iff_photonFree`. On the proof path it ties `RH.Plans.DoorWiden.pfLevel_iff_all_cuts` to the root's statement. -/
@[blueprint "thm:rh-tieout-plans-doorwiden-pflevel-iff-all-cuts"]
theorem RH.TieOut.Plans.DoorWiden.pfLevel_iff_all_cuts (h : RiemannHypothesis) :
    ∀ {y : ℝ},
      1 < y →
        ∀ (x : ℝ),
          y ≤ x → ∀ (g : ℝ → ℝ), RH.Thesis.IsWindow y g → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.Thesis.weilForm x g := by p2m_exact_reverting @P2MW.S_RH_TieOut_Plans_DoorWiden_pfLevel_iff_all_cuts.solution

end
