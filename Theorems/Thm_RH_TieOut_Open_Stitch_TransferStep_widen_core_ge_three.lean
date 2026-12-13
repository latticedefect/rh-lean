-- GENERATED statement from intake/raw/plans_2026-12-13/rh_tie_out/TieOutWiden.lean@20043e34d (whole file; commit 20043e34d, the widening step at every n >= 3 from RiemannHypothesis) :: RH.TieOut.Open.Stitch.TransferStep.widen_core_ge_three
-- (intake copy intake/raw/plans_2026-12-13/rh_tie_out/TieOutWiden.lean; laid out at the pin as module Plans.Dec13.TieOutWiden = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit66 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_TieOut_Open_Stitch_TransferStep_widen_core_ge_three
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta

section

/-- `RiemannHypothesis` gives the widening step at every `n ≥ 3`: from photon-free positivity at level `n`, every window of
level `n + 1` with zero pole moment has `0 ≤ weilForm n g`, with the hypotheses and conclusion of
`RH.Stitch.TransferStep.widen_core_ge_three`. On the proof path it closes the one open statement the root reaches from the
root's statement, through `RH.ConnectLeeYang.widen_core_iff_riemannHypothesis`. -/
@[blueprint "thm:rh-tieout-open-stitch-transferstep-widen-core-ge-three"]
theorem RH.TieOut.Open.Stitch.TransferStep.widen_core_ge_three (h : RiemannHypothesis) (n : ℕ) (hn : 3 ≤ n)
    (hpf : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g := by p2m_exact_reverting @P2MW.S_RH_TieOut_Open_Stitch_TransferStep_widen_core_ge_three.solution

end
