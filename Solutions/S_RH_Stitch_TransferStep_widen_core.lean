-- DAG composition, not generated from a source: the widening step reduced to its two frozen children (the Prove2me
-- "reduction" shape: a solution that imports an open statement). The only content is the application of
-- RH.Stitch.TransferStep.widen_core_of_ge_three (sealed: the step at every n ≥ 2 from the step at every n ≥ 3, the case
-- n = 2 being photon-free positivity at level 3) to the open RH.Stitch.TransferStep.widen_core_ge_three (tier Conjecture).
-- While that statement is open this solution carries sorryAx through its stub; FinalCheck prints exactly that.
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_ge_three
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_ge_three

namespace P2MW.S_RH_Stitch_TransferStep_widen_core

theorem solution (n : ℕ) (hn : 2 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.Stitch.TransferStep.widen_core_of_ge_three
    (fun n hn h => RH.Stitch.TransferStep.widen_core_ge_three n hn h) n hn h

end P2MW.S_RH_Stitch_TransferStep_widen_core
