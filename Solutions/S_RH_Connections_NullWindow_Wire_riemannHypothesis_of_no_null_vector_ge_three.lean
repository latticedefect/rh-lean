-- DAG composition, not generated from a source: frozen statements applied to each other.
-- RH.Stitch.riemannHypothesis_of_widen_core (the widening step at every n ≥ 2 gives RiemannHypothesis),
-- RH.Stitch.TransferStep.widen_core_of_ge_three (the step at every n ≥ 2 from the step at every n ≥ 3; n = 2 is level 3),
-- RH.Connections.NullWindow.widen_core_of_no_null_vector (the step at n from the absence of a critical null vector).
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_widen_core_of_ge_three
import Theorems.Thm_RH_Connections_NullWindow_widen_core_of_no_null_vector

namespace P2MW.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_null_vector_ge_three

open RH.Thesis RH.Connections.NullWindow

theorem solution
    (hno : ∀ n : ℕ, 3 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ ystar : ℝ, (n : ℝ) ≤ ystar → ystar ≤ (n : ℝ) + 1 → PosAt n ystar →
        (∀ y, ystar < y → ¬ PosAt n y) → ∀ gs : ℝ → ℝ, ¬ IsNullVector n ystar gs) :
    _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core
    (RH.Stitch.TransferStep.widen_core_of_ge_three fun n hn h =>
      widen_core_of_no_null_vector n (by omega) h (hno n hn h))

end P2MW.S_RH_Connections_NullWindow_Wire_riemannHypothesis_of_no_null_vector_ge_three
