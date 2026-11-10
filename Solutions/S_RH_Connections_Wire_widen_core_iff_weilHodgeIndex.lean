-- DAG composition, not generated from a source: two frozen statements applied to each other.
-- RH.ConnectLeeYang.widen_core_iff_riemannHypothesis (the widening step at every n ≥ 2 ↔ RiemannHypothesis) and
-- RH.Paths.WeilHodge.rh_iff_weilHodgeIndex (RiemannHypothesis ↔ WeilHodgeIndex).
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_Paths_WeilHodge_rh_iff_weilHodgeIndex

namespace P2MW.S_RH_Connections_Wire_widen_core_iff_weilHodgeIndex

open RH.Thesis

theorem solution :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      RH.Paths.WeilHodge.WeilHodgeIndex :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans RH.Paths.WeilHodge.rh_iff_weilHodgeIndex

end P2MW.S_RH_Connections_Wire_widen_core_iff_weilHodgeIndex
