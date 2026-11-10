-- DAG composition, not generated from a source: two frozen statements applied to each other.
-- RH.ConnectLeeYang.widen_core_iff_riemannHypothesis (the widening step at every n ≥ 2 ↔ RiemannHypothesis) and
-- RH.Connections.rungMap_all_iff_rh (the rung map at every rung 2 < D ≤ 4 ↔ RiemannHypothesis).
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_Connections_rungMap_all_iff_rh

namespace P2MW.S_RH_Connections_Wire_widen_core_iff_rungMap_all

open RH.Thesis

theorem solution :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      (∀ D : ℝ, 2 < D → D ≤ 4 → RH.RungRoute.RungMap D) :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans RH.Connections.rungMap_all_iff_rh.symm

end P2MW.S_RH_Connections_Wire_widen_core_iff_rungMap_all
