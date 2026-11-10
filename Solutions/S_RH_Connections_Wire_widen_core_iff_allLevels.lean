-- DAG composition, not generated from a source: two frozen statements applied to each other.
-- RH.ConnectLeeYang.widen_core_iff_riemannHypothesis (the widening step at every n ≥ 2 ↔ RiemannHypothesis) and
-- RH.Connections.allLevels_iff_rh (PFLevel n at every integer n ≥ 2 ↔ RiemannHypothesis).
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_Connections_allLevels_iff_rh

namespace P2MW.S_RH_Connections_Wire_widen_core_iff_allLevels

open RH.Thesis

theorem solution :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ)) :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans RH.Connections.allLevels_iff_rh.symm

end P2MW.S_RH_Connections_Wire_widen_core_iff_allLevels
