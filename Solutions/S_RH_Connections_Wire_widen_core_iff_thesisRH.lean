-- DAG composition, not generated from a source: two frozen statements applied to each other.
-- RH.ConnectLeeYang.widen_core_iff_riemannHypothesis (the widening step at every n ≥ 2 ↔ RiemannHypothesis) and
-- RH.Connections.thesisRH_iff_rh (the thesis's RiemannHypothesis ↔ Mathlib's RiemannHypothesis).
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_Connections_thesisRH_iff_rh

namespace P2MW.S_RH_Connections_Wire_widen_core_iff_thesisRH

open RH.Thesis

theorem solution :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      RH.Thesis.RiemannHypothesis :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans RH.Connections.thesisRH_iff_rh.symm

end P2MW.S_RH_Connections_Wire_widen_core_iff_thesisRH
