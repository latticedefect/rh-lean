-- DAG composition, not generated from a source: two frozen statements applied to each other.
-- RH.ConnectLeeYang.widen_core_iff_riemannHypothesis (the widening step at every n ≥ 2 ↔ RiemannHypothesis) and
-- RH.Connections.lambdaT_le_zero_iff_rh (LambdaT ≤ 0 ↔ RiemannHypothesis).
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Theorems.Thm_RH_Connections_lambdaT_le_zero_iff_rh

namespace P2MW.S_RH_Connections_Wire_widen_core_iff_lambdaT_le_zero

open RH.Thesis

theorem solution :
    (∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
      ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g) ↔
      RH.Hammer.DeBruijnWired.RH.Plans.FillM13.LambdaT ≤ 0 :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.trans RH.Connections.lambdaT_le_zero_iff_rh.symm

end P2MW.S_RH_Connections_Wire_widen_core_iff_lambdaT_le_zero
