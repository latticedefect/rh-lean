-- DAG composition, not generated from a source (as S_RH_Stitch_TransferStep_widen_core.lean): the widening step from n = 3
-- on, closed from RiemannHypothesis (Tom 2026-12-13: "wire RH root to the port's riemannHypothesis"). The only content is
-- the application of RH.ConnectLeeYang.widen_core_iff_riemannHypothesis (the widening step at every n ≥ 2 is equivalent to
-- Mathlib's RiemannHypothesis) to RH.OpenAIERH.riemannHypothesis (OpenAI's ERH proof as ported in the tree: their Main
-- theorem through ERHDoors' door (a), on the standard axioms), restricted to n ≥ 3. With it the live path closes:
-- widen_core_ge_three, then widen_core, the leaf RH.zeta_ne_zero_of_half_lt_re and the root RH.riemann_hypothesis, each
-- through its committed composition.
import Theorems.Thm_RH_ConnectLeeYang_widen_core_iff_riemannHypothesis
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors

namespace P2MW.S_RH_Stitch_TransferStep_widen_core_ge_three

theorem solution (n : ℕ) (hn : 3 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.Thesis.weilForm (n : ℝ) g :=
  RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr RH.OpenAIERH.riemannHypothesis n (by omega) h

end P2MW.S_RH_Stitch_TransferStep_widen_core_ge_three
