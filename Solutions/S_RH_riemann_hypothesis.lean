-- DAG composition, not generated from a source: the root reduced to its two frozen children (the Prove2me "reduction"
-- shape: a solution that imports an open statement). The only content is the application of
-- RH.riemann_hypothesis_of_zeta_ne_zero (sealed) to the open leaf RH.zeta_ne_zero_of_half_lt_re (tier Conjecture).
-- While the leaf is open this solution carries sorryAx through the leaf's stub; FinalCheck prints exactly that.
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_zeta_ne_zero_of_half_lt_re

namespace P2MW.S_RH_riemann_hypothesis

theorem solution : RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => RH.zeta_ne_zero_of_half_lt_re s hs)

end P2MW.S_RH_riemann_hypothesis
