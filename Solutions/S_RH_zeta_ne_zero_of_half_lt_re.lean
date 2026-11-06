-- DAG composition, not generated from a source (as S_RH_riemann_hypothesis.lean): the leaf reduced to the stitched door
-- (plan dag/plans/2026-11-06_wire_leaf.md; Tom: "go through it and wire it up"). The only content is the application of
-- RH.Hub.leaf_iff_mathlibRH (sealed) and RH.Stitch.riemannHypothesis_of_widen_core (sealed) to the open statement
-- RH.Stitch.TransferStep.widen_core (tier Conjecture). While that statement is open this solution carries sorryAx through
-- its stub; FinalCheck prints exactly that.
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Theorems.Thm_RH_Stitch_TransferStep_widen_core

namespace P2MW.S_RH_zeta_ne_zero_of_half_lt_re

theorem solution (s : ℂ) (hs : 1 / 2 < s.re) : riemannZeta s ≠ 0 :=
  RH.Hub.leaf_iff_mathlibRH.mpr
    (RH.Stitch.riemannHypothesis_of_widen_core (fun n hn h => RH.Stitch.TransferStep.widen_core n hn h)) s hs

end P2MW.S_RH_zeta_ne_zero_of_half_lt_re
