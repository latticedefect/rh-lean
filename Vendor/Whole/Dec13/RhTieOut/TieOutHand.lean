-- MOVED from intake/raw/plans_2026-12-13/rh_tie_out/TieOutHand.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_Golden_goldenRH_iff
import Theorems.Thm_RH_Golden_chi5_ne_one
import Vendor.Whole.Nov20.AlpoClose

/-!
# TieOutHand — the tie-outs that need a step the closure does not take

`TieOutMeta` matches statements against known ones and discharges side conditions from the local context. These need one
fact from outside the context (`χ₅ ≠ 1`), so they are written out.
-/

namespace RH.TieOutHand

/-- GRH for Dirichlet `L` (`EveryCharacter`) gives `GoldenRH`: `ζ` has no zero right of the critical line (the trivial
character of modulus 1) and neither has `L(s, χ₅)` (`χ₅ ≠ 1`). On the proof path it closes the open statement
`RH.Golden.goldenRH` from the GRH root's statement. -/
theorem goldenRH_of_everyCharacter (h : RH.AlpoClose.EveryCharacter) : RH.Golden.GoldenRH :=
  RH.Golden.goldenRH_iff.2 ⟨RH.AlpoClose.leaf_of_everyCharacter h,
    fun s hs => h 5 RH.Golden.chi5 s hs (Or.inl RH.Golden.chi5_ne_one)⟩

end RH.TieOutHand
