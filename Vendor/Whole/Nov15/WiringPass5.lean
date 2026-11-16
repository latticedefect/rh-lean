-- VENDORED from intake/raw/plans_2026-11-15/wiring_pass/WiringPass5.lean@fb4ae223 (whole file, sealed as it is; source sha256 f86c3978e3c7b69b8b4429f4ce5c82217f11865735b8cd8f352149376431c2ca): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_HornWick_rh_of_door
import Theorems.Thm_RH_NaturalHodge_rh_of_natural
import Vendor.Nov02.NaturalHodge
import Vendor.Nov03.HornWick

/-!
# WiringPass5 — two more structures joined to their builders
-/

namespace RH.WiringPass

/-- Shed levels with their ladders, read as the Weil form, give `RiemannHypothesis`. Route: the Horn–Wick door, built from
its levels. -/
theorem riemannHypothesis_of_shed_levels {κ : Type} (L : κ → RH.HornWick.Shed.Level)
    (hL : ∀ k : κ, (L k).PhotonShedLadder) (hW : RH.HornWick.ShedIsWeil L) : _root_.RiemannHypothesis :=
  RH.HornWick.rh_of_door (RH.HornWick.Door.ofLevels L hL hW)

/-- An even natural realisation whose form is non-positive on the odd part gives `RiemannHypothesis`. Route: the natural
Hodge door, the realisation assembled from its even and odd parts. -/
theorem riemannHypothesis_of_even_and_odd (E : RH.NaturalHodge.EvenNaturalRealisation)
    (hodd : ∀ x : ℝ, 1 < x → ∀ D : E.N x, (E.nat.F x) D = -D → ((E.B x) D) D ≤ 0) : _root_.RiemannHypothesis :=
  RH.NaturalHodge.rh_of_natural (RH.NaturalHodge.naturalOfEvenOdd E hodd)

end RH.WiringPass
