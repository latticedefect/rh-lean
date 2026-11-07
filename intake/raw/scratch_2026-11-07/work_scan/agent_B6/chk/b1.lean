import Scan.plans_2026_11_03.horn.Horn
import Scan.plans_2026_11_03.horn_v2.HornWick
import Scan.plans_2026_11_03.fold_orbits.FoldOrbits
import Scan.plans_2026_11_03.companion.Companion
import Theorems
import Definitions
open RH.Plans
-- rh_of_hornLimit is the live PhotonFree door fed by hb (hd hL)
example {adm : (ℝ → ℝ) → Prop} {Dn : ℕ → Horn.TraceData} {Dc : Horn.TraceData}
    (hL : Horn.HornLimit adm Dn Dc) (hd : Horn.PositivityDescends adm Dn Dc) (hb : Horn.HornBridge adm Dc) : RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (hb (hd hL)) s hs)
-- ShedIsWeil is at least PhotonFreePositivity
example {κ : Type} {L : κ → HornWick.Shed.Level} (h : HornWick.ShedIsWeil L) : RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (fun s hs => RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree (HornWick.photonFree_of_shedIsWeil h) s hs)
-- fold: StripZero is the sealed IsNontrivialZero
example : RiemannHypothesis ↔ ∀ ρ : ℂ, RH.FoldOrbits.StripZero ρ → ρ.re = 1/2 :=
  RH.Hub.leaf_iff_mathlibRH.symm.trans RH.Hub.leaf_iff_thesisRH |>.trans Iff.rfl
example : RH.FoldOrbits.StripZero = RH.Thesis.IsNontrivialZero := rfl
-- companion
example : Companion.CompanionUnitary → RH.Thesis.PhotonFree.PhotonFreePositivity := Companion.companionUnitary_imp_photonFree
-- ShedIsWeil vs CascadeBridge
#print RH.CascadeBridge.CascadeBridge
