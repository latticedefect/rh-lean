import Development.AutomorphicArithmetic.ThetaCorrespondence.ThetaPairLifts.ThirdPlaceSeries.TopPlug
import Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.SumRangeEqRoots
import Development.AbelianVarietyTheory.Proofs.InertiaEigenvalues.GreenCuspidalCharsByRegularCharsProof
import Vendor.Whole.Nov20.AlpoClose

/-!
# AlpoTopShape — the outside tree's `TopShape`, compiled here, as a door to our roots

The outside tree's `TopShape` and `TopPlug` (17,276 modules, `src/`, copied unchanged from `.lake/alpo/x/lean/src`) and Green's
classification of the cuspidal characters of `GL_d(𝔽_g)` (`greenRegularCharacters_holds`, 17 more modules), compiled here
against this repository's Mathlib by `build.py`. Their `UpperTheory.EveryCharacter` is our `RH.AlpoClose.EveryCharacter`
(`everyCharacter_eq`, `rfl`). The door: Green (proved), `VWin` and a family record `HypsAlt` give `EveryCharacter` and RH.
-/

set_option autoImplicit false

namespace RH.AlpoTopShape

open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- **Their statement is ours.** On the proof path it lets their conclusion close our GRH root. -/
theorem everyCharacter_eq : UpperTheory.EveryCharacter = RH.AlpoClose.EveryCharacter := rfl

/-- **Green's classification** of the cuspidal characters of `GL_d(𝔽_g)`. On the proof path it is `TopShape`'s explicit
hypothesis. -/
theorem green : GlobalTheory.GLq.Green :=
  GlobalTheory.GreenBridge.green_of_regular GlobalTheory.greenRegularCharacters_holds

/-- **Door: `EveryCharacter` from `VWin` and a family record**, through `TopShape` and Green. -/
theorem everyCharacter_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) :
    RH.AlpoClose.EveryCharacter :=
  UpperTheory.Top.every_character_of_green_v_win green hV h

/-- **Door: RH from `VWin` and a family record.** -/
theorem riemannHypothesis_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) : RiemannHypothesis :=
  RH.AlpoClose.riemannHypothesis_of_everyCharacter (everyCharacter_of_vWin_hyps hV h)

end RH.AlpoTopShape

#print axioms RH.AlpoTopShape.everyCharacter_eq
#print axioms RH.AlpoTopShape.green
#print axioms RH.AlpoTopShape.everyCharacter_of_vWin_hyps
#print axioms RH.AlpoTopShape.riemannHypothesis_of_vWin_hyps
