import TopDoor
import Vendor.Whole.Nov20.KerrOfRH.KerrOfRH
import Vendor.Whole.Nov16.TouchStep

/-!
# PhysicsOfRH — the physics of the approach, as one statement, from RH

`SolvedPhysics` bundles the physical statements of the record's approach that are equivalent to RH:

* `kerr`: the record's whole Kerr picture (`RH.KerrOfRH.KerrPicture`). Every zero's horizons coincide, every zero's Hecke pair
  is within the Ramanujan circle at every prime, every zero pays its heat by its turn, the zeros lie in the gap between the slits,
  the rungs are confined (Hawking–Page) and the window rungs (`2√2 < rungTemp D < 3`) are definite, the scattering resonances
  are at `¼`, and more;
* `touch_step`: positivity carries across the ergospheres' touch at every rung (`RH.TouchStep.rh_iff_touch_step`);
* `stretch`: the residual at every touch ratio is nonnegative (`RH.TouchStep.rh_iff_stretch_residual`).

`solvedPhysics_iff_rh`: the bundle is equivalent to Mathlib's `RiemannHypothesis`. `solvedPhysics_of_rh` derives it from any proof
of RH. `solvedPhysics_of_vWin_hyps` derives it from the outside construction's two inputs, through the compiled `TopShape`
(`RH.AlpoTopShape.riemannHypothesis_of_vWin_hyps`).
-/

set_option autoImplicit false

namespace RH.PhysicsOfRH

open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Fc

/-- **The physics of the approach.** The Kerr picture, the step across the touch at every rung, and the nonnegative residual at
every touch ratio. -/
structure SolvedPhysics : Prop where
  kerr : RH.KerrOfRH.KerrPicture
  touch_step : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
    ∀ g : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) g → (∀ w, g (-w) = g w) →
      (∀ w, RH.TouchStep.touch ((n : ℝ) + 2) < |w| → g w = 0) → RH.Thesis.poleMoment g = 0 →
        0 ≤ RH.Thesis.weilForm (n : ℝ) g
  stretch : ∀ n : ℕ, 2 ≤ n → RH.Thesis.Transfer.PFLevel (n : ℝ) →
    ∀ g : ℝ → ℝ, RH.Thesis.IsWindow ((n : ℝ) + 1) g → RH.Thesis.poleMoment g = 0 →
      0 ≤ RH.TouchStep.stepResidual (RH.TouchStep.touch ((n : ℝ) + 2) / RH.TouchStep.touch ((n : ℝ) + 1)) n g

/-- **The physics from any proof of RH.** -/
theorem solvedPhysics_of_rh (h : RiemannHypothesis) : SolvedPhysics :=
  ⟨RH.KerrOfRH.kerrPicture_of_rh h, RH.TouchStep.rh_iff_touch_step.mp h, RH.TouchStep.rh_iff_stretch_residual.mp h⟩

/-- **RH from the physics** (from the Kerr picture alone). -/
theorem rh_of_solvedPhysics (P : SolvedPhysics) : RiemannHypothesis := RH.KerrOfRH.rh_of_kerrPicture P.kerr

/-- **The physics is RH.** -/
theorem solvedPhysics_iff_rh : SolvedPhysics ↔ RiemannHypothesis := ⟨rh_of_solvedPhysics, solvedPhysics_of_rh⟩

/-- **The physics from the outside construction's two inputs**, through the compiled `TopShape`. -/
theorem solvedPhysics_of_vWin_hyps (hV : UpperTheory.Top.VWin)
    (h : Nonempty (HypsAlt (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) DefiniteSideCondition)) : SolvedPhysics :=
  solvedPhysics_of_rh (RH.AlpoTopShape.riemannHypothesis_of_vWin_hyps hV h)

end RH.PhysicsOfRH

#print axioms RH.PhysicsOfRH.solvedPhysics_of_rh
#print axioms RH.PhysicsOfRH.rh_of_solvedPhysics
#print axioms RH.PhysicsOfRH.solvedPhysics_iff_rh
#print axioms RH.PhysicsOfRH.solvedPhysics_of_vWin_hyps
