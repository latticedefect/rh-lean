import Mathlib
import Definitions.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.Def_AlgebraicCurve_IsCurveOver
import Definitions.Def_AlgebraicCurve_PlaceEvaluation

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicCurve
open scoped Manifold ContDiff

theorem AlgebraicCurve.isCoveringMapOn_evalAt
    (F : Type*) [Field F] [Algebra ℂ F]
    [IsCurveOver ℂ F] [Algebra.EssFiniteType ℂ F]
    [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
    [IsManifold 𝓘(ℂ, ℂ) ω (Place ℂ F)] [CompactSpace (Place ℂ F)]
    [T2Space (Place ℂ F)] [ConnectedSpace (Place ℂ F)]
    (hF : ∀ g : F, g ≠ 0 → ∀ v : Place ℂ F,
      MeromorphicAt (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) g)
          (extChartAt 𝓘(ℂ, ℂ) v v) ∧
      meromorphicOrderAt
          (fun z : ℂ => Place.evalAt ((extChartAt 𝓘(ℂ, ℂ) v).symm z) g)
          (extChartAt 𝓘(ℂ, ℂ) v v) = (v.ord g : WithTop ℤ))
    (f : F) (hf : Transcendental ℂ f)
    [FiniteDimensional (IntermediateField.adjoin ℂ ({f} : Set F)) F] :
    ∃ B : Finset ℂ,
      IsCoveringMapOn
        (fun P : {P : Place ℂ F // f ∈ P.toValuationSubring} => Place.evalAt P.1 f)
        ((↑B : Set ℂ)ᶜ) ∧
      ∀ t : ℂ, t ∉ B →
        Nat.card {P : Place ℂ F // f ∈ P.toValuationSubring ∧ Place.evalAt P f = t} =
          Module.finrank (IntermediateField.adjoin ℂ ({f} : Set F)) F := by sorry
