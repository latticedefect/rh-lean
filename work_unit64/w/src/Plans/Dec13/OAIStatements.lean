import Mathlib

/-!
# OAIStatements: OpenAI's four transcendence statements, as propositions

The statements are copied from github.com/openai/math at commit `0a7d702b` (2026-12-12, Apache-2.0; their pin
Lean v4.34.1, Mathlib `d13f23b7`), files `lean/ComparatorChallenges/ComplexLogarithms.lean`,
`lean/ComparatorChallenges/AlgebraicIndependenceEPi.lean`, `lean/ComparatorChallenges/Schanuel.lean`. Each theorem there
is turned into a `Prop` with the same binders and body, so that a door can take it as a hypothesis. Their proofs are not
built here.

On the proof path: these are the hypotheses of the doors in `PhaseIndependence.lean` and `PrimeTouch.lean`, which read
what the statements say about the record's touch angles, the golden twist and the Hecke angles.
-/

set_option autoImplicit false

namespace RH.PhaseIndependence

open IntermediateField
open scoped Real Complex

section ComplexLogarithms

-- As in `ComplexLogarithms.lean`.
attribute [-instance] instCommCStarAlgebraComplex

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- Rationally independent complex logarithms of algebraic numbers are algebraically independent over the algebraic numbers
in `ℂ`. On the phase route: the hypothesis of the golden-twist and holonomy doors. -/
def OAILogIndependence.{u} : Prop :=
  ∀ (ι : Type u) (ℓ : ι → ℂ), (∀ i, Complex.exp (ℓ i) ∈ ℚ̄) →
    LinearIndependent ℚ ℓ → AlgebraicIndependent ℚ̄ ℓ

/-- `π` and the real logarithms of all primes are algebraically independent over the algebraic numbers in `ℂ`. On the
phase route: the hypothesis of the prime-touch door. -/
def OAIPiPrimeLogs : Prop :=
  AlgebraicIndependent ℚ̄ (fun i : Option Nat.Primes =>
    Option.elim i (Real.pi : ℂ) (fun p => ↑(Real.log (p.val : ℝ))))

end ComplexLogarithms

section EPi

open Real

local notation "e" => exp 1

/-- `e` and `π` are algebraically independent over `ℚ`. On the phase route: the hypothesis of the `e + π` door. -/
def OAIEPi : Prop := AlgebraicIndependent ℚ ![e, π]

end EPi

/-- Schanuel: for `ℚ`-linearly independent `z₁, …, zₙ`, the field `ℚ(z, e^z)` has transcendence degree at least `n`.
On the phase route: the hypothesis of the `φ^e` door. -/
def OAISchanuel : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ) (h : LinearIndependent ℚ z),
    n ≤ Algebra.trdeg ℚ (adjoin ℚ (Set.range z ∪ Set.range (cexp ∘ z)))

end RH.PhaseIndependence
