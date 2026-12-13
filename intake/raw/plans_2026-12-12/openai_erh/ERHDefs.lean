-- The Lean below is openai/math @ 0a7d702ba75db81ba09de7600adeefcd637588c1, copied as text, with only the lines marked
-- `-- PORT:` changed: `CriticalLine` from `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Rational.lean:14-21`, then
-- `lean/OAI/NumberTheory/ExtendedRiemannHypothesis/LFunction/EulerFactors.lean:10-146`. Their file is a `module` with
-- `public import`s and `@[expose] public section` on Lean v4.34.1; here plain imports (the same Mathlib modules) on v4.33.1,
-- and their namespace `OAI.NumberTheory.ExtendedRiemannHypothesis` is `RH.OpenAIERH`. Copies of their files:
-- `sources/`.
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.NumberTheory.NumberField.AdeleRing
import Mathlib.NumberTheory.NumberField.DedekindZeta
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RingTheory.Frobenius

namespace RH.OpenAIERH -- PORT: their namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField

/-- The pole-removed Dedekind zeta function of every number field is entire,
has nonzero value at one and satisfies the extended Riemann hypothesis.
The right half-plane equality determines the entire function uniquely. -/
def CriticalLine : Prop :=
  ∀ (K : Type) [Field K] [NumberField K],
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧
      (∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → g s = 0 → s.re = 1 / 2)

end RH.OpenAIERH -- PORT: their namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/-!
# Corollary 1.2: strip divisors of Hecke and Artin L-functions

These statements include
existence of the meromorphic continuations to ℂ, with the Euler products
at Re s > 1 (taken to define the L-functions there). We formulate the
results also with any finite set of factors omitted.

* `HeckeCriticalStrip`: For all finite-order Hecke characters over any number
  field, every zero of the Hecke L-function in the open critical strip
  is on the critical line. We use the idèlic definition: continuous
  characters on the idèles trivial on the principal idèles.
* `ArtinCriticalStrip`: For every finite-dimensional complex representation
  of the Galois group of a finite Galois extension of number fields,
  every zero **or pole** of the Artin L-function in the open critical
  strip is on the critical line.

We work with meromorphic functions in normal form (value 0 assigned
at poles; true value at removable singularities). This way we have
uniqueness as functions. We express the conclusion directly: analytic
and nonzero at all off-line points in the strip.

All number fields and representations in universe `Type`, as for the
critical-line statement `CriticalLine`.
-/

-- PORT: their `@[expose] public section` (module system) dropped

noncomputable section

namespace RH.OpenAIERH -- PORT: their namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- Nonzero prime ideal of a number field. -/
abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

/-- The Euler product, optionally omitting any finite set of factors,
and meromorphic continuation. Here `D` gives the denominators, i.e.,
the Euler factors are `(D v s)⁻¹`. -/
structure IsLFunction (D : FinitePrime K → ℂ → ℂ) (S : Finset (FinitePrime K))
    (L : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn L Set.univ
  euler (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L s)
  ne (s : ℂ) (hs : 1 < s.re) : L s ≠ 0

/-- No zero or pole in the open strip off the critical line. -/
def RegularOffCriticalLine (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → AnalyticAt ℂ L s ∧ L s ≠ 0

/-! ## Hecke -/

/-- The idèle group, units in the adèle ring. -/
abbrev Ideles (K : Type) [Field K] [NumberField K] := (AdeleRing (𝓞 K) K)ˣ

/-- Data of a finite-order Hecke character.

As the domain is a group, the image of the character lands automatically
in the nonzero complex numbers. -/
structure HeckeCharacter (K : Type) [Field K] [NumberField K] where
  character : Ideles K →ₜ* ℂ
  principal (x : Kˣ) : character (Units.map
    (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) = 1
  finite_order : ∃ n : ℕ, 0 < n ∧ ∀ x, character x ^ n = 1

/-- Include the multiplicative group of the local field into the idèles. -/
def ideleSingle (v : FinitePrime K) : (v.adicCompletion K)ˣ →* Ideles K :=
  Units.map {
    toFun := fun x =>
      (1, RestrictedProduct.mulSingle (HeightOneSpectrum.adicCompletionIntegers K) v x)
    map_one' := Prod.ext rfl (RestrictedProduct.mulSingle_one _ v)
    map_mul' := fun _ _ => Prod.ext (one_mul _).symm (RestrictedProduct.mulSingle_mul _ v _ _) }

/-- Trivial on the local units. -/
def IsUnramifiedAt (χ : HeckeCharacter K) (v : FinitePrime K) : Prop :=
  ∀ x : (v.adicCompletion K)ˣ, Valued.v x.val = 1 → χ.character (ideleSingle v x) = 1

/-- The genuine Euler denominators, for *every* choice of uniformizer
(local valuation written multiplicatively, a uniformizer having
valuation `WithZero.exp (-1 : ℤ)`). -/
structure HasHeckeEulerFactors (χ : HeckeCharacter K) (D : FinitePrime K → ℂ → ℂ) : Prop where
  exists_uniformizer (v : FinitePrime K) :
    ∃ x : (v.adicCompletion K)ˣ, Valued.v x.val = WithZero.exp (-1 : ℤ)
  formula (v : FinitePrime K) (x : (v.adicCompletion K)ˣ)
    (h : Valued.v x.val = WithZero.exp (-1 : ℤ)) (s : ℂ) :
    D v s = if IsUnramifiedAt χ v then
      1 - χ.character (ideleSingle v x) * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1

/-- Hecke part of Corollary 1.2. -/
def HeckeCriticalStrip : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L

/-! ## Artin -/

section

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Invariants of the inertia subgroup. -/
def inertiaInvariants (ρ : Representation ℂ Gal(F/K) V)
    (w : FinitePrime F) : Submodule ℂ V :=
  Representation.invariants (ρ.comp (w.asIdeal.inertia Gal(F/K)).subtype)

variable [IsGalois K F]

/-- Euler denominators via determinant on inertia invariants. This
requires the formula (and existence of the restriction of `ρ g`) for
every choice of prime and arithmetic Frobenius element. -/
structure HasArtinEulerFactors (ρ : Representation ℂ Gal(F/K) V) (D : FinitePrime K → ℂ → ℂ) :
    Prop where
  exists_prime (v : FinitePrime K) : ∃ w : FinitePrime F, w.asIdeal.LiesOver v.asIdeal
  exists_frobenius (w : FinitePrime F) : ∃ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal
  formula (v : FinitePrime K) (w : FinitePrime F) (hw : w.asIdeal.LiesOver v.asIdeal)
    (g : Gal(F/K)) (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    ∃ h : ∀ x ∈ inertiaInvariants ρ w, ρ g x ∈ inertiaInvariants ρ w, ∀ s : ℂ,
      D v s = LinearMap.det
        (1 - ((v.asIdeal.absNorm : ℂ) ^ (-s)) • (ρ g).restrict h)

end

/-- Artin part of Corollary 1.2. -/
def ArtinCriticalStrip : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧ RegularOffCriticalLine L

end RH.OpenAIERH -- PORT: their namespace OAI.NumberTheory.ExtendedRiemannHypothesis
