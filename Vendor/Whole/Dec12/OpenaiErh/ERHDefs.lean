import OAI.NumberTheory.ExtendedRiemannHypothesis.Rational
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.EulerFactors

/-!
# OpenAI's ERH definitions, read from the port

Each name below is OpenAI's own definition (`OAI.NumberTheory.ExtendedRiemannHypothesis`, built in the tree by the port's
lean_lib `OAIPort`) under the record's namespace `RH.OpenAIERH`, as an `abbrev` with the same arguments. So the record's
nodes (`ERHNodes`) and doors (`ERHDoors`) state their hypotheses about the port's types, and the port's theorems
(`critical_line_of_comparison`, the strip theorems of `LFunction.CriticalStrip`) apply to them by `exact`.
-/

noncomputable section

namespace RH.OpenAIERH

open NumberField IsDedekindDomain

/-- OpenAI's `CriticalLine`: for every number field, the pole-removed Dedekind zeta function is entire, nonzero at one,
equal to `(s − 1) ζ_K(s)` for `Re s > 1`, and its zeros in the open strip have real part `½`. -/
abbrev CriticalLine : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine

/-- OpenAI's finite primes of a number field. -/
abbrev FinitePrime (K : Type) [Field K] [NumberField K] := OAI.NumberTheory.ExtendedRiemannHypothesis.FinitePrime K

variable {K : Type} [Field K] [NumberField K]

/-- OpenAI's `IsLFunction`: the Euler product with denominators `D`, omitting the factors in `S`, and its meromorphic
continuation `L`. -/
abbrev IsLFunction (D : FinitePrime K → ℂ → ℂ) (S : Finset (FinitePrime K)) (L : ℂ → ℂ) : Prop :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.IsLFunction D S L

/-- OpenAI's `RegularOffCriticalLine`. -/
abbrev RegularOffCriticalLine (L : ℂ → ℂ) : Prop :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.RegularOffCriticalLine L

/-- OpenAI's idèles. -/
abbrev Ideles (K : Type) [Field K] [NumberField K] := OAI.NumberTheory.ExtendedRiemannHypothesis.Ideles K

/-- OpenAI's finite-order Hecke characters. -/
abbrev HeckeCharacter (K : Type) [Field K] [NumberField K] :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCharacter K

/-- OpenAI's inclusion of a local unit group into the idèles. -/
abbrev ideleSingle (v : FinitePrime K) : (v.adicCompletion K)ˣ →* Ideles K :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.ideleSingle v

/-- OpenAI's `IsUnramifiedAt`. -/
abbrev IsUnramifiedAt (χ : HeckeCharacter K) (v : FinitePrime K) : Prop :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.IsUnramifiedAt χ v

/-- OpenAI's Hecke Euler factors. -/
abbrev HasHeckeEulerFactors (χ : HeckeCharacter K) (D : FinitePrime K → ℂ → ℂ) : Prop :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.HasHeckeEulerFactors χ D

/-- OpenAI's `HeckeCriticalStrip`: every zero in the open strip of every finite-order Hecke `L`-function is on the
critical line. -/
abbrev HeckeCriticalStrip : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.HeckeCriticalStrip

section

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- OpenAI's inertia invariants. -/
abbrev inertiaInvariants (ρ : Representation ℂ Gal(F/K) V) (w : FinitePrime F) : Submodule ℂ V :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.inertiaInvariants ρ w

variable [IsGalois K F]

/-- OpenAI's Artin Euler factors. -/
abbrev HasArtinEulerFactors (ρ : Representation ℂ Gal(F/K) V) (D : FinitePrime K → ℂ → ℂ) : Prop :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.HasArtinEulerFactors ρ D

end

/-- OpenAI's `ArtinCriticalStrip`: every zero in the open strip of every Artin `L`-function is on the critical line. -/
abbrev ArtinCriticalStrip : Prop := OAI.NumberTheory.ExtendedRiemannHypothesis.ArtinCriticalStrip

end RH.OpenAIERH
