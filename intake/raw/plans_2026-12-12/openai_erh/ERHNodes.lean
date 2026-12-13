import Vendor.Whole.Dec12.OpenaiErh.ERHDefs
import OAI.NumberTheory.ExtendedRiemannHypothesis.Main
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip
import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# OpenAI's extended Riemann hypothesis: the nodes

Their statements, on their definitions (`ERHDefs.lean`), taken as the specification:
- `dedekindZeta_criticalLine : CriticalLine`, their Theorem 1.1;
- `heckeCriticalStrip_of_criticalLine` and `artinCriticalStrip_of_criticalLine`, their Corollary 1.2 from Theorem 1.1;
- `heckeOfDirichlet : HeckeOfDirichlet`, ours: every Dirichlet character has an idèlic finite-order Hecke character of `ℚ`
  with the same Euler factors at the primes not dividing the modulus.

Their `exists_heckeLFunction` and `exists_artinLFunction` are closed from the nodes as their `Main.lean` closes them. The doors
to our roots are in `ERHDoors.lean`, `GoldenDoor.lean` and `RootCheck.lean`.
-/

set_option autoImplicit false

namespace RH.OpenAIERH

open NumberField IsDedekindDomain

/-- For every modulus `N ≠ 0` and every Dirichlet character `χ` mod `N`, every zero of Mathlib's `L(χ, s)` in the open
strip `0 < Re s < 1` has `Re s = 1/2`. On the proof path: it gives the GRH root (`generalizedRH_of_dirichletCriticalLine`)
and, at the character mod `1`, `RiemannHypothesis`; it follows from `HeckeCriticalStrip` and `HeckeOfDirichlet`
(`dirichletCriticalLine_of_heckeCriticalStrip`). -/
def DirichletCriticalLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- For every modulus `N ≠ 0` and every Dirichlet character `χ` mod `N` there is a finite-order Hecke character `ψ` of `ℚ`
(their idèlic `HeckeCharacter ℚ`) whose Euler denominators, as fixed by `HasHeckeEulerFactors`, are
`1 − χ(p) p^{-s}` at every prime `v = (p)` of `𝓞 ℚ` with `p` prime to `N` (`p = N(v)`). On the proof path: it carries
their `HeckeCriticalStrip` at `K = ℚ` to `DirichletCriticalLine`. -/
def HeckeOfDirichlet : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), ∃ ψ : HeckeCharacter ℚ,
    ∀ D : FinitePrime ℚ → ℂ → ℂ, HasHeckeEulerFactors ψ D → ∀ (v : FinitePrime ℚ) (s : ℂ),
      IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) →
        D v s = 1 - χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)

/-- `CriticalLine`, their `dedekindZeta_criticalLine` (Theorem 1.1), applied from their proof in the `OAIPort` library. -/
theorem dedekindZeta_criticalLine : CriticalLine :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.dedekindZeta_criticalLine

/-- `CriticalLine` gives `HeckeCriticalStrip`, their `heckeCriticalStrip_of_criticalLine` (Corollary 1.2, Hecke part),
applied from the `OAIPort` library. On the proof path: it carries the Dedekind node to every finite-order Hecke `L`-function, hence to the GRH root. -/
theorem heckeCriticalStrip_of_criticalLine (h : CriticalLine) : HeckeCriticalStrip :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.heckeCriticalStrip_of_criticalLine h

/-- `CriticalLine` gives `ArtinCriticalStrip`, their `artinCriticalStrip_of_criticalLine` (Corollary 1.2, Artin part),
applied from the `OAIPort` library. Not on a route to our roots. -/
theorem artinCriticalStrip_of_criticalLine (h : CriticalLine) : ArtinCriticalStrip :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.artinCriticalStrip_of_criticalLine h

/-- Open node: `HeckeOfDirichlet`, the Dirichlet–Hecke correspondence over `ℚ` in the form the door to
`DirichletCriticalLine` needs. -/
theorem heckeOfDirichlet : HeckeOfDirichlet := by sorry

section Main

open scoped Classical

/-- Their `exists_heckeLFunction`, statement as in their `Main.lean`: for every finite-order Hecke character, omitting any
finite set of Euler factors gives a continuation analytic in the strip with all strip zeros on the critical line. -/
theorem exists_heckeLFunction :
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L :=
  heckeCriticalStrip_of_criticalLine dedekindZeta_criticalLine

/-- Their `exists_artinLFunction`, statement as in their `Main.lean`: for every finite-dimensional Artin representation,
omitting any finite set of Euler factors gives a continuation with all strip zeros and poles on the critical line. -/
theorem exists_artinLFunction :
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      RegularOffCriticalLine L :=
  artinCriticalStrip_of_criticalLine dedekindZeta_criticalLine

end Main

end RH.OpenAIERH
