# Masullo's GRH formalization against what we have (2026-11-22)

Tom: "do we have the answer for this guy", "https://github.com/mccorvie/riemann-masullo/tree/main/RiemannMasullo", "or what we
have".

**Source.** `mccorvie/riemann-masullo`: a community Lean 4 formalization (v4.36.0) of A. M. Masullo's unrefereed draft *The Music
of the Primes*, which claims GRH for the Hecke `L`-functions of every number field.
- **Read:** `README.md`, `Statements.lean`, `Challenge.lean`, `Main.lean` and the file tree.
- **Not read:** the library files, `ERRATA.md` (about 660 entries) and the paper. The project's own status is taken from its
  README.
- **Its status, from the README.**
  - The §1.4.3 uniform bound is false as printed, with a counterexample for the trivial rational character.
  - The trace formula (Theorem 12.5.1.1) rests on 22 steps with no known repair.
  - §12.3 is a heading.
  - Chapter 13 does not state the main theorem.
  - Comparator rejects `Main.lean` (`sorryAx`).

**Its seven targets (`Statements.lean`, Mathlib only), against the record.**

| Target | What we have |
|---|---|
| `riemannHypothesis`, `RiemannZetaZerosOnLine`, `DirichletLNonvanishingRightOfHalf`, `DirichletLZerosOnLine`, `PrimitiveDirichletLZerosOnLine` | Copied verbatim from the Alpöge Comparator challenge. Alpöge's proof gives them; this repository reaches the same statements through `RH.AlpoTopShape.everyCharacter_of_vWin_hyps` (`RH.AlpoClose.EveryCharacter`). |
| `DedekindZetaZerosOnLine` (every number field) | Only the golden field. `RH.Golden…dedekindZeta_eq` (`Vendor/Whole/Nov08/GoldenResidue.lean`): `ζ_{ℚ(√5)}(s) = ζ(s) L(s, χ₅)` for `Re s > 1`. With GRH this puts the strip zeros of `ζ_{ℚ(√5)}` on the line, once the continuation is identified (identity theorem, not written). Every abelian field factors the same way (Kronecker–Weber), but that is not in our Lean. Non-abelian fields (`ℚ(∛2)`, whose `ζ_K = ζ · L(s, ρ)` with `ρ` 2-dimensional) are out of reach of Dirichlet GRH. |
| `HeckeLZerosOnLine` (every number field, every unitary Hecke character) | Only finite-order characters of `ℚ`. In Alpöge's tree, `GroundTheory/GlobalFields/AnalyticClassNumber/DirichletHeckeCorrespondence.lean` (`bijective_toFiniteOrder`) matches the finite-order Hecke characters of `ℚ` with the primitive Dirichlet characters, on his own `HeckeCharacter ℚ`, not Mathlib's `HeckeCharacter (𝓞 K) K`. Nothing for other fields or for infinite-order characters. |

**Masullo's own argument** (adelic θ-functions, idelic zeta functions, the trace formula) does not occur in the record: `Masullo`
has 0 hits. Nothing here bears on the gaps the project lists.

**Door that could be written** (not written): `DedekindZetaZerosOnLine` at `K = ℚ(√5)`, from `EveryCharacter` and
`dedekindZeta_eq`, with the identity theorem for meromorphic functions to identify any continuation with `ζ · L(χ₅)`.
