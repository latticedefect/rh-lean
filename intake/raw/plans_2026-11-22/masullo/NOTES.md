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

**The golden door, written** (Tom: "yeah more to solve his gaps").
- `GoldenDedekind.lean` (namespace `RH.MasulloGolden`), built by `build_golden.sh`, output `GoldenDedekind.out`. It has no errors
  and no `sorry`, and all 4 theorems are on `[propext, Classical.choice, Quot.sound]`.
- `chi5_isPrimitive`: `χ₅` is primitive (conductor divides `5`, `χ₅ ≠ 1`).
- `analyticAt_zetaL`: `ζ · L(χ₅)` is analytic off `1`.
- `golden_dedekindZeta_zeros_re`: Masullo's `DedekindZetaZerosOnLine` in its own shape at `K = ℚ(√5)`, from `EveryCharacter`.
  - The identity theorem for meromorphic functions on `ℂ ∖ {1}` makes any continuation `f` agree with `ζ · L(χ₅)` near each
    point.
  - A zero of `ζ · L(χ₅)` in the strip is a zero of `ζ` or of `L(χ₅)`.
- `golden_dedekindZeta_zeros_re_of_vWin_hyps`: the same from the outside proof's two inputs.

## His unrepaired gaps against what we have

`ERRATA.md`, section "Where no repair is known yet": 22 rows, read in full, together with the full entries I277, F158, I314,
I341, I351 and M25.
- **Nothing in the record or in Alpöge's tree** for 20 of them. Searched: `Schauder` and `Markushevich` (0 on both sides),
  `LF-space` (0), and `Nuclear`; ours are Dwork's p-adic Frobenius operators, Alpöge's are rank-weight bounds, neither is
  nuclear spaces.
  - Theorem 5.2.1.1(1): strictness of the S-local θ-quotients.
  - Lemma 5.3.1.5: closed embeddings.
  - Theorem 5.4.1.1: lifting principal parts.
  - Theorem 6.3.2.1(1): the gluing, and division by the outside Euler product.
  - Theorem 7.1.2.3: convergence of the separately indexed series.
  - Theorems 7.3.1.2, 7.3.1.6 and 7.3.3.4: ranges and Schauder bases.
  - Theorems 7.4.1.1, 7.4.2.1 and 7.4.3.1: nuclearity, and archimedean jets.
  - Theorem 7.5.0.1: transfer of the basis.
  - Theorems 10.2.1.1 and 10.2.2.1: the spectral Markushevich bases.
  - Theorem 11.1.2.1: strictness and density.
  - Proposition 11.2.0.1 and Theorem 11.2.0.2: the orbital bases.
  - Proposition 12.2.2.2(2): the shell weights.
  - §12.3: the missing section (M25).
- **Not closable by known mathematics.**
  - I277: a uniform upper bound on the full strip index would bound the multiplicities of the ζ zeros. That is open even with
    RH, and here with GRH, known.
  - F158 is refuted: closely spaced simple zeros (Bui–Conrey–Young) rule out normalized primal vectors.
  - I314 needs trace-norm estimates through clusters of zeros.
  - These need the argument restructured, not a lemma.
- **Half of I341 and I351 has a tool in Alpöge's tree.**
  - The tool is `GlobalTheory.TraceDiagonal.trace_eq_integral_diagonal`
    (`Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsCompOfIsTraceClass.lean`). For `ν` finite on `X`, `s : X → Y`
    a measurable embedding into a σ-compact, second-countable pseudo-metric Borel space, `T` trace class on `L²(ν)`, and `k`
    continuous on `Y × Y` with `T φ = ∫ k(s x, s y) φ(y) dν` a.e., the diagonal is integrable and `trace T = ∫ k(s x, s x) dν`.
  - That is the "diagonal trace identity" the entries ask for, if Masullo's smoothened operator `M_ρ A(φ) P` is trace class with
    a continuous kernel on a finite measure (his input weight).
  - Still missing:
    - that it is trace class with a continuous kernel;
    - finiteness of his weighted measure on the idele class group;
    - the removal of the cutoff.
  - Not tested: his tree is on Lean `v4.36.0`, Alpöge's on its own pin and ours on `v4.33.1`; it would need a port (not started).
