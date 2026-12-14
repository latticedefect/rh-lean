# frey_stitch: the Frey curve between abc, Szpiro and the supersingular locus

Tom, 2026-12-14, relayed by the top session: "build the frey curve stitch too". The scope is to stitch abc ↔ Szpiro ↔ the
curves that the shtuka's supersingular places come from, through the Frey curve of `a + b = c`.

The Lean is in the tree at `Vendor/Whole/Dec14/FreyStitch/FreyStitch.lean`, namespace `RH.FreyStitch`. It has 20
theorems, all on the standard axioms (`Axioms.lean`, `axioms.out`). It is built on:
- the FLT tree's `FreyPackage.freyCurve`, `WeierstrassCurve.legendreCurve` and `WeierstrassCurve.hasseInvariant`
  (`Vendor/FLT/Definitions/`);
- `RH.AbcRow` (OpenAI's abc, `../abc_row/`).

## What the record had, read before writing

- **FLT tree.**
  - `FreyPackage` (`a, b, c, p` with `aᵖ + bᵖ = cᵖ`, `p ≥ 5`, `a ≡ 3 mod 4`, `b` even) and its `freyCurve`, the minimal
    model.
  - `freyGaloisRep`, the representation on `p`-torsion.
  - `ModularCurve.ssJSet` and `ssLocus`: supersingular as no `p`-torsion.
  - `ModularCurve.ssJSetHasse`: supersingular as Hasse invariant zero.
  - `legendreCurve`, `hasseInvariant`, and `exists_variableChange_eq_legendreCurve_of_isUnit_two`: every curve with
    `2` a unit is Legendre.
  - Nothing proves anything about the Hasse invariant of a given curve, or that the two notions of supersingular agree.
- **The shtuka.** `RH.GluedGenus.GlobalHolonomy` (`Definitions/Def_U64_GluedGenus.lean`): every Hecke eigensystem of the
  genus is the Frobenius traces of a continuous `ℓ`-adic representation of the absolute Galois group of `ℚ` (`HasGaloisRep`).
- **Alpöge.** `SzpiroConjecture` states Szpiro with explicit constants. Its conductor is his own Ogg/Tate-algorithm
  `conductor` (Kodaira types), and his `OverRationals` is the modified form on `max(|c₄|³, c₆², 1728|Δ|)`.

## Proved

| theorem | statement |
|---|---|
| `freyAB` | the Frey curve `E_{A,B} : y² = x(x − A)(x + B)`, over any commutative ring |
| `freyAB_Δ`, `freyAB_c₄` | `Δ = 16 (AB(A + B))²`, `c₄ = 16 (A² + AB + B²)` |
| `legendreCurve_eq_freyAB` | the FLT tree's Legendre curve is `E_{1, −t}` |
| `freyCurve_eq` | **the FLT tree's `freyCurve P` is `E_{aᵖ, bᵖ}`** after `x = 4x', y = 8y' + 4x'` |
| `freyCurve_Δ`, `freyCurve_c₄` | `Δ(freyCurve P) = (abc)^{2p} / 2⁸`, `c₄ = a^{2p} + aᵖbᵖ + b^{2p}` |
| `c₄_cube_bounds` | `1728 C⁶ ≤ |c₄(E_{A,B})|³ ≤ 4096 C⁶` for `C = A + B` |
| `abc_iff_freySzpiro` | **OpenAI's `Conjecture` ⇔ `FreySzpiro`**: `|c₄(E_{A,B})|³ ≤ K rad(ABC)^{6+ε}` for every `ε`, some `K` |
| `freySzpiro`, `freyDiscSzpiro` | both hold, since OpenAI's abc holds; the second is `|Δ(E_{A,B})| ≤ K rad(ABC)^{6+ε}` |
| `freyPackage_p_bounded` | with abc, the FLT tree's Frey packages exist only for `p` below some `N` |
| `hasse_freyAB` | **the FLT tree's `hasseInvariant q (E_{A,B}) = 4ᵐ Σ_{i ≤ m} C(m,i)² (−A)^{m−i} Bⁱ`**, `q` odd, `m = (q−1)/2` |
| `hasse_legendre` | for Legendre's curve, `(−4)ᵐ Σ C(m,i)² tⁱ`: the classical Deuring polynomial |
| `freyAB_hasse_eq_zero_iff` | mod an odd prime `ℓ`: Hasse invariant of the Frey curve `= 0` ⇔ `ℓ ∣ deuring ((ℓ−1)/2) A B` |

In `FreySzpiro`, the radical `rad(ABC)` stands where the conductor stands in Szpiro.

## Quick test (`scratch/deuring_check.py`, `.out`)

Eight Frey triples were checked at every prime `5 ≤ ℓ < 300` not dividing `2ABC`. The two tests compared are:
- `ℓ ∣ deuring`, the criterion proved above;
- `a_ℓ = 0` by point count, i.e. supersingular.

They agree at **474/474**. Supersingular primes found:

| triple | supersingular primes `< 300` |
|---|---|
| `1 + 8 = 9` | 7, 47, 191 |
| `2 + 3 = 5` | 7, 31, 71 |
| `3 + 125 = 128` and `5 + 27 = 32` | 11, 23, 47, 59, 71, 131, 167, 263 (the same list) |

This is a quick test, not a receipt.

## Only stated (hypotheses in the record, used by nothing here)

- Alpöge's `SzpiroConjecture.OverRationals`, which uses his Tate-algorithm conductor and explicit constants.

## Open

- **The conductor.** The FLT tree's Frey curve has conductor `rad(abc)` (it is semistable: multiplicative reduction
  exactly at the primes of `abc`). In Lean this needs Tate's algorithm, Alpöge's `conductor`. With it, `FreySzpiro` would
  be Szpiro with the true conductor, and the join to his `OverRationals` would follow.
- **Hasse ⇔ supersingular.** Deuring's theorem: Hasse invariant zero ⇔ no `ℓ`-torsion. It would join `ssJSetHasse` to
  `ssJSet` / `ssLocus`, the supersingular places. The quick test above checks it on Frey curves.
- **GlobalHolonomy.**
  - The Frey curve's Frobenius traces `a_ℓ = ℓ + 1 − #E(𝔽_ℓ)` come from its `ℓ`-adic Tate module: the `HasGaloisRep 2`
    that GlobalHolonomy asks of an eigensystem. The FLT tree has only the mod-`p` piece, `freyGaloisRep`.
  - Modularity puts those traces in a weight-2 Hecke eigensystem of level `rad(abc)`.
  - Ribet's level lowering finds that eigensystem on the supersingular points mod each prime of multiplicative reduction.
  - None of this is in Lean.
