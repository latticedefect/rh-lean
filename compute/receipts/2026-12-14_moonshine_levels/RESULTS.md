# moonshine_levels — results (2026-12-14)

VERDICT: MIXED

(A), (D) and (E) came out as the proposal said. (B)–(C) held at 61 of the 64 levels where both sides exist. At the other
3 levels the failure is the Conway–Norton label the proposal assumed (`X₀(N)⁺ ↔ class NA`). It is not the reading: at
each of the three, another class of order `N` matches exactly.

## (A) The shtuka's flip at composite level is Aricheta's count

All 270 pairs `(N, p)` hold, with `N ∈ {2, 3, 5, 6, 7, 10, 11, 13}` and primes `p ∤ N` up to 150. The Brandt matrix
at `p` on `BrandtModule(p, N)` (the supersingular points of `X₀(N)` mod `p`) is an involution, and
`(n − f)/2 = genus X₀(Np)⁺ᵖ − genus X₀(N)`.

Examples, as `(p: n, f, (n − f)/2)`, each equal to the genus difference:
- at `N = 2`: `37: 9, 1, 4` and `47: 12, 10, 1`;
- at `N = 6`: `7: 6, 0, 3`, so Frobenius fixes no supersingular point;
- at `N = 10`: `47: 70, 0, 35`.

So the record's flip at level `N` (`RH.OggShtuka`, on `ssGenus p K N …`, through Čerednik–Drinfeld) is Aricheta's
`Q_p(X₀(N))`. Its odd sector is the `p`-new forms of level `Np` with `w_p = +1`.

## (B)–(C) The composite Rosetta: the shtuka's rationality primes are the Monster's centralisers

64 levels `N ≤ 120` have `X₀(N)⁺` of genus 0. 49 has no Monster class.

At every one of them, `R_N` (the primes `p ∤ N` with `X₀(Np)⁺` of genus 0, i.e. the flip on `X₀(N)⁺` trivial) is the
set of primes `p` for which the centraliser of some class of order `N` contains a Fricke element of order `p`. The
three label cases:

| N | R_N | P_{NA} | classes whose `P_C = R_N` |
|---|---|---|---|
| 16 | ∅ | {3} | 16B, 16C |
| 28 | ∅ | {3} | 28B, 28C, 28D |
| 33 | {2} | ∅ | 33B |

At 28 the literature names the class: Le Bruyn (arXiv:1804.04127) lists 28A as `28|2+` and 28B as `28+`, and 28B is a
match here. For 16 and 33 the label was not checked against Conway–Norton's table (gwern.net/doc/math/1979-conway.pdf).

Further results:
- No prime in any `R_N` has `Np > 119`, the Monster's largest element order. The shtuka never sees more than the
  Monster.
- Some levels have several matching classes (12A/12F, 20A/B, 18A–E, 24A–J, …). The run reports them and does not decide
  among them.
- The computed `R_N` agree with every entry of Aricheta's Appendix A that the reading of the paper reached: `2+, 3+, 4+, 5+,
  6+, 7+, 8+, 9+, 10+, 11+, 12+, 13+, 14+, 15+, 17+, 19+, 20+, 21+, 22+, 23+, 25+, 26+, 27+, 29+, 31+, 33+, 35+, 47+, 55+`.
  The run adds `39+: {2}`, which that reading did not reach.

## (D)

- `N ≤ 120` with `X₀(N)⁺` of genus 0 and no Monster class of order `N`: only 49. The paper's `X₀(49)+49` is one of
  three non-monstrous genus-zero quotients.
- Monster element orders `N` with `X₀(N)⁺` of positive genus: 40, 48, 52, 57, 68, 84, 88, 93, 104. Their moonshine
  groups are not of the form `N+`.

## (E)

`R_1` is the 15 Monster primes, and `P_{1A}` is the prime support of `|M|`.

## What it says

The shtuka's Frobenius at its own prime, read at level `N` on the full Atkin–Lehner quotient, is trivial exactly at the
primes `p` where the Monster's class of order `N` commutes with a Fricke element of order `p`. At level 1 that is Ogg.
At composite levels it is the Monster's centralisers: e.g. 2A's centraliser `2.B` gives `R_2`, the odd primes of the
Baby Monster.
