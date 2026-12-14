# moonshine_levels — 2026-12-14

Tom: "run the composite level moonshine test yes explore what we have already to connect". `ogg_shtuka` (same day) put
Ogg on the shtuka at level 1. The flip lemmas of `RH.OggShtuka` hold at every level `N` (`Tp_eq_one_iff`,
`exists_flipOdd_iff` on `ssGenus p K N …`). This run asks whether the shtuka's flip at composite levels sees the Monster
beyond its prime factors.

**The literature (read before this proposal).** V. M. Aricheta, "Supersingular elliptic curves and moonshine", SIGMA 15
(2019) 007, arXiv:1809.07421:
- **Theorem 1.1.** Let `X = X₀(N)+e,f,…` (the quotient by Atkin–Lehner involutions at exact divisors) and `p ∤ N`. Then
  `½ Q_p(X) = genus(X^p) − genus(X)`, where:
  - `Q_p(X)` is the number of supersingular points of `X` mod `p` not defined over `𝔽_p`;
  - `X^p = X₀(Np)+p,e,f,…`.

  So `p` has the rationality property (the flip is trivial) exactly when `genus X^p = genus X`.
- **Theorem 1.3.** For a monstrous `X`, `p` has the property exactly when the centraliser in the Monster of the class
  `C(X)` contains a Fricke element of order `p` (an element of class `pA`).

This run computes both sides from data and does not take the paper's tables as input:
- the flip from Brandt modules (the record's Čerednik–Drinfeld dictionary at level `N`);
- genera from modular symbols;
- the Monster side from the Monster's character table in GAP: class orders, power maps, centraliser sizes.

The one label taken from the literature is Conway–Norton's: the class of `X₀(N)⁺` is ATLAS `NA` (GAP's `"Na"`). The run
tests it rather than assuming it, by reporting every class of order `N` whose centraliser set matches.

Earlier runs of the idea: `ogg_shtuka` and `ogg_rings` (same day, level 1). `compute/INDEX.md` has no run at composite
level or on moonshine (searched moonshine, Monster, hauptmodul, genus zero).

## Proposal (written before the run)
- QUESTION:
  - (A) The shtuka's flip at composite level. For `N ∈ {2, 3, 5, 6, 7, 10, 11, 13}` and every prime `p ∤ N`, `p ≤ 150`:
    - is the Brandt matrix at `p` on `BrandtModule(p, N)` (the supersingular points of `X₀(N)` mod `p`) an involution
      with trace `f`?
    - is `(n − f)/2 = genus X₀(Np)⁺ᵖ − genus X₀(N)` (Theorem 1.1 for `X = X₀(N)`)?
  - (B) For every `N ≤ 120`: the genus of `X₀(N)⁺`, the quotient by all Atkin–Lehner involutions. For every `N` with
    genus 0: `R_N = {p ∤ N : genus X₀(Np)⁺ = 0}`, computed for `Np ≤ 500`.
  - (C) The Monster side, from GAP's table of `M`:
    - `F_p` is the class `pa` and its algebraic conjugates of order `p`.
    - For every class `C` of order `N`, `P_C = {p ∤ N : some class x of order Np has x^α = C and x^β ∈ F_p}`, with
      `α ≡ 1 mod N`, `α ≡ 0 mod p` and `β ≡ 0 mod N`, `β ≡ 1 mod p`. This is the centraliser of `C` containing a Fricke
      element of order `p`.
    - Is `R_N = P_{Na}` for every `N` with `X₀(N)⁺` of genus 0 for which `Na` exists?
    - Which other classes of order `N` also match?
  - (D) Which `N ≤ 120` have `X₀(N)⁺` of genus 0 but no class of order `N` in the Monster? Which Monster element orders
    `N` have `X₀(N)⁺` of positive genus?
  - (E) For `N = 1`, is `R_1` the 15 Monster primes, and is `P_{1a}` the prime support of `|M|`?
- HYPOTHESIS:
  - (A) yes at every `(N, p)`.
  - (B)–(C) `R_N = P_{Na}` at every `N` with `X₀(N)⁺` of genus 0 and `Na` in the Monster.
  - (D) `N = 49` is genus 0 without an element of order 49, and possibly a few others. The paper names `X₀(49)+49` as one
    of three non-monstrous genus-zero quotients.
  - (E) yes.
- REFUTES:
  - any failure in (A): the shtuka's flip at level `N` would not be Theorem 1.1's count, which breaks the composite-level
    dictionary;
  - any `N` with `R_N ≠ P_{Na}`: either the composite Rosetta reading or the Conway–Norton label fails there, and the run
    reports which;
  - a prime in `R_N` with `Np > 119`: no Monster element has that order, so the shtuka would see more than the Monster.
- NODES: (none)

## Run
- command: `sage compute/sage/moonshine_levels/moonshine_levels.sage > compute/receipts/2026-12-14_moonshine_levels/log.txt 2>&1`
  (under `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04) with GAP's character table library (the table of `M`), Darwin arm64; git commit at the run
  `a94089ce2b40ea2ee7e90367be7ea8483d513b77`
- wall time 280 s; peak resident memory 12.8 GB (the modular symbols to level 500 and GAP)
- parameters: (A) 270 pairs `(N, p)`; (B) `N ≤ 120`, genera of `X₀(M)⁺` for `M ≤ 500`; (C) all 194 classes of `M`
- log: `log.txt`
