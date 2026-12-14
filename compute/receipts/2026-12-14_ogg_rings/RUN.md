# ogg_rings — 2026-12-14

Tom: "we might need to use the generalizaiton past the brandt matrix it was a good guide but we have other more gernal
methods now", then "the rings". `ogg_shtuka` (same day) counts the flip on the supersingular `j`'s. This run states
Ogg in the rings themselves, the endomorphism rings of the supersingular curves, with no Brandt matrix and no `j`.

**The objects.**
- `B = B_{p,∞}`, the definite quaternion algebra ramified at `p` and `∞`.
- Fix a maximal order `O`. Its right ideal classes `I₁ … I_n` are the supersingular curves `E_i` up to isomorphism, and the
  left order `O_L(I_i)` is the endomorphism ring `End(E_i)` (Deuring).
- A supersingular `E` has `j(E) ∈ 𝔽_p` exactly when `End(E)` contains an element `x` with `x² = −p`, the Frobenius. One
  way: Frobenius over `𝔽_p` has trace 0 and degree `p`. The other: an endomorphism of degree `p` of a supersingular curve
  factors through Frobenius, so `E ≅ E^{(p)}`.
- So Ogg's condition (every supersingular `j` in `𝔽_p`, the shtuka's flip trivial) reads: **every one of the rings
  contains `√−p`**.

A quick test, run before this proposal (not a receipt): for `5 ≤ p < 600`, the number of left orders containing a
trace-zero element of reduced norm `p` equals `f`, the number of `𝔽_p`-rational supersingular `j`, at every prime. All
`n` contain one exactly at the Monster primes `≥ 5`. A first version of the quick test used `right_order()`, which is
the fixed order `O` for every class, and was discarded.

Earlier runs of the idea: `ogg_shtuka` (same day, the flip on `j`), `flip_pendants` (2026-10-31: class-number-1 CM points
are flip-fixed). No run used the endomorphism rings.

## Proposal (written before the run)
- QUESTION:
  - For every prime `5 ≤ p ≤ 1200`, with `I_i` the right ideal classes of Sage's maximal order in `B_{p,∞}`
    (`BrandtModule(p).right_ideals()`), `R_i = O_L(I_i)`, `r` the number of `i` such that the trace-zero part of `R_i`
    represents `p` under the reduced norm, and `n`, `f` as in `ogg_shtuka` (supersingular `j`, with 0 and 1728):
    - (1) is the number of classes `n`?
    - (2) is `r = f`?
    - (3) is `r = n` exactly at the Monster primes `≥ 5`?
  - (4) For `p ≤ 200`, do the rings fall into types (isomorphism classes of `R_i`, detected by the ternary trace-zero
    form up to equivalence)? Is "contains `√−p`" constant on types? Is the number of types containing `√−p` the number of
    `j` in `𝔽_p`, while each type without it carries a Frobenius-swapped pair?
- HYPOTHESIS: yes to (1)–(3) at every prime. (4) yes; the types without `√−p` number `(n − f)/2`.
- REFUTES: any prime with `r ≠ f`, or `r = n` off the Monster list. Either breaks the ring reading of Ogg (a stop for
  citing it).
- NODES: (none)

## Run
- command: `sage compute/sage/ogg_rings/ogg_rings.sage > compute/receipts/2026-12-14_ogg_rings/log.txt 2>&1` (under
  `/usr/bin/time -l`)
- SageMath 10.9 (2026-05-04), Darwin arm64; git commit at the run `cd4a1a7c5c47bc7aeaa20dd20e6dbca9be8f0421`
- wall time 26.7 s; peak resident memory 0.48 GB
- parameters: `5 ≤ p ≤ 1200` (194 primes); types for `p ≤ 200`
- log: `log.txt`
