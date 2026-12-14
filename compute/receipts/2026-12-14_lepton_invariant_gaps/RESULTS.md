# lepton_invariant_gaps — results (2026-12-14)

VERDICT: negative

No rule of the fixed grammar gives any lepton mass ratio within 1% at the thesis's levels, and no rule gives mμ/mₑ and
mτ/mₑ together. The null shows a hit would have meant something: over the 216 comparisons the expected number of chance
hits is 0.015 at 1% (0.0022 at 0.1%), and the joint chance rate for a random triple of prime levels in [101, 601] is 0.

| level (lepton) | q | cusp modes | min gap | max gap | mean | geometric mean | Π gaps |
|---|---|---|---|---|---|---|---|
| 197 (e) | 2 | 16 | 0.729 | 5.629 | 3.125 | 2.578 | 3.80e6 |
| 263 (μ) | 2 | 22 | 0.497 | 5.571 | 3.045 | 2.414 | 2.62e8 |
| 349 (τ) | 2 | 28 | 0.203 | 5.601 | 3.000 | 2.345 | 2.31e10 |
| 197 (e) | 3 | 16 | 0.588 | 7.352 | 3.875 | 3.174 | 1.06e8 |
| 263 (μ) | 3 | 22 | 0.726 | 7.220 | 3.909 | 3.232 | 1.61e11 |
| 349 (τ) | 3 | 28 | 0.878 | 7.300 | 4.000 | 3.397 | 7.43e14 |

Closest rules: mμ/mₑ by Π gaps at q = 2, 69.1 (−67%); mτ/mₑ by √(Π gaps) at q = 3, 2649 (−24%); mτ/mμ by √(Π gaps) at
q = 2, 9.38 (−44%).

Family B (the shtuka's rungs): the rank-24 over rank-16 spectral gap is `(1 + p¹¹ + τ(p))/(1 + p + p² + p³)`, exactly 135
at p = 2 and 4435 at p = 3. No power k ∈ {±½, ±1, ±2} of either is within 1% of a lepton ratio (closest: 4435 against
mτ/mₑ = 3477, +28%).

Why it fails, structurally: under Ramanujan every gap at a prime of degree q lies in the window
`[(√q − 1)², (√q + 1)²]` (`RH.BoostRotation.gap_eq`), so the ratio of any two single gaps is at most
`((√q + 1)/(√q − 1))² = coth²(η/2)`: 33.97 at q = 2, 13.93 at q = 3. The lepton ratios 206.8 and 3477 are outside that
range at every q ≥ 2. Only products of many gaps reach them, and a product over the cusp grows with the number of classes
(`(N − 1)/12`), not with anything mass-like. A mass hierarchy from gaps would need gaps at different primes q, fixed by
the theory in advance; that family was not part of this grammar and was not run.
