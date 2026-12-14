# ogg_rings — results (2026-12-14)

VERDICT: POSITIVE

All four questions came out as the proposal said, at all 194 primes `5 ≤ p ≤ 1200`. No refutation.

- **(1)** The right ideal classes of the maximal order number `n`, the supersingular `j`'s (0 and 1728 included), at
  every prime.
- **(2)** The number of endomorphism rings `R_i = O_L(I_i)` that contain a square root of `−p` (a trace-zero element of
  reduced norm `p`) is `f`, the number of supersingular `j` in `𝔽_p`, at every prime.
- **(3)** Every ring contains `√−p` exactly at 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71, the Monster primes
  `≥ 5`. Ogg, read in the rings: `p` divides the Monster's order exactly when every supersingular endomorphism ring
  contains its own Frobenius.
- **(4)** For `p ≤ 200` the rings fall into types (the trace-zero ternary form up to equivalence):
  - "contains `√−p`" is constant on each type;
  - the types with it number `f`, one curve each;
  - the types without it number `(n − f)/2`, two curves each: a Frobenius-swapped pair `j, j^p`.

  At 37: 2 types, one with `√−37` (`j = 8`), one without (the pair). At 67: 4 types, 2 with and 2 without.

So the flip-odd sector of the shtuka at its own prime has a basis indexed by the ring types that do not contain `√−p`,
each giving the vector `e_j − e_{j^p}`.

The Lean side is in `RH.OggShtuka` (the flip on the general genus). The rings are not in Lean.
