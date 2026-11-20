# secondDiff_control — results

VERDICT: positive

By the registered rule: (1) at `δ = 0`, `G ≤ 1` for both `γ`; (2) `G > 1` in all eight configurations with `G_P ≥ 2.5`;
(3) `G` does not decrease with `δ` at either `γ`. `ζ` alone reproduces run b of `2026-11-19_secondDiff_primes`
(`G = 0.2133/0.2882 = 0.7400`).

`G` = band maximum of the second difference along `2 log 2` (over `D`) on `[11, 16.09]` divided by that on `[1.53, 6)`;
`G_P` the same for the planted term alone; planted amplitude `0.05·Q(0)`.

| γ | δ | band max [·, 6) | band max [11, ·) | G | G_P |
|---:|---:|---:|---:|---:|---:|
| — | (ζ alone) | 0.2882 | 0.2133 | 0.7400 | — |
| 20 | 0 | 0.3342 | 0.2456 | 0.7349 | 1.000 |
| 20 | 0.05 | 0.3410 | 0.3376 | 0.9899 | 1.654 |
| 20 | 0.10 | 0.3490 | 0.5510 | 1.5788 | 2.730 |
| 20 | 0.15 | 0.3582 | 1.0273 | 2.8677 | 4.508 |
| 20 | 0.20 | 0.3690 | 2.0918 | 5.6695 | 7.441 |
| 20 | 0.30 | 0.5124 | 9.8173 | 19.1584 | 20.408 |
| 30 | 0 | 0.2979 | 0.2187 | 0.7341 | 1.000 |
| 30 | 0.05 | 0.3080 | 0.2829 | 0.9187 | 1.650 |
| 30 | 0.10 | 0.3197 | 0.4436 | 1.3874 | 2.714 |
| 30 | 0.15 | 0.3363 | 0.8683 | 2.5822 | 4.479 |
| 30 | 0.20 | 0.3957 | 1.8545 | 4.6865 | 7.422 |
| 30 | 0.30 | 0.5879 | 9.4259 | 16.0344 | 20.377 |

## Reading (written after the run; the verdict above is the registered rule's)
- The band-growth reading used in `2026-11-19_secondDiff_primes` sees an off-line-shaped term of amplitude `0.05·Q(0)` once
  `δ ≥ 0.10` (`β ≥ 0.6`) on `S ≤ 16.09`: `G` crosses 1 between `δ = 0.05` and `0.10` at both heights, and approaches the
  planted-only `G_P` as `δ` grows (19.2 against 20.4 at `δ = 0.3`). At `δ = 0.05` (`β = 0.55`) the term is not seen on this range
  (`G = 0.99`, `0.92`): `ζ`'s own background (band maxima 0.29, 0.21) hides a growth of 1.65.
- So the first receipt's finding (no band growth on `ζ`'s data up to `10⁸`, every ratio within 0.29 of the bound RH gives) rules
  out, on this range and at this amplitude, off-line-shaped terms with `δ ≥ 0.10`; it says nothing about smaller `δ` or smaller
  amplitudes, and the amplitude is set by hand, not computed from a zero.
