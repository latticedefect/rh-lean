# secondDiff_primes — results

VERDICT: inconclusive

By the registered rule: clauses 1–3 of H hold (no ratio above 1 in runs a, b, c; no band growth past `S = 11` at any step;
run a equal to the quick test at every printed digit); clause 4 fails (control d: the 2 log 2 band maximum past `S = 11` is
1.58 times that on `[0, 6)`, not more than 2). The refutation (a ratio above 1) did not occur.

| run | a | N | S range | Q(0) | D | max \|Q\|/Q(0), bands [0.15,2) [2,5) [5,8) [8,11) [11,14) [14,·) |
|---|---|---|---|---:|---:|---|
| a | 1/8 | 3·10⁷ | 0.14 – 14.88 | 1058392.503251 | 2344088.305713 | 0.2209 0.2864 0.1729 0.1690 0.1453 0.1563 |
| b | 1/8 | 10⁸ | 0.14 – 16.09 | 1058392.503251 | 2344088.305713 | 0.2209 0.2864 0.1729 0.1690 0.1453 0.1624 |
| c | 1/16 | 10⁸ | 0.08 – 16.14 | 10285190.201108 | 22388705.889161 | 0.1175 0.1626 0.1248 0.1139 0.1132 0.1179 |
| d (b + planted) | 1/8 | 10⁸ | 0.14 – 16.09 | 1058392.503251 | 2447834.582230 | 0.1990 0.3337 0.2670 0.2916 0.3057 0.3784 |

Second differences, maximum over the band divided by the reference (`D` for the step 2 log 2, `4Q(0)` otherwise), bands
`[0, 6)` / `[6, 11)` / `[11, ·)`, and where the overall maximum sits:

| step | run a | run b | run c | control d |
|---|---|---|---|---|
| 2 log 2 | 0.2882 / 0.1993 / 0.1728 (S 2.95) | 0.2882 / 0.1993 / 0.2133 (S 2.95) | 0.1781 / 0.1162 / 0.1184 (S 4.67) | 0.3490 / 0.3622 / 0.5510 (S 15.88) |
| 2 log 3 | 0.1480 / 0.1181 / 0.1063 (S 2.84) | 0.1480 / 0.1181 / 0.1063 | 0.0826 / 0.0607 / 0.0753 (S 2.83) | 0.1488 / 0.1169 / 0.1084 |
| 1 | 0.1207 / 0.1042 / 0.0819 (S 2.84) | 0.1207 / 0.1042 / 0.0966 | 0.0868 / 0.0708 / 0.0709 (S 4.67) | 0.1164 / 0.1378 / 0.1364 |
| 0.5 | 0.1525 / 0.1185 / 0.0860 (S 2.95) | 0.1525 / 0.1185 / 0.0860 | 0.0852 / 0.0676 / 0.0830 (S 2.83) | 0.1966 / 0.1883 / 0.3059 |
| 0.1 | 0.1675 / 0.1343 / 0.0941 (S 2.95) | 0.1675 / 0.1343 / 0.1074 | 0.0871 / 0.0625 / 0.0755 (S 2.83) | 0.2008 / 0.1689 / 0.2314 |

Pole moments of `p`: `1.8·10⁻¹¹` (a = 1/8), `3.5·10⁻¹¹` (a = 1/16); `∫A e^{r/2}`: `−4.6·10⁻¹³`, `9.1·10⁻¹³`. Prime powers:
1858718 up to `3·10⁷`, 5762859 up to `10⁸`.

## Reading (written after the run; the verdict above is the registered rule's)
- On `ζ`'s data up to `10⁸` (`x ≤ 8·10⁶`) the door's input holds with every ratio at most 0.29, for two pieces and five steps,
  and no step's band maximum past `S = 11` exceeds its maximum on `[0, 6)`; the largest second differences sit at
  `S ≈ 2.8 … 4.7` (`x ≈ 17 … 107`), the small primes.
- The control's planted term (`0.05·Q(0)·e^{0.1S} cos(20S)`) grows the 2 log 2 maximum from 0.349 to 0.551 and `|Q|/Q(0)` from
  0.199 to 0.378 across the range, the growth an off-line zero at `β = 0.6` adds, but less than the registered factor 2: at
  `δ = 0.1` over `S ≤ 16` the planted factor `e^{0.1·13} ≈ 3.7` is diluted by `ζ`'s own background. The threshold was set too
  high for this range; a rerun with a larger `δ`, a longer range or a threshold fixed from the planted term alone would decide
  the control. This run does not.
- Under RH `Q(S) = Σ_γ m_γ |p̂(γ)|² cos(γS)` up to the trivial-zero term, an almost periodic function: its maximum over all `S` is
  `Q(0)`, reached only over very long ranges, so the ratios here are not a uniform margin.
