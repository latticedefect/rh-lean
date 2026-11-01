# ricci_levels — results (2026-10-31)

VERDICT: negative

| quantity | value |
|---|---|
| P1 (golden pair on core, golden levels with surgery) | NEG |
| P2 (CM vertices shed) | MIXED |
| golden levels with surgery | [23, 107, 167, 191, 199] |
| golden levels without surgery | [67] |
| levels run / dropped | 51 / [] |
| levels with surgery (all) | 37 of 51 |
| CM vertices shed / CM vertices (levels with surgery) | 40 / 42 = 0.9523809523809523 |
| all vertices shed / all vertices (same levels) | 92 / 636 = 0.14465408805031446 |
| shed vertices that are pendants / CM / total | 59 / 40 / 92 |
| core sizes equal to 12 | [167, 151, 157] |
| Schur fixed point max |z - 3| (control identity) | 9.769962616701378e-15 |

## Golden levels

| p | n | steps | dead edges | component sizes | golden core mass | median other cusp | min other cusp | CM (weight) | shed | shed pendants | Schur z* |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 23 | 3 | 2000 | [[1, 2]] | [2, 1] | 0.5408163265306124 | None | None | [(0, 2), (2, 3)] | [2] | [2] | 3.0 |
| 67 | 6 | 2000 | [[2, 3]] | [6] | 1.0 | 1.0 | 1.0 | [(0, 2)] | [] | [] | None |
| 107 | 10 | 2000 | [[5, 6], [7, 8]] | [9, 1] | 1.0 | 0.7536097024003976 | 0.4905156141116253 | [(0, 2), (8, 3)] | [8] | [8] | 2.9999999999999982 |
| 167 | 15 | 2000 | [[0, 1], [2, 11], [7, 8], [9, 12]] | [12, 1, 1, 1] | 1.0 | 0.6612531057325468 | 0.3664336218343735 | [(0, 2), (11, 3)] | [0, 11, 12] | [0, 11, 12] | 3.000000000000002 |
| 191 | 17 | 2000 | [[0, 1], [2, 6], [14, 16]] | [15, 1, 1] | 1.0 | 0.7365131419661629 | 0.4760795925853764 | [(0, 2), (6, 3)] | [0, 6] | [0, 6] | 2.9999999999999996 |
| 199 | 17 | 2000 | [[0, 1], [4, 5], [6, 11], [12, 13], [14, 15]] | [15, 1, 1] | 0.8160919540229885 | 0.9407497121094593 | 0.4367642661858852 | [(0, 2)] | [0, 11] | [0, 11] | 3.0 |

## Controls

| p | n | dead | component sizes | CM | CM shed | shed | shed pendants |
|---|---|---|---|---|---|---|---|
| 47 | 5 | 0 | [5] | [0, 3] | [] | [] | [] |
| 53 | 5 | 1 | [5] | [4] | [] | [] | [] |
| 59 | 6 | 0 | [6] | [0, 5] | [] | [] | [] |
| 61 | 5 | 1 | [5] | [] | [] | [] | [] |
| 71 | 7 | 0 | [7] | [0, 6] | [] | [] | [] |
| 73 | 6 | 1 | [6] | [] | [] | [] | [] |
| 79 | 7 | 1 | [7] | [0] | [] | [] | [] |
| 83 | 8 | 1 | [8] | [0, 7] | [] | [] | [] |
| 89 | 8 | 1 | [8] | [0] | [] | [] | [] |
| 97 | 8 | 1 | [8] | [] | [] | [] | [] |
| 101 | 9 | 0 | [9] | [5] | [] | [] | [] |
| 103 | 9 | 1 | [9] | [0] | [] | [] | [] |
| 109 | 9 | 3 | [8, 1] | [] | [] | [0] | [] |
| 113 | 10 | 4 | [8, 1, 1] | [0] | [0] | [0, 1] | [0] |
| 127 | 11 | 5 | [8, 1, 1, 1] | [0] | [0] | [0, 9, 10] | [0] |
| 131 | 12 | 5 | [8, 1, 1, 1, 1] | [0, 6] | [0, 6] | [0, 1, 6, 11] | [0, 6, 11] |
| 137 | 12 | 6 | [10, 1, 1] | [0] | [0] | [0, 1] | [0] |
| 139 | 12 | 6 | [9, 1, 1, 1] | [0] | [0] | [0, 1, 10] | [0, 10] |
| 149 | 13 | 4 | [11, 1, 1] | [12] | [12] | [10, 12] | [12] |
| 151 | 13 | 3 | [12, 1] | [0] | [0] | [0] | [0] |
| 157 | 13 | 3 | [12, 1] | [] | [] | [12] | [12] |
| 163 | 14 | 2 | [13, 1] | [0] | [0] | [0] | [0] |
| 173 | 15 | 6 | [11, 1, 1, 1, 1] | [14] | [14] | [9, 11, 12, 14] | [12, 14] |
| 179 | 16 | 3 | [14, 1, 1] | [0, 13] | [0, 13] | [0, 13] | [0, 13] |
| 181 | 15 | 8 | [11, 1, 1, 1, 1] | [] | [] | [5, 9, 12, 13] | [13] |
| 193 | 16 | 4 | [14, 1, 1] | [] | [] | [3, 8] | [] |
| 197 | 17 | 11 | [11, 1, 1, 1, 1, 1, 1] | [16] | [16] | [0, 1, 2, 3, 6, 16] | [16] |
| 211 | 18 | 3 | [16, 1, 1] | [0] | [0] | [0, 1] | [0] |
| 223 | 19 | 5 | [17, 1, 1] | [0] | [0] | [0, 5] | [0, 5] |
| 227 | 20 | 6 | [16, 1, 1, 1, 1] | [0, 15] | [0, 15] | [0, 1, 11, 15] | [0, 11, 15] |
| 229 | 19 | 5 | [18, 1] | [] | [] | [16] | [16] |
| 233 | 20 | 10 | [14, 1, 1, 1, 1, 1, 1] | [0] | [0] | [0, 1, 2, 3, 4, 11] | [0] |
| 239 | 21 | 3 | [19, 1, 1] | [0, 10] | [0, 10] | [0, 10] | [0, 10] |
| 241 | 20 | 6 | [18, 1, 1] | [] | [] | [0, 1] | [0] |
| 251 | 22 | 7 | [18, 1, 1, 1, 1] | [0, 15] | [0, 15] | [0, 1, 15, 21] | [0, 15, 21] |
| 257 | 22 | 5 | [19, 1, 1, 1] | [0] | [0] | [0, 20, 21] | [0, 21] |
| 263 | 23 | 4 | [21, 1, 1] | [0, 19] | [0, 19] | [0, 19] | [0, 19] |
| 269 | 23 | 5 | [20, 1, 1, 1] | [18] | [18] | [17, 18, 19] | [18, 19] |
| 271 | 23 | 6 | [21, 1, 1] | [0] | [0] | [0, 15] | [0, 15] |
| 277 | 23 | 0 | [23] | [] | [] | [] | [] |
| 281 | 24 | 2 | [23, 1] | [0] | [0] | [0] | [0] |
| 283 | 24 | 3 | [22, 1, 1] | [0] | [0] | [0, 23] | [0, 23] |
| 293 | 25 | 5 | [22, 1, 1, 1] | [24] | [24] | [14, 22, 24] | [14, 24] |
| 307 | 26 | 7 | [23, 1, 1, 1] | [0] | [0] | [0, 1, 24] | [0, 24] |
| 311 | 27 | 3 | [24, 1, 1, 1] | [0, 26] | [0, 26] | [0, 24, 26] | [0, 24, 26] |

## Post-run analysis of the recorded data (data/levels.json; no new computation; verdict unchanged)

Shed rate by (CM, pendant) over the 37 levels with surgery (pendant = simple degree ≤ 1 in the original graph):

| CM (monodromy weight 2 or 3) | pendant | shed / vertices |
|---|---|---|
| yes | yes | 40 / 42 |
| yes | no | — (0 vertices: every CM vertex at these levels is a pendant) |
| no | yes | 19 / 19 |
| no | no | 33 / 575 |

- P2's enrichment (CM shed 95 % against 14.5 % for all vertices) is the pendant effect: every CM vertex is a pendant, and
  pendants are shed whether CM or not (19 / 19 non-CM pendants shed). The data cannot separate CM from pendant, because
  no CM non-pendant vertex occurs. Same conclusion as the thesis's receipt 237 ("topology first, arithmetic second").
  The two CM vertices kept: 23 vertex 0 and 107 vertex 0 (both pendants).
- P1: the golden pair is entirely on the core at 107, 167, 191 (core mass 1.000, against a median other cusp vector of
  0.75, 0.66, 0.74), and also at 251 (outside the registered golden list; ker(B² + B − I) has dimension 4 there; core
  mass 1.000 against a median of 0.63). It is not at 199 (0.816, below the median 0.941: 18 % of the golden mass sits on
  the shed vertex 11) or at 23 (0.541; n = 3, so the cusp space is the golden pair itself, and the "core" is 2 vertices).
  67: no surgery (one dead edge inside a cycle).
- 107, 167, 191 are exactly the golden levels with ε = −1 (B(p) = −I on the golden pair, rank 1; `phi_spiral` receipt);
  23, 67, 199 are the ε = +1 ones. Observed after the run, not registered: on the three ε = −1 levels the golden pair is
  entirely on the core; on the three ε = +1 levels it is not or there is no surgery.
- Core size 12 occurs at 151, 157 and 167 (no pattern registered).
- The flow did not meet the 1e−8 stopping rule at any level in 2000 steps (dead edges keep shrinking by the floor
  factor, so their relative change never falls); the thesis's 236h has the same rule. The dead/live weight separation
  is recorded per level in data/levels.json (`max_dead_w`, `min_live_w`).
- P3 control: the Schur fixed point is 3 to 1e−14 at every level with surgery, as the determinant identity forces.
