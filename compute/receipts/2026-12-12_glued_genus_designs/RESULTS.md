# glued_genus_designs — results (2026-12-12)

VERDICT: positive

| quantity | value |
|---|---|
| E8 inner-product distribution (all 240^2 pairs, <x,y>/2) | {'-1': 240, '-1/2': 13440, '0': 30240, '1/2': 13440, '1': 240} |
| E8 Gegenbauer sums S_k, k = 1..14 | ['0', '0', '0', '0', '0', '0', '0', '1555200', '0', '0', '0', '3951360', '0', '5702400'] |
| E8 strength (exact) | 7 |
| 600-cell inner-product distribution (all 120^2 pairs) | {'1': 120, '-1': 120, '0': 3600, '1/2': 2400, '-1/2': 2400, '1/4*r5 - 1/4': 1440, '-1/4*r5 + 1/4': 1440, '1/4*r5 + 1/4': 1440, '-1/4*r5 - 1/4': 1440} |
| 600-cell Gegenbauer sums S_k, k = 1..14 | ['0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '14400', '0', '0'] |
| 600-cell strength (exact) | 11 |
| Leech inner-product distribution (one row, <x,y>/4) | {'-1': 1, '-1/2': 4600, '-1/4': 47104, '0': 93150, '1/4': 47104, '1/2': 4600, '1': 1} |
| Leech Gegenbauer sums S_k, k = 1..14 | ['0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '348229597716000', '0', '0'] |
| Leech strength (exact) | 11 |
| random-direction strengths (E8, 600-cell, Leech) | [7, 11, 11] |
| Molien series coefficients (invariants), degrees 0..30 | ['1', '0', '1', '0', '1', '0', '1', '0', '1', '0', '1', '0', '14', '0', '14', '0', '14', '0', '14', '0', '35', '0', '35', '0', '60', '0', '60', '0', '60', '0', '91'] |
| harmonic invariants (Molien x (1 - t^2)), degrees 0..30 | ['1', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '0', '13', '0', '0', '0', '0', '0', '0', '0', '21', '0', '0', '0', '25', '0', '0', '0', '0', '0', '31'] |

| check | holds |
|---|---|
| Leech rows have one inner-product distribution | True |
| (a) E8 strength 7, S_8 != 0 | True |
| (a) 600-cell strength 11, S_12 != 0 | True |
| (a) Leech strength 11, S_12 != 0 | True |
| (b) random-direction test gives 7, 11, 11 | True |
| (c) no harmonic invariant in degrees 1..11, one in degree 12 | True |
