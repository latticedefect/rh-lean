# zeta_ladder — results (2026-12-14)

VERDICT: positive

| quantity | value |
|---|---|
| max rel. error, riemannZeta(-1..-23) against mpmath (60 digits) | 0 |
| even k <= 2000 with numerator of zeta(1-k) = +-1 | [2, 4, 6, 8, 10, 14] |
| abs(B_16), abs(B_18) (the growth bound starts at 18) | ['3617/510', '43867/798'] |
| dim S_k at k = 12, 16, 18, 20, 22, 24 | [1, 1, 1, 1, 1, 2] |
| a_k(2) of the normalised cusp form, k = 12, 16, 18, 20, 22 | [-24, 216, -528, 456, -288] |
| 1 + 2^(k-1) - a_k(2) | {12: '2073 = 3 * 691', 16: '32553 = 3^2 * 3617', 18: '131601 = 3 * 43867', 20: '523833 = 3 * 283 * 617', 22: '2097441 = 3^3 * 131 * 593'} |
| (k, p, l) with a_k(p) != 1 + p^(k-1) mod l, k = 12..22, p < 200 | [] |
| Leech theta E12 - (65520/691) Delta, q^0..q^4 | ['1', '0', '196560', '16773120', '398034000'] |
| irregular primes below 200 (Kummer) | [37, 59, 67, 101, 103, 131, 149, 157] |

| check | holds |
|---|---|
| (a) bTable = B'_0..B'_100 (Sage) | True |
| (a) zetaNumTable = numerators of zeta(1-k), k = 2..100 even | True |
| (b) zetaNeg_values, k = 2..32 | True |
| (b) riemannZeta_neg_odd_values within 1e-50 | True |
| (c) regular rungs to 2000 are 2, 4, 6, 8, 10, 14 | True |
| (c) abs(B_k) > k for even 18 <= k <= 2000 | True |
| (c) 2m 63^(2m) < 2 (2m)! 10^(2m), 9 <= m <= 1000 | True |
| (c) the growth inequality fails at m = 8 (so 9 is where it starts) | True |
| (g) zeta(1-k) = -1/12 only at k = 2, 14 (k <= 2000) | True |
| (d) dim S_k = floor(k/12) - [k = 2 mod 12], even k <= 240 | True |
| (d) S_k = 0 iff numerator +-1, even k <= 240 | True |
| (e) breaks_primes: numerators k = 12..32 are the stated signed products | True |
| (e) every stated factor is prime | True |
| (f) a_k(2) = tau(2), 216, -528, 456, -288 | True |
| (f) breaks_eisenstein_two: 3*691, 9*3617, 3*43867, 3*174611, 27*77683 | True |
| (f) Eisenstein congruence at every prime p < 200, k = 12..22 | True |
| (f) k = 24..32: every prime of N_k divides charpoly(T_2) at 1 + 2^(k-1) | True |
| (g) B_8 = B_4 = -1/30 | True |
| (g) 2/zeta(-3) = 240 = 1/zeta(-7); 2/zeta(-7) = 480 | True |
| (g) E_4, E_8 q^1 coefficients 240, 480 | True |
| (g) E_12 coefficients = (2/zeta(-11)) sigma_11(n), n = 1..4 | True |
| (g) 196560 = (2/zeta(-11))(1 + 2^11 - tau(2)) = 3*65520 = 72*2730 = 240*7*9*13 | True |
| (g) primes of 196560 = primes of 2730 = den B_12 = {2,3,5,7,13} | True |
| (g) primes p with p-1 | 12 are 2, 3, 5, 7, 13 | True |
| (g) den B_k = prod_{p-1 | k} p, even k <= 100 | True |
| (g) Siegel mass numerator (rank 24) = 691 N12 N16 N18 N20 N22 | True |
| (g) 37 is the smallest irregular prime; 37 divides num B_32 | True |

Read: every table entry and stated value of `RH.ZetaLadder` agrees with Sage. The regular rungs (numerator of ζ(1 − k)
equal to ±1) are 2, 4, 6, 8, 10, 14 up to k = 2000, as the Lean proves for every k; they are the weights with no cusp
form (k ≤ 240 here, every k in the Lean). The cited Eisenstein congruence holds at every prime p < 200 for the weights
12 to 22 and, at p = 2, for every prime of the numerator at weights 24 to 32 (dimension 2 from 24 on: the check is on
charpoly(T₂)). 37 is the smallest irregular prime; 236364091 (weight 24) is 103 · 2294797.
