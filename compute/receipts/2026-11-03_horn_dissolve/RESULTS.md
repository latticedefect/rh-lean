# horn_dissolve -- results (2026-11-03)

VERDICT: positive

Positive by the registered rule (V1-V4 pass; C1, C2, C3, C4 hold), **with two caveats that change what "positive" means** (read before quoting): (a) registered C3 does not discriminate dissolution from the PSL2(Z) law itself (its ratio is below 1 at every n, including n = 7; section 4), so the evidence that counts is the n-dependence of D_n, the parity split and the zero-window statistic (sections 4-6); (b) the cusp forms of PSL2(Z) do **not** dissolve: all 31 Maass eigenvalues r <= 30, even and odd, persist as eigenvalues of Delta(2,3,n) with shift ~ c r^2/n^2 (section 3). What is "new" is the continuous spectrum, arriving as a regular ladder of eigenvalues in the Neumann sector only.

Full tables: `tables.md` (every number below is copied from it). Eigenvalue lists: `eigenvalues.json` (n -> N, D, small-lambda), `maass_psl2z.json`. Criteria: `criteria.json`. Commands, deviations: `RUN.md`; proposal: `proposal.md`.

## 0. What was computable
* Eigenvalues r_j (lambda = 1/4 + r_j^2) of the compact orbifolds Delta(2,3,n)\H, **all r <= 30, both parity sectors**, for n = 7, 8, 9, 10, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256 (14 values; 776 eigenvalues in all, lambda_0 = 0 included), by the method of particular solutions on the (pi/n, pi/2, pi/3) triangle (Neumann = even sector, Dirichlet = odd sector; the orbifold is the double of the triangle). Residual `sigma` of every accepted eigenvalue < 1e-6 (typically 1e-10 to 1e-11).
* The Maass spectrum of PSL2(Z) up to r = 31.06 by Hejhal (11 even, 24 odd), three independent parameter sets, as the reference N_disc^inf.
* The smooth laws (closed forms, integrated numerically): W_n, W_inf, the continuous count M(R) (from mpmath's zeta, cross-checked against `cont_density_split`: max difference 2.2e-16 over r in (0, 31]), Par(R).
* Not computed: n >= 512; r > 30; the hyperbolic terms (no length-spectrum trace formula check); anything certified (float64, no interval arithmetic).

## 1. Validation
| id | result |
|---|---|
| V1 vertex independence | n = 7 and 12, r <= 12, both sectors, expansions about the vertices of order n, 2, 3 (three unrelated bases): identical counts, max \|diff\| 4.1e-11 (n = 7) and 3.7e-9 (n = 12). PASS. (`data/V1.txt`) |
| V2 counting | lambda_0 = 0 found in N, no other eigenvalue with lambda <= 1/4 (scanned in lambda) in either sector; \|N_n(R) - W_n(R)\| <= 1.44 on [2, 24] and <= 1.69 on [2, 30] for all 14 n (limit 2.5). PASS. |
| V3 Hejhal | r_1 = 9.533695261389 vs 9.53369526135 (3.9e-11); three parameter sets agree on all 35 accepted values; \|S_inf\| <= 2.31 on [2, 30] (limit 2.5); cont_density_split numerically 2.2e-16. Recalled values: ten of eleven within 5e-5, the eleventh (20.1055, recalled) is 20.106695 computed (diff 1.2e-3): **the 2e-4 clause fails for one recalled number**; the recalled number is judged wrong (RUN.md deviation 4). PASS with that deviation. |
| V4 refinement | main (kmin 7) vs tail (4x modes and points) on [21, 24]: equal counts, max \|diff\| 2.5e-9 over all n and both sectors. PASS. |

## 2. The counting function is the compact Weyl law, at every n (C1)
S_n(R) = N_n(R) - W_n(R), W_n the closed-form kernel integral (identity term + E_2 + E_3 + E_n). On [2, 24]: max \|S_n\| between 0.76 (n = 7) and 1.44 (n = 192, 256); \|mean S_n\| <= 0.019 for every n. (R <= 30: max \|S_n\| <= 1.69, \|mean\| <= 0.010.) No drift with n. **C1 holds.** So up to n = 256 the sharp counting function sits on the (Lean-visible) kernel with the log n growth built in; nothing at fixed R signals that the hyperbolic term is large in the dissolving regime.

## 3. Cusp forms persist; the eigenvalue shift is c r^2/n^2 (exploratory E2, E2b)
Distance from each Maass r_M (with parity) to the nearest eigenvalue of Delta(2,3,n) in the same sector, n = 256: 0.003 (r_M = 9.53) ... 0.022 (r_M = 27.3), for all 31 r_M <= 30. Scaling the signed shift by n^2/r_M^2:

| n | 9.53 (o) | 13.78 (e) | 17.74 (e) | 20.11 (o) | 24.42 (o) | 28.86 (e) | 29.55 (o) |
|---|---|---|---|---|---|---|---|
| 96 | +2.15 | +1.69 | +1.71 | +1.74 | +1.57 | +1.42 | +1.24 |
| 128 | +2.14 | +1.69 | +1.70 | +1.74 | +1.58 | +1.03 (box state in the way) | +1.21 |
| 192 | +2.14 | +1.69 | +1.71 | +1.73 | +1.58 | +1.37 | +1.20 |
| 256 | +2.14 | +1.69 | +1.71 | +1.73 | +1.59 | +1.38 | +1.19 |

The coefficient is stable to 3 digits across n = 96 ... 256, positive (the compact eigenvalue is above the PSL2(Z) one), decreasing from 2.14 at r = 9.5 to about 1.2 at r = 29.5; medians over the 31 values +1.53 to +1.57. The few outliers (negative or small) are avoided crossings with a box state (n = 96: 23.26 (0.20), 25.83 (0.23); n = 128: 23.26 (-0.53), 27.33 (-1.63); n = 192: 28.53 (-1.08)). The even forms behave like the odd ones. Nothing here dissolves. (Interpretation, assumed and not tested here, from memory of Phillips-Sarnak's golden rule: cusp forms generically dissolve under deformations that keep the cusp and couple to the continuous spectrum at finite strength; here the geometry converges, apparently at rate ~1/n^2 in the shift, and the coupling would go to 0, so the cusp forms stay quasi-modes, the box states threading between them.)

## 4. Dissolution of the continuous spectrum: D_n, and the caveat on C3 (C2, C3, C4)
D_n(R) = N_n(R) - N_disc^inf(R) - B_n^ex(R) = S_n - S_inf, B_n^ex = [W_n - W_inf] + M - Par (c0 = 1/2). D_n^nozeta replaces M by its Gamma part (adds (2/pi) int_0^R Re zeta'/zeta(1+2ir) dr). RMS over R in [6, 24] (and [6, 30]):

| n | 7 | 12 | 24 | 48 | 64 | 96 | 128 | 192 | 256 |
|---|---|---|---|---|---|---|---|---|---|
| RMS D_n | 0.451 | 0.631 | 0.562 | 0.527 | 0.445 | 0.372 | 0.342 | 0.313 | **0.303** |
| RMS D_n^nozeta | 0.699 | 0.810 | 0.773 | 0.750 | 0.691 | 0.642 | 0.626 | 0.608 | 0.601 |
| ratio | 0.646 | 0.779 | 0.728 | 0.702 | 0.644 | 0.580 | 0.545 | 0.515 | 0.504 |
| RMS D_n [6,30] | 0.691 | 0.790 | 0.806 | 0.759 | 0.701 | 0.660 | 0.623 | 0.596 | 0.585 |

* **C2 holds** (RMS D_n <= 0.8 on [6, 24] for all n >= 24; max 0.562; on the unregistered window [6, 30] n = 24 gives 0.806, a hair over). **C4 holds**: max_R \|B^ex - B^lim\| = 0.037 at n = 256 (< 0.05; it is 24.8, 7.2, 3.6, 1.0, 0.26 at n = 7, 16, 24, 48, 96 -- the Lean-proved n >> R closed form is a good model from about n = 100 at R <= 24), and RMS D_256 = 0.303 <= RMS D_24 = 0.562.
* **C3 holds as registered** (ratio < 1 for 5 of the 5 values n >= 64 computed). **Caveat**: the ratio is also below 1 at n = 7 ... 48, where the compact S_n knows nothing of zeta; the reason is that the PSL2(Z) discrete count itself follows the zeta-corrected law better than the Gamma-only law: RMS S_inf = 0.358 with the zeta part of M, 0.629 without (R in [6, 24]). So C3 as registered tests the Weyl law of PSL2(Z), not the dissolution. My registration was confounded; I do not count C3 as evidence for dissolution.
* What does measure dissolution: RMS D_n falls from about 0.55 (n <= 48) to 0.303 (n = 256), and 0.303 is the floor of a perfectly regular ladder (a sawtooth of unit steps has RMS 1/sqrt(12) = 0.289). New states N_n - N_disc at n = 256: 15, 34, 55 at R = 10, 20, 30 against B^ex = 14.51, 33.49, 54.27 and B^lim = 14.51, 33.51, 54.34 (n = 24: 7, 16, 27 against 6.68, 16.28, 25.11).
* Parity split (E5): the continuous spectrum is the Neumann sector's (Eisenstein series are even). The Dirichlet sector tracks the odd Maass spectrum: N^D_n(R) - N^odd_inf(R) is 0 at R = 10, 15, 20, 24, 30 from n = 64 on and is nonzero only in the thin windows [r_M, r_M + shift] (RMS over [6, 24]: 0.313 at n = 64, 0.203 (96), 0.149 (128), 0.097 (192), 0.078 (256); at n = 7 the difference is -1, -3, -6, -11, -19 at those R). Removing it: RMS D_n^{N-sector} = 0.294 at n = 256, 0.299 (192), 0.310 (128), 0.322 (96), 0.381 (64), 0.455 (48); the same without the zeta part: 0.601 (256). So the Neumann box ladder matches the model with zeta to the regular-ladder floor (0.294 against 0.289, excess variance corresponds to RMS ~0.06), and misses by the zeta term's own size (0.52 RMS) without it.
* First box state: r_1(n) = 0.7952 (256), 0.9547 (128), 1.1892 (64), 1.8027 (24): r_1 = pi/log(2n/pi^2) to 0.04% at n = 256, 1% at 128, 3% at 64 (numerical observation only). The N-sector ladder spacing at n = 256 is 0.70-0.74 for r in (1, 6).

## 5. Where the zeta features sit (zero windows, E6)
The model's zeta content is small in the cumulative count: (2/pi) int_0^R Re zeta'/zeta(1+2ir) dr = +0.26, +0.33, +0.57 at R = 10, 20, 30 (RMS 0.52, max 0.79), because the positive Lorentzian at each r = gamma_k/2 (half-width 1/4, content +1) is compensated by the smooth part between zeros. In the 8 windows gamma_k/2 +- 0.3 (k <= 8, gamma_8/2 = 21.66) it adds +2.49 states. Window statistic T_nozeta = (eigenvalues of Delta(2,3,n) in the windows) - (Maass in the windows) - (model without zeta); T_full = T_nozeta - 2.49:

| n | 48 | 64 | 96 | 128 | 192 | 256 |
|---|---|---|---|---|---|---|
| T_nozeta(0) | +6.77 | +6.21 | +4.51 | +3.04 | +2.40 | +2.95 |
| T_full(0) | +4.28 | +3.72 | +2.02 | +0.55 | -0.09 | +0.46 |
| null (windows shifted by 0.5 <= \|delta\| <= 2): mean / sd of T_nozeta | -0.55 / 1.89 | -0.23 / 2.05 | -0.58 / 1.78 | -0.44 / 0.91 | -0.47 / 1.10 | -0.49 / 1.04 |
| (T_nozeta(0) - null mean)/sd | +3.9 | +3.1 | +2.9 | +3.8 | +2.6 | +3.3 |

At n = 192 and 256 the excess at the zeros (+2.40, +2.95) equals the model's +2.49 and the residual T_full is within the null scatter (sd 1.0); at smaller n the excess is larger than the model (the hyperbolic difference is not yet small), converging from above. Significance 2.6 to 3.9 null-sd, but the shifted windows overlap (step 0.1, half-width 0.3), so the null sd is a rough scatter, not an independent-sample estimate. With 13 zeros (windows up to gamma_13/2 = 29.67, which reaches the edge of Rmax) the match is worse (n = 256: +2.73 against +3.72); not tuned. The zeta features are at the sensitivity limit of the sharp-count data (amplitude 0.52 RMS against the 0.29 sampling floor), not strongly resolved.

## 6. Verdict
* Registered rule: V1-V4 pass, C1, C2, C3, C4 hold => **positive**.
* Honest content of the verdict: (i) the compact counting function follows the Weyl-plus-elliptic kernel at all n <= 256 and R <= 30 (no drift); (ii) the continuous spectrum of PSL2(Z) re-appears as a regular ladder in the Neumann sector whose count converges, with the Gamma part and the zeta part of the winding, to within the ladder's own quantisation (RMS 0.294 against 0.289), the zeta part being visible as the difference 0.30 vs 0.60 and as +2.4 to +2.95 extra states in the zero windows at n >= 192; (iii) the Dirichlet sector converges to the odd Maass spectrum; (iv) the cusp forms, odd and even, persist (shift ~1.2-2.1 r^2/n^2); (v) the hyperbolic difference Hyp_n - Hyp_inf is numerically small by n ~ 200 at R <= 24 (D_n at the floor), not proved. It says nothing about primes entering through the closed geodesics: that statement `hypDifference_carries_primes` of TriangleFamily.lean remains conditional.
* Limits: float64; n <= 256; R <= 30; the zero-window significance is modest; c0 = 1/2 was used (S_inf over [6, 24] has mean -0.001 with c0 = 1/2 and +0.249 with c0 = 1/4; over [2, 30] the means are -0.208 and +0.042; the data do not decide c0).

## 7. Suggested LIVE_PROOF.md section 8 line (not edited here)
2026-11-03 horn_dissolve (`compute/receipts/2026-11-03_horn_dissolve/`, POS by the registered rule, with a confounded C3): eigenvalues of the (2,3,n) orbifolds r <= 30 for 14 values n = 7 ... 256 (method of particular solutions, validated three ways), against the Maass spectrum of PSL2(Z) (Hejhal). The compact counting function sits on the Weyl+elliptic kernel at every n (|mean S_n| <= 0.02); as n grows the Neumann sector fills with a regular ladder (box states, first r_1 ~ pi/log(2n/pi^2)) whose count matches N_disc + the Gamma+zeta winding to the ladder's quantisation floor (RMS 0.30 vs 0.29; without the zeta part 0.60), with the zeta bumps visible as +2.4..2.95 states in the windows gamma/2 +- 0.3 at n >= 192 (2.6-3.9 null-sd, overlapping windows); the Dirichlet sector converges to the odd Maass spectrum (count difference zero off thin windows from n = 64, RMS 0.078 at n = 256), and ALL 31 Maass eigenvalues r <= 30, even and odd, persist with shift +c r^2/n^2, c = 2.14 -> 1.2: the cusp forms do not dissolve, the continuous spectrum arrives. Registered C3 was confounded (ratio < 1 already at n = 7: the PSL2(Z) count itself follows the zeta-corrected law). Nothing about the primes in Hyp_n - Hyp_inf.
