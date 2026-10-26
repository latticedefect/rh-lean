# dh_control -- results (2026-10-25)

VERDICT: positive
The instrument detects off-line zeros within its reach (Epstein controls on the generic span; Davenport-Heilbronn on a span centred on its first off-line zero; the box count everywhere to height 130). It does NOT detect them beyond the span's frequency reach (the standard spans give kappa(Q_DH) = 0 = no information, not evidence of zeros on the line), it does not certify the absence of off-line zeros (kappa = 0 or 1 on a span is only consistent with RH, never a proof), and the targeted span was chosen knowing the zero.

The verdict line is computed by `verdict()` in compute/sage/dh_control.py from the json outputs in this folder (criteria = the proposal's "blind" conditions; run as `python3 compute/sage/dh_control.py --verdict-only compute/receipts/2026-10-25_dh_control`). Checks:

| check | ok | detail |
|---|---|---|
| baselines kappa (60 digits, cosine span): zeta 1, zeta_K 1, L(eta) 0, L(chi_-4)L(chi_5) 0, L(chi_-4) 0, all N | yes | {46: {'zeta': 1, 'eta': 0, 'zK20': 1, 'L2_20': 0, 'chi-4': 0}, 185: {'zeta': 1, 'eta': 0, 'zK20': 1, 'L2_20': 0, 'chi-4': 0}, 463: {'zeta': 1, 'eta': 0, 'zK20': 1, 'L2_20': 0, 'chi-4': 0}} |
| Epstein c = 1/2: kappa(Q) = 2 at every N (baseline zeta_K 1) | yes | {46: 'Q 2 / W 1', 185: 'Q 2 / W 1', 463: 'Q 2 / W 2'} |
| Epstein c = 3: kappa(Q) >= 2 at every N | yes | {46: 'Q 6 / W 5', 185: 'Q 7 / W 6', 463: 'Q 7 / W 6'} |
| DH on the standard cosine span: kappa = baseline 0 (no information, first off-line zero is above the span's reach) | yes | {46: 0, 185: 0, 463: 0} |
| DH targeted span at 85.7: one negative square at N = 185, 463 with chi_-4 positive on the identical span | yes | {46: 'n- 0, lowest 0.414, chi_-4 n- 0', 185: 'n- 1, lowest -1.627, chi_-4 n- 0', 463: 'n- 1, lowest -2.949, chi_-4 n- 0'} |
| specificity: baselines chi_-4, L(chi_-4)L(chi_5), zeta have no negative square at any centre 20..110, any N | yes | hf_scan_N*.json |
| specificity: DH has no negative square for centres <= 80 (no off-line zero covered) | yes | hf_scan_N*.json |
| box count: DH has exactly 2 off-line pairs below 130, N_box - N_line = 4 | yes | pairs 2, excess 4.0 |

Caveats in one place (from the agent's list below): targeted span chosen knowing the zero; single quadrature level at 60 digits for N = 185, 463; no zero lists for zeta_K and L(chi_-4)L(chi_5); the register's DH exponent claim ("R(1/2) ~ N^0.31, exponent about 0.81") was not run; wall time about 75 minutes on a loaded machine; the run was packaged without rerunning (RUN.md).

Tables beside this file: tables.md, zero_tables.md, hf_table.md (also inside the agent's text). Data: the json files listed in RUN.md.

## The agent's RESULTS.md, verbatim

# RESULTS: off-line-zero controls for the window instrument (2026-10-25)

Directory: /private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_dh_control/ (proposal.md written first; nothing in /Users/tomblackburn/Developer/rh-lean or /new-physics modified; nothing installed; sage 10.9 `sage -python`).

## Verdict (TEST, with numbers)

The window instrument is not blind to off-line zeros, but its reach is set by the span's frequency resolution, and the standard spans cannot see the Davenport-Heilbronn zeros at all.
* Epstein control B (c = 1/2, F = (Z_1 + Z_2/2)/2, first off-line pair 0.8338 + 15.407i, delta = 0.334): on the cosine span at N = 46, 185, 463 (60 digits) kappa(Q) = 2 and n-(W = Q + Pole) = 1 (N = 463: W shows a second, tiny -1.5e-21 eigenvalue, single quadrature level, uncertified), against zeta_K (same Gamma factor, conductor 20, c = 1) kappa(Q) = 1, n-(W) = 0 at the same three N, and L(chi_-4)L(chi_5) kappa = 0. The negative direction is the off-line pair: for its eigenfunction the explicit-formula zero side is 0.5275 (line zeros, >= 0) + (-0.6225) (off-line pair 15.407, of which -0.6312) = -0.0950 = the eigenvalue -0.0950. The 6-function thesis span does not see this pair (kappa(Q) = 1, W >= 0). Control B with c = 3 (20 off-line pairs below 100, first 1.875 + 3.66i) is seen everywhere: kappa(Q) = 6, 7, 7 (cosine, 60 digits), 3, 3, 3 (thesis), n-(W) = 5, 6, 6 resp. 3, 2, 2.
* Davenport-Heilbronn (control A): below height 130 there are exactly two off-line pairs, 0.80852 + 85.69935i (delta = 0.309) and 0.65083 + 114.16334i (delta = 0.151). Both are far above the reach of the standard spans (highest frequency 2 pi 15/L = 24.6, 18.1, 15.4 for N = 46, 185, 463), so on the standard spans kappa(Q_DH) = 0 = the baseline (L(chi_-4), zeta, ... all as expected): this is no information, not detection. Pointing a 7-function span {cos((omega_c + 2 pi j/L) w) beta, j = -3..3} at the zero (omega_c = 85.7) gives Q_DH one negative square, lowest eigenvalue -1.63 (N = 185) and -2.95 (N = 463), -1.11 (N = 100), while chi_-4, L(chi_-4)L(chi_5), zeta, zeta_K stay positive definite on the identical span; for N = 46 (resolution 1.64, comparable to the 2.6 gap to the neighbouring line zeros) it stays positive (0.41 against 1.32 for chi_-4): not detected. A scan of omega_c over 20..110 finds the negative square only for omega_c in [82, 90] (85.7) and (N = 463) at omega_c = 110 (the 114.16 pair; omega_c = 114.16 gives -0.33 at N = 185 and -0.54 at N = 463 for the delta = 0.15 pair). Attribution at N = 185: the negative eigenvalue -1.627 = line zeros +0.117 + off-line pair -1.745 (explicit formula, passes gate E).
* Box/line count (photon_xi_count method, ported with its grids): DH: all on the line in [0.3, 80], N_box - N_line = 2 in [80, 100] and 2 in [100, 120], exactly the two pairs; the argument-principle strips (adaptive phase) give the same, zeta_K and L(chi_-4)L(chi_5) show no mismatch in [0.5, 40] and zeta_K none in [40, 60] (L(chi_-4)L(chi_5) in [40, 60] first reads N_line = 20 vs N_box = 22 on the 0.05 line grid: a pair of line zeros of the two different factors only 0.036 apart, 41.804/41.840, is missed by the grid; a 0.004 grid gives N_line = 22 = N_box, l2_check.py), Epstein c = 1/2 shows 2 per off-line pair ([10, 20]: N_line = 5, N_box = 7).
So: the box count detects off-line zeros wherever they are (confirmed to 130); the Pontryagin-index window form detects them when the span resolves the zero from its line neighbours (DH delta = 0.31 detected on the targeted span at N >= 100, delta = 0.15 at N >= 185 (not at N = 100); Epstein delta = 0.33 detected on the generic cosine span), and says nothing otherwise. It is not evidence for or against RH that kappa = 1 / 0 for zeta / L(eta): on those spans the first zeros are far above or below the span's resolution.

## Functions and conventions actually used

* DH: f(s) = sum a(n) n^-s, a(n mod 5) = (0, 1, kap, -kap, -1), kap = (sqrt(10 - 2 sqrt 5) - 2)/(sqrt 5 - 1) = 0.284079; f(s) = 5^-s sum_{r=1}^4 a(r) zeta(s, r/5) (mpmath Hurwitz); xi(s) = (5/pi)^(s/2) Gamma((s+1)/2) f(s). Functional equation xi(s) = xi(1 - s) verified at s = 0.3 + 2i, 0.7 + 10.5i, 1.2 + 40i, 2 + 3i to 30 digits (fe_quick.py); f(3) from Hurwitz vs partial Dirichlet sum agree to 1e-13 (truncation). Window data: Gamma_R(s+1), conductor 5: k(tau) = log(5/pi) + Re psi(3/4 + i tau/2), real-space Arch = A0 (psi(3/4) + log(5/pi)) + 2[int_0^L (A0 - A(t)) e^{-3t/2}/(1 - e^{-2t}) dt + A0 sum_k e^{-(3/2+2k)L}/(3/2+2k)], no pole; Lambda_f(n) = coefficients of the formal Dirichlet series -f'/f (recursion), used for 2 <= n < N.
* Control B: F_c = (Z_1 + c Z_2)/2 = ((1+c)/2) zeta_K + ((1-c)/2) L(chi_-4)L(chi_5), K = Q(sqrt -5); identification checked against direct lattice sums at s = 3, c = 3 (1.67195622 vs 1.67195625, lattice truncation 1e-8). Completed Lambda_c(s) = (sqrt 20/2pi)^s Gamma(s) F_c(s), Gamma_C, conductor 20: k(tau) = 2 Re psi(1/2 + i tau) + log(20/4pi^2), pole at s = 1 (same pole term 2 M0 M0^T as zeta). c = 1/2 (F = 0.75 zeta_K + 0.25 L2, A(2) = 1/2) and c = 3 (F = 2 zeta_K - L2, A(2) = 3). Baselines: zeta (Gamma_R(s), q = 1, von Mangoldt), L(eta) (Gamma_C, q = 108, Lambda copied from mp_window.py), zeta_K (c = 1), L(chi_-4)L(chi_5) (c = -1), L(s, chi_-4) (Gamma_R(s+1), q = 4).
* Window forms: exactly mp_window.py / joint_weil.py (copies in this directory: mp_cos_A.py, jw_copy.py): L = log N, beta taper, thesis span (6) and cosine span (16), Q = Arch - Comb, Comb = 2 sum_{2<=n<N} Lambda(n) n^-1/2 A(log n) (complete: A(log n) = 0 for n >= N), generalized eigenvalues against the L2 Gram. Only the archimedean constant/kernel/tail and the Lambda list change. Reproduction of the existing receipts (gate): zeta N = 46 cosine 60-digit lowest eigenvalues -9.8489984 / 4.8622848e-34 (identical to mp_window_46.json), L(eta) 3.0102677e-4, zeta N = 185 1.3e-42, L(eta) N = 185 5.8345623e-10, N = 463 2.0848334e-15 (identical); float64 thesis zeta N = 46 lambda_1 = -9.708, L(eta) 3.938e-4/1.879 (identical to tables.md).
* Gate E (explicit formula, g = cos(pi w/L)^8 cos(omega w), sum over all computed zeros incl. both members beta, 1 - beta of each off-line pair, vs Pole + Arch - Comb from the same code that builds Q). It passes everywhere; the off-line zeros carry most of the zero side when omega sits at one (B c = 3, omega = 3.66: 1.501026 of 1.501043, rel 1.6e-13):

```
zeta   N=46 omega=12.00: zero side (zeros Im<=678) = 2.5639379333e-01 ; Pole+Arch-Comb = 2.5639379333e-01 ; diff = -3.664e-14 ; rel = 1.43e-13 ; (|top-10 band terms| 2.0e-32)
   off-line zeros contribute 0.000000e+00 of the zero side (line zeros: 2.563938e-01)
zeta   N=46 omega=25.00: zero side (zeros Im<=678) = 5.8585748488e-01 ; Pole+Arch-Comb = 5.8585748488e-01 ; diff = 4.174e-14 ; rel = 7.13e-14 ; (|top-10 band terms| 6.3e-33)
   off-line zeros contribute 0.000000e+00 of the zero side (line zeros: 5.858575e-01)
DH     N=46 omega=60.00: zero side (zeros Im<=130) (offline pairs: 2) = 1.4686315400e+00 ; Pole+Arch-Comb = 1.4686324247e+00 ; diff = -8.848e-07 ; rel = 6.02e-07 ; (|top-10 band terms| 1.8e-24)
   off-line zeros contribute 1.204399e-17 of the zero side (line zeros: 1.468632e+00)
DH     N=46 omega=82.00: zero side (zeros Im<=130) (offline pairs: 2) = 1.5364228906e+00 ; Pole+Arch-Comb = 1.5364078239e+00 ; diff = 1.507e-05 ; rel = 9.81e-06 ; (|top-10 band terms| 4.5e-21)
   off-line zeros contribute 9.765460e-02 of the zero side (line zeros: 1.438768e+00)
DH     N=46 omega=85.70: zero side (zeros Im<=130) (offline pairs: 2) = 1.6879564952e+00 ; Pole+Arch-Comb = 1.6879583281e+00 ; diff = -1.833e-06 ; rel = 1.09e-06 ; (|top-10 band terms| 2.8e-20)
   off-line zeros contribute 1.113263e+00 of the zero side (line zeros: 5.746939e-01)
DH     N=185 omega=85.70: zero side (zeros Im<=130) (offline pairs: 2) = 2.5476032934e+00 ; Pole+Arch-Comb = 2.5476016166e+00 ; diff = 1.677e-06 ; rel = 6.58e-07 ; (|top-10 band terms| 1.1e-22)
   off-line zeros contribute 2.097687e+00 of the zero side (line zeros: 4.499163e-01)
DH     N=185 omega=114.20: zero side (zeros Im<=130) (offline pairs: 2) = 2.5951674012e+00 ; Pole+Arch-Comb = 2.5951633611e+00 ; diff = 4.040e-06 ; rel = 1.56e-06 ; (|top-10 band terms| 1.9e-08)
   off-line zeros contribute 2.050946e+00 of the zero side (line zeros: 5.442212e-01)
B0.5   N=46 omega=15.40: zero side (zeros Im<=100) (offline pairs: 11) = 1.8669399958e+00 ; Pole+Arch-Comb = 1.8669399954e+00 ; diff = 3.731e-10 ; rel = 2.00e-10 ; (|top-10 band terms| 3.9e-26)
   off-line zeros contribute 1.116231e+00 of the zero side (line zeros: 7.507094e-01)
B0.5   N=46 omega=30.00: zero side (zeros Im<=100) (offline pairs: 11) = 2.3588850704e+00 ; Pole+Arch-Comb = 2.3589235305e+00 ; diff = -3.846e-05 ; rel = 1.63e-05 ; (|top-10 band terms| 1.4e-24)
   off-line zeros contribute 1.119198e+00 of the zero side (line zeros: 1.239687e+00)
B0.5   N=185 omega=15.40: zero side (zeros Im<=100) (offline pairs: 11) = 2.7059657998e+00 ; Pole+Arch-Comb = 2.7059657998e+00 ; diff = 1.060e-11 ; rel = 3.92e-12 ; (|top-10 band terms| 5.6e-28)
   off-line zeros contribute 2.108089e+00 of the zero side (line zeros: 5.978763e-01)
B3     N=46 omega=3.66: zero side (zeros Im<=100) (offline pairs: 20) = 1.5010432536e+00 ; Pole+Arch-Comb = 1.5010432536e+00 ; diff = 2.438e-13 ; rel = 1.62e-13 ; (|top-10 band terms| 7.2e-26)
   off-line zeros contribute 1.501026e+00 of the zero side (line zeros: 1.676604e-05)
B3     N=46 omega=14.00: zero side (zeros Im<=100) (offline pairs: 20) = 2.8552444779e+00 ; Pole+Arch-Comb = 2.8552444779e+00 ; diff = -7.576e-13 ; rel = 2.65e-13 ; (|top-10 band terms| 9.4e-25)
   off-line zeros contribute 1.906515e+00 of the zero side (line zeros: 9.487295e-01)
B3     N=185 omega=21.00: zero side (zeros Im<=100) (offline pairs: 20) = 4.4898798121e+00 ; Pole+Arch-Comb = 4.4898798140e+00 ; diff = -1.919e-09 ; rel = 4.27e-10 ; (|top-10 band terms| 1.2e-24)
   off-line zeros contribute 3.112566e+00 of the zero side (line zeros: 1.377314e+00)
```

## Zeros

#### DH: zeros with 0 < Im <= 130 (box [-0.45, 1.45] x [0.3, 130])
line zeros (sign changes of the real function on a 0.02 grid, refined): 71; N_box total = 75.000; N_line total = 71; excess = 4.000 = 2 x 2 off-line pairs
first line zeros: 5.0942, 8.9399, 12.1335, 14.4040, 17.1302, 19.3088, 22.1597, 23.3454, 26.0950, 27.9238, 30.1594, 31.9645
| beta | gamma | delta = beta - 1/2 | partner 1-beta |
|---|---|---|---|
| 0.8085171825 | 85.69934849 | 0.308517 | 0.1914828175 |
| 0.6508300806 | 114.16334273 | 0.150830 | 0.3491699194 |
strips with N_box != N_line: [85.3,90.3]: 4 vs 2; [110.3,115.3]: 4 vs 2

#### B0.5: zeros with 0 < Im <= 100 (box [-0.80, 1.80] x [0.5, 100])
line zeros (sign changes of the real function on a 0.02 grid, refined): 83; N_box total = 105.000; N_line total = 83; excess = 22.000 = 2 x 11 off-line pairs
first line zeros: 1.9055, 5.0200, 7.2737, 9.0011, 10.6265, 12.7013, 13.3201, 17.5990, 19.0405, 20.0738, 21.3181, 21.7324
| beta | gamma | delta = beta - 1/2 | partner 1-beta |
|---|---|---|---|
| 0.8338363260 | 15.40727664 | 0.333836 | 0.1661636740 |
| 0.9274767878 | 30.22839092 | 0.427477 | 0.0725232122 |
| 0.7985008261 | 43.77630398 | 0.298501 | 0.2014991739 |
| 0.6034260239 | 52.83077574 | 0.103426 | 0.3965739761 |
| 0.8183815072 | 58.69583369 | 0.318382 | 0.1816184928 |
| 0.7892558410 | 60.91285826 | 0.289256 | 0.2107441590 |
| 0.6562319265 | 65.21412964 | 0.156232 | 0.3437680735 |
| 0.7958827610 | 75.61042544 | 0.295883 | 0.2041172390 |
| 0.6919122117 | 79.29525709 | 0.191912 | 0.3080877883 |
| 0.8619827018 | 89.35042553 | 0.361983 | 0.1380172982 |
| 0.8545346263 | 95.88536770 | 0.354535 | 0.1454653737 |
strips with N_box != N_line: [10.5,15.5]: 5 vs 3; [25.5,30.5]: 5 vs 3; [40.5,45.5]: 6 vs 4; [50.5,55.5]: 5 vs 3; [55.5,60.5]: 6 vs 4; [60.5,65.5]: 7 vs 3; [75.5,80.5]: 7 vs 3; [85.5,90.5]: 6 vs 4; [95.5,100.0]: 7 vs 5

#### B3: zeros with 0 < Im <= 100 (box [-1.70, 2.70] x [0.5, 100])
line zeros (sign changes of the real function on a 0.02 grid, refined): 65; N_box total = 105.000; N_line total = 65; excess = 40.000 = 2 x 20 off-line pairs
first line zeros: 10.7364, 12.8858, 15.6465, 17.6037, 19.2326, 21.5239, 24.2527, 26.2163, 27.3286, 29.3383, 30.1148, 32.8228
| beta | gamma | delta = beta - 1/2 | partner 1-beta |
|---|---|---|---|
| 1.8750523827 | 3.66275525 | 1.375052 | -0.8750523827 |
| 0.9884268383 | 8.05253705 | 0.488427 | 0.0115731617 |
| 2.3448773105 | 14.03475996 | 1.844877 | -1.3448773105 |
| 1.6891698119 | 20.99989297 | 1.189170 | -0.6891698119 |
| 1.2782698365 | 24.62852199 | 0.778270 | -0.2782698365 |
| 2.3496935338 | 31.50890346 | 1.849694 | -1.3496935338 |
| 1.2808920108 | 37.51053295 | 0.780892 | -0.2808920108 |
| 1.0561606241 | 41.43603390 | 0.556161 | -0.0561606241 |
| 1.5853606457 | 42.28279556 | 1.085361 | -0.5853606457 |
| 2.1726592208 | 49.26204573 | 1.672659 | -1.1726592208 |
| 0.9354131399 | 53.39863565 | 0.435413 | 0.0645868601 |
| 2.2891219102 | 59.55638971 | 1.789122 | -1.2891219102 |
| 1.8680421668 | 66.56275683 | 1.368042 | -0.8680421668 |
| 0.9648414925 | 69.42298911 | 0.464841 | 0.0351585075 |
| 0.7794302157 | 70.89683344 | 0.279430 | 0.2205697843 |
| 2.3112770712 | 77.09001547 | 1.811277 | -1.3112770712 |
| 1.2467039526 | 83.19549816 | 0.746704 | -0.2467039526 |
| 1.5219780855 | 88.01274107 | 1.021978 | -0.5219780855 |
| 2.3263977792 | 94.80035647 | 1.826398 | -1.3263977792 |
| 0.5667405372 | 95.95688725 | 0.066741 | 0.4332594628 |
strips with N_box != N_line: [0.5,5.5]: 2 vs 0; [5.5,10.5]: 2 vs 0; [10.5,15.5]: 4 vs 2; [20.5,25.5]: 6 vs 2; [30.5,35.5]: 5 vs 3; [35.5,40.5]: 5 vs 3; [40.5,45.5]: 6 vs 2; [45.5,50.5]: 6 vs 4; [50.5,55.5]: 5 vs 3; [55.5,60.5]: 7 vs 5; [65.5,70.5]: 6 vs 2; [70.5,75.5]: 6 vs 4; [75.5,80.5]: 7 vs 5; [80.5,85.5]: 7 vs 5; [85.5,90.5]: 6 vs 4; [90.5,95.5]: 7 vs 5; [95.5,100.0]: 6 vs 4

(Reference: Balanzario-Sanchez-Ortiz first off-line DH zero 0.8085171 + 85.699348i, reproduced to 1e-8; the second pair 0.6508 + 114.163i comes out of the same count (strip [110.3, 115.3]: 4 vs 2).) No zeros with |Im| < t1 (argument principle on [1 - sigma_0, sigma_0] x [-t1, t1], poles accounted for; real-axis scan empty). Zero-free right edge: DH sum|a(n)| n^-sigma < 1 for sigma >= 1.40 (box edge 1.45); the B boxes use 2.7 / 1.8 (crude bounds, B c = 3 has zeros up to beta = 2.35).

## kappa tables

Inertia (n+, n0, n-) of Q = Arch - Comb; for pole-bearing functions also of W = Q + Pole. float64: pontryagin_windows.py tolerance rule; 60-digit rows: cosine span, mp_window.py machinery; N = 46 uses two quadrature levels (10x level difference as threshold), N = 185 and 463 use ONE level (coarse) with the threshold fixed at 1e-31 (the N = 46 two-level difference was <= 5e-38), so n0 counts there differ from the old receipts (zeta N = 463: (11,4,1) here vs (13,2,1) in mp_window_463.json: tiny eigenvalues between 1e-38 and 1e-31 count as zero here) and kappa is unaffected.

### float64 (thesis and cosine spans): inertia (n+,n0,n-) of Q [and of W = Q + Pole for pole-bearing]
| function | span | N=46 | N=185 | N=463 |
|---|---|---|---|---|
| zeta | thesis | (4,1,1) / W (4,2,0) | (3,2,1) / W (3,3,0) | (3,2,1) / W (3,3,0) |
| zeta | cosine | (8,7,1) / W (8,8,0) | (7,8,1) / W (7,9,0) | (6,9,1) / W (6,10,0) |
| eta | thesis | (6,0,0) | (6,0,0) | (5,1,0) |
| eta | cosine | (16,0,0) | (16,0,0) | (15,1,0) |
| zK20 | thesis | (5,0,1) / W (6,0,0) | (5,0,1) / W (5,1,0) | (5,0,1) / W (5,1,0) |
| zK20 | cosine | (15,0,1) / W (16,0,0) | (14,1,1) / W (14,2,0) | (13,2,1) / W (13,3,0) |
| L2_20 | thesis | (5,1,0) | (5,1,0) | (4,2,0) |
| L2_20 | cosine | (15,1,0) | (13,3,0) | (12,4,0) |
| chi-4 | thesis | (5,1,0) | (4,2,0) | (4,2,0) |
| chi-4 | cosine | (13,3,0) | (10,6,0) | (9,7,0) |
| DH | thesis | (5,1,0) | (4,2,0) | (4,2,0) |
| DH | cosine | (14,2,0) | (11,5,0) | (10,6,0) |
| B3 | thesis | (3,0,3) / W (3,0,3) | (3,0,3) / W (3,1,2) | (2,1,3) / W (2,2,2) |
| B3 | cosine | (10,0,6) / W (11,0,5) | (9,0,7) / W (9,1,6) | (8,2,6) / W (8,3,5) |
| B0.5 | thesis | (5,0,1) / W (6,0,0) | (5,0,1) / W (6,0,0) | (5,0,1) / W (5,1,0) |
| B0.5 | cosine | (14,0,2) / W (15,0,1) | (13,1,2) / W (13,2,1) | (12,2,2) / W (12,3,1) |

### 60-digit cosine span (mp_window.py rule): inertia of Q [W], lowest eigenvalue of Q
| function | N=46 | N=185 | N=463 |
|---|---|---|---|
| zeta | (15,0,1) / W (15,1,0) ; lam1 = -9.8489984 | (12,3,1) / W (12,4,0) ; lam1 = -17.536644 | (11,4,1) / W (11,5,0) ; lam1 = -25.682103 |
| eta | (16,0,0) ; lam1 = 0.00030102677 | (16,0,0) ; lam1 = 5.8345623e-10 | (16,0,0) ; lam1 = 2.0848334e-15 |
| zK20 | (15,0,1) / W (16,0,0) ; lam1 = -9.2634139 | (15,0,1) / W (16,0,0) ; lam1 = -17.350545 | (15,0,1) / W (16,0,0) ; lam1 = -25.148179 |
| L2_20 | (16,0,0) ; lam1 = 3.0984225e-11 | (16,0,0) ; lam1 = 3.7929476e-21 | (16,0,0) ; lam1 = 4.6120216e-27 |
| chi-4 | (16,0,0) ; lam1 = 7.8843407e-24 | (15,1,0) ; lam1 = 4.3727381e-33 | (14,2,0) ; lam1 = 3.3251386e-38 |
| DH | (16,0,0) ; lam1 = 1.8064223e-21 | (15,1,0) ; lam1 = 7.3431576e-31 | (15,1,0) ; lam1 = -2.1156142e-32 |
| B3 | (10,0,6) / W (11,0,5) ; lam1 = -183.97162 | (9,0,7) / W (10,0,6) ; lam1 = -2639.7523 | (9,0,7) / W (10,0,6) ; lam1 = -15182.808 |
| B0.5 | (14,0,2) / W (15,0,1) ; lam1 = -9.5782864 | (14,0,2) / W (15,0,1) ; lam1 = -16.781025 | (14,0,2) / W (14,0,2) ; lam1 = -25.446965 |

kappa summary (n- of Q; n- of W in brackets for pole-bearing), 60-digit cosine span, N = 46 / 185 / 463:
zeta 1/1/1 [0/0/0]; L(eta) 0/0/0; zeta_K 1/1/1 [0/0/0]; L(chi_-4)L(chi_5) 0/0/0; L(chi_-4) 0/0/0; DH 0/0/0 (lowest eigenvalue at N = 463 is -2.1e-32, below the 1e-31 threshold, inside the null noise; float64 gives 0); B c = 1/2: 2/2/2 [1/1/2*]; B c = 3: 6/7/7 [5/6/6]. (*) the second W eigenvalue is -1.5e-21, uncertified (single level).
Thesis span (float64): baselines as before; B c = 1/2: kappa(Q) = 1 [W: 0] at all N (not detected); B c = 3: 3, 3, 3 [3, 2, 2].

## Targeted high-frequency span for DH (float64, HF = 7 cosines centred at omega_c, step 2 pi/L)

n- and lowest eigenvalue of Q_DH vs the odd-character baseline L(chi_-4) on the same span:

| oc | N=46: DH (n-, min eig) | chi-4 | N=185: DH | chi-4 | N=463: DH | chi-4 |
|---|---|---|---|---|---|---|
| 20.00 | 0, 0.0587 | 0, 0.0208 | 0, 0.000455 | 0, 9.3e-05 | 0, 3.85e-05 | 0, 1.06e-05 |
| 30.00 | 0, 0.282 | 0, 0.0286 | 0, 0.00964 | 0, 0.00143 | 0, 0.000908 | 0, 0.000133 |
| 40.00 | 0, 0.436 | 0, 0.612 | 0, 0.014 | 0, 0.00348 | 0, 0.000347 | 0, 0.00113 |
| 50.00 | 0, 1.59 | 0, 1.29 | 0, 0.0279 | 0, 0.0151 | 0, 0.00548 | 0, 0.00132 |
| 60.00 | 0, 1.96 | 0, 1.79 | 0, 0.123 | 0, 0.0108 | 0, 0.0102 | 0, 0.00304 |
| 70.00 | 0, 0.997 | 0, 0.868 | 0, 0.168 | 0, 0.0603 | 0, 0.0112 | 0, 0.00464 |
| 75.00 | 0, 1.24 | 0, 2.22 | 0, 0.44 | 0, 0.0516 | 0, 0.0226 | 0, 0.00639 |
| 80.00 | 0, 1.45 | 0, 1.34 | 0, 0.717 | 0, 0.0347 | 0, 0.0442 | 0, 0.0135 |
| 82.00 | 0, 0.648 | 0, 1.31 | 1, -0.55 | 0, 0.113 | 1, -0.415 | 0, 0.00899 |
| 84.00 | 0, 0.459 | 0, 1.32 | 1, -1.71 | 0, 0.0991 | 1, -3.39 | 0, 0.007 |
| 85.70 | 0, 0.414 | 0, 1.32 | 1, -1.63 | 0, 0.0756 | 1, -2.95 | 0, 0.00901 |
| 87.00 | 0, 0.386 | 0, 1.43 | 1, -1.61 | 0, 0.19 | 1, -3.16 | 0, 0.02 |
| 88.00 | 0, 0.224 | 0, 1.67 | 1, -1.62 | 0, 0.278 | 1, -3.04 | 0, 0.00724 |
| 90.00 | 0, 0.674 | 0, 1.55 | 1, -0.185 | 0, 0.132 | 1, -0.0654 | 0, 0.00748 |
| 95.00 | 0, 2.88 | 0, 1.64 | 0, 0.594 | 0, 0.161 | 0, 0.0729 | 0, 0.0127 |
| 100.00 | 0, 1.61 | 0, 1.63 | 0, 0.298 | 0, 0.475 | 0, 0.0261 | 0, 0.0139 |
| 110.00 | 0, 1.37 | 0, 1.73 | 0, 0.219 | 0, 0.442 | 1, -0.0642 | 0, 0.0393 |

Other baselines on the same HF span (L(chi_-4)L(chi_5), zeta [W]) have n- = 0 at every omega_c and N tested (logs/hf_scan_N*.log). Extra centres (logs/hf_extra.log):

```
N=46 oc= 114.16 DH: nneg=0 min=0.9713  chi-4: nneg=0 min=1.485  L2_20: nneg=0 min=4.771  zeta: nneg=0 min=0.1352
N=46 oc= 105.00 DH: nneg=0 min=1.647  chi-4: nneg=0 min=1.422  L2_20: nneg=0 min=4.273  zeta: nneg=0 min=0.01845
N=46 oc= 120.00 DH: nneg=0 min=1.511  chi-4: nneg=0 min=1.671  L2_20: nneg=0 min=5.093  zeta: nneg=0 min=0.2162
N=46 oc=  85.70 DH: nneg=0 min=0.414  chi-4: nneg=0 min=1.317  L2_20: nneg=0 min=4.75  zeta: nneg=0 min=0.01525
N=100 oc= 114.16 DH: nneg=0 min=0.06888  chi-4: nneg=0 min=1.193  L2_20: nneg=0 min=3.805  zeta: nneg=0 min=0.01521
N=100 oc= 105.00 DH: nneg=0 min=1.289  chi-4: nneg=0 min=1.126  L2_20: nneg=0 min=3.428  zeta: nneg=0 min=0.008779
N=100 oc= 120.00 DH: nneg=0 min=1.645  chi-4: nneg=0 min=1.076  L2_20: nneg=0 min=3.785  zeta: nneg=0 min=0.0104
N=100 oc=  85.70 DH: nneg=1 min=-1.109  chi-4: nneg=0 min=0.3507  L2_20: nneg=0 min=2.66  zeta: nneg=0 min=0.002328
N=185 oc= 114.16 DH: nneg=1 min=-0.3338  chi-4: nneg=0 min=0.1311  L2_20: nneg=0 min=1.519  zeta: nneg=0 min=0.002013
N=185 oc= 105.00 DH: nneg=0 min=0.8021  chi-4: nneg=0 min=0.109  L2_20: nneg=0 min=2.774  zeta: nneg=0 min=0.00116
N=185 oc= 120.00 DH: nneg=0 min=1.216  chi-4: nneg=0 min=0.2042  L2_20: nneg=0 min=2.053  zeta: nneg=0 min=0.001097
N=185 oc=  85.70 DH: nneg=1 min=-1.627  chi-4: nneg=0 min=0.07561  L2_20: nneg=0 min=1.449  zeta: nneg=0 min=0.0008003
N=463 oc= 114.16 DH: nneg=1 min=-0.5448  chi-4: nneg=0 min=0.04735  L2_20: nneg=0 min=0.9665  zeta: nneg=0 min=0.0004635
N=463 oc= 105.00 DH: nneg=0 min=0.0692  chi-4: nneg=0 min=0.01883  L2_20: nneg=0 min=1.884  zeta: nneg=0 min=7.773e-05
N=463 oc= 120.00 DH: nneg=0 min=0.17  chi-4: nneg=0 min=0.02673  L2_20: nneg=0 min=1.191  zeta: nneg=0 min=0.0001767
N=463 oc=  85.70 DH: nneg=1 min=-2.949  chi-4: nneg=0 min=0.009009  L2_20: nneg=0 min=0.5783  zeta: nneg=0 min=7.341e-05
```

## Box / line counts

photon_xi_count.sage port (photon_style.py; nl = ne = 400, nh = 60, box [-1/2, 3/2], windows of height 20), DH:
```
DH   t in [   0.3,   20.0]: N_line =  6 | N_box =   6.000 (max phase step 0.08) -> all on line   line zeros at ~ 5.08, 8.92, 12.12, 14.39, 17.09, 19.26
DH   t in [  20.0,   40.0]: N_line =  9 | N_box =   9.000 (max phase step 0.27) -> all on line   line zeros at ~ 22.15, 23.30, 26.05, 27.90, 30.15, 31.95, 33.65, 35.85, 37.45
DH   t in [  40.0,   60.0]: N_line = 13 | N_box =  13.000 (max phase step 0.27) -> all on line   line zeros at ~ 40.15, 40.65, 43.05, 44.90, 46.45, 48.45, 50.20, 51.25, 53.65, 54.80, 57.00, 58.35, 59.
DH   t in [  60.0,   80.0]: N_line = 12 | N_box =  12.000 (max phase step 0.13) -> all on line   line zeros at ~ 61.70, 63.25, 64.65, 66.65, 68.30, 68.90, 71.40, 72.50, 74.30, 75.90, 77.20, 78.70
DH   t in [  80.0,  100.0]: N_line = 12 | N_box =  14.000 (max phase step 0.15) -> MISMATCH 2 zeros not seen by the line count   line zeros at ~ 80.30, 81.90, 83.10, 87.60, 89.40, 90.70, 92.15, 93.75,
DH   t in [ 100.0,  120.0]: N_line = 12 | N_box =  14.000 (max phase step 0.15) -> MISMATCH 2 zeros not seen by the line count   line zeros at ~ 100.55, 102.80, 103.60, 104.95, 106.55, 108.20, 109.20,
```
Baselines (same code) and Epstein c = 1/2:
```
ZK   t in [   0.5,   20.0]: N_line = 11 | N_box =  11.000 (max phase step 0.16) -> all on line   line zeros at ~ 2.35, 4.64, 7.42, 8.79, 10.64, 12.79, 14.10, 14
L2   t in [   0.5,   20.0]: N_line = 11 | N_box =  11.000 (max phase step 0.15) -> all on line   line zeros at ~ 6.01, 6.64, 9.81, 10.20, 11.96, 12.98, 16.00, 1
ZK   t in [  20.0,   40.0]: N_line = 20 | N_box =  20.000 (max phase step 0.19) -> all on line   line zeros at ~ 20.50, 21.00, 21.60, 23.75, 24.90, 25.00, 26.35
L2   t in [  20.0,   40.0]: N_line = 19 | N_box =  19.000 (max phase step 0.19) -> all on line   line zeros at ~ 21.45, 22.20, 23.25, 24.55, 25.70, 26.75, 28.35
ZK   t in [  40.0,   60.0]: N_line = 23 | N_box =  23.000 (max phase step 0.22) -> all on line   line zeros at ~ 40.90, 41.35, 42.45, 43.30, 43.70, 44.55, 46.60
L2   t in [  40.0,   60.0]: N_line = 20 | N_box =  22.000 (max phase step 0.22) -> MISMATCH 2 zeros not seen by the line count   line zeros at ~ 40.30, 44.00, 4
B0.5 t in [   0.5,   10.0]: N_line =  4 | N_box =   4.000 (max phase step 0.09) -> all on line   line zeros at ~ 1.90, 5.01, 7.27, 8.98
B0.5 t in [  10.0,   20.0]: N_line =  5 | N_box =   7.000 (max phase step 0.47) -> MISMATCH 2 zeros not seen by the line count   line zeros at ~ 10.62, 12.70, 13.30, 17.57, 19.02
```
The argument-principle strips used for the zero tables (adaptive phase tracking, strips of height 5) list N_box and N_line per strip in logs/zeros_*.log; DH: 54 vs 52 up to 100 (the 85.7 pair), 75 vs 71 up to 130 (plus the 114.16 pair).

## Runtimes (machine load average 22-30 throughout, other jobs present)

zeros: DH to 100: 61 s (2 procs), to 130: 111 s, B c = 1/2: 449 s, B c = 3: 862 s. Gate E: seconds each. float64 forms (8 functions x 2 spans): ~40 s (N = 46), 70 s (185), 100 s (463). HF scans: ~1 min per N. 60-digit A-matrices (function independent, computed once per N and reused for all 8 functions): N = 46 1356 s wall with two levels (12 procs, 8433 CPU-s, contended); N = 185 coarse 351 s and N = 463 coarse 430 s (14 procs). A two-level N = 185 run was started, estimated to take > 40 min under the load, and killed after ~16 min; total wall ~75 min, i.e. over the 60-minute budget.

## Deviations from proposal.md, caveats

* N = 185, 463 cosine at 60 digits with one quadrature level instead of two (budget); float64 cross-checks agree on every kappa. At N = 463 B c = 1/2 W has a second negative eigenvalue (-1.5e-21) that I cannot certify; the Q-count (2) is robust (-25.4, -2.97).
* No zero tables for zeta_K, L(chi_-4)L(chi_5) (killed to save time); their box counts are from the photon-style port only (no mismatch in [0.5, 60] except the grid-resolution artefact above: the same close-pair failure mode as the collided pairs of PHOTON_RESULTS.md, which is why every DH mismatch strip was refined by findroot to an actual zero at distance delta = 0.31 / 0.15 from the line). Gate E was run for zeta, DH, B c = 1/2, B c = 3 only (the Gamma_C(20) kernel is the one shared by all four Epstein-type functions, Gamma_C(108) kernel of L(eta) is verified by the identical reproduction of the existing 60-digit receipts).
* The DH off-line claims rely on 0.02-grid sign changes + argument principle; every strip with N_box > N_line was resolved by findroot to an actual zero (|Lambda| ~ 1e-20 residual after Newton), all other strips have equal counts.
* The HF span is chosen knowing the zero (omega_c = 85.7); the scan over omega_c is the specificity control (negative squares only where the span covers a known off-line zero; no negative square for any baseline anywhere). A different-N or different-span choice could miss it: the instrument has no power below its resolution (N = 46: HF span not detecting, resolution 2 pi/L = 1.64 vs line-zero spacing ~ 1.5-2.6 around 85.7; thesis span not detecting delta = 0.33 at 15.4).
* The register claim "R(1/2) ~ N^0.31, exponent about 0.81" for DH was not tested here (no tighten/photon_tighten run on DH); this note tests only the window form and the box count.
* The Pontryagin form detects, it does not certify: kappa(Q) = 0 / 1 on a span is only consistent with, never a proof of, zeros on the line.
* Side remark for the repo owner: the project's PostToolUse hook (scripts/hooks/post-bash-check.sh) reported "LOCK: Theorems/Thm_RH_ArgumentPrinciple_*.lean changed since it was locked" after several of my Bash calls; I wrote nothing in the repository, so this is the uncommitted replan/unit3-wave1 state, not this experiment.

## Files

proposal.md, RESULTS.md; common.py (functions, Lambda recursion), funcs.py (registry), zeros.py / lowbox.py (zeros, box counts), photon_style.py (photon_xi_count port), fl_windows.py + jw_copy.py (float64 forms), mp_cos_A.py + mp_cos_Q.py (60-digit cosine forms; mp_A_*.pkl, mp_Q_*.json), hf_scan.py / hf_extra.py, gate_E.py, attribution.py, make_tables.py; results JSON: zeros_DH.json (H = 130; zeros_DH_H100.json), zeros_B0.5.json, zeros_B3.json, fl_N*.json, hf_scan_N*.json; logs/.
