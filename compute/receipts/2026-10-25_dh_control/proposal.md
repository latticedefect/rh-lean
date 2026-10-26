# Proposal (written before any control was run): off-line-zero controls for the window instrument

Date 2026-10-25. Directory: /private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_dh_control/
Nothing under /Users/tomblackburn/Developer/rh-lean or /new-physics is modified (sources are read; copies of mp_window.py /
joint_weil.py Window are adapted inside this directory). Nothing installed. Sage 10.9 (`sage -python`: mpmath 1.4.1, numpy, scipy).
Budget ~60 min compute. Only things checked before this file was written: the Davenport-Heilbronn functional equation
(xi(s) = (5/pi)^(s/2) Gamma((s+1)/2) f(s) = xi(1-s), agrees to 30 digits at four points; recorded in fe_quick.py) so that the
function below is the right one. No zero, no window form, no count has been computed.

## What the instrument claims
(i) photon_xi_count.sage: N_line (sign changes of the real-on-the-line completed function on a grid) vs N_box (argument
principle on a box around the line); N_box > N_line means zeros off the line (or collided pairs).
(ii) mp_window.py / pontryagin_windows.py: for L = log N, g even supported in [-L/2, L/2], A_ij(t) = int g_i(w) g_j(w+t) dw,
Q = Arch - Comb (pole removed), generalized eigenvalues against the L2 Gram, kappa = number of negative squares.
Under GRH: kappa <= 1 for a function with a simple pole (the pole direction), kappa = 0 for a pole-free function.
Off-line zeros contribute 4 Re[ ghat(gamma + i delta)^2 ] per quartet {+-gamma +- i delta} to the zero side, which can be negative,
so the claim to test is: kappa(Q) >= 2 (pole-bearing; equivalently W = Q + Pole has a negative square) or kappa(Q) >= 1
(pole-free) when the span resolves an off-line quartet. Both instruments have only been run on functions with all zeros on the line.

## The functions (exact)
Baselines (all zeros believed on the line; sanity, must reproduce the existing kappa where they overlap):
* zeta: Gamma_R(s), q = 1, Lambda = von Mangoldt. Expected kappa = 1 (pole). [existing: Q_zeta kappa = 1 at N = 46, 185, 463]
* L(eta) = zeta_{Q(2^(1/3))}/zeta: Gamma_C(s), conductor 108, no pole, Lambda as in mp_window.py `lambdas()` (key 'eta'). Expected kappa = 0.
* zeta_K, K = Q(sqrt-5) (= c = 1 case of control B): Gamma_C, conductor 20, pole. Expected kappa = 1.
* L(s,chi_-4) L(s,chi_5) (= c = -1 case of B, genus character; Euler product; Gamma_C, conductor 20, no pole). Expected kappa = 0.
* L(s,chi_-4): Gamma_R(s+1), conductor 4 (same Gamma type as DH; odd character), no pole. Expected kappa = 0.
Controls:
* (A) Davenport-Heilbronn: f(s) = sum a(n) n^-s, a(n) = (0, 1, kap, -kap, -1) for n = 0..4 mod 5,
  kap = (sqrt(10 - 2 sqrt5) - 2)/(sqrt5 - 1) = 0.28407...; f = ((1 - i kap)/2) L(s,chi) + ((1 + i kap)/2) L(s,chi-bar), chi(2) = i
  mod 5. Computed via f(s) = 5^-s sum_{r=1..4} a(r) zeta(s, r/5) (Hurwitz). Entire, no Euler product, xi(s) = (5/pi)^(s/2) Gamma((s+1)/2) f(s) = xi(1-s).
  Window data: Arch kernel k(tau) = log(5/pi) + Re psi(3/4 + i tau/2) (Gamma_R(s+1) type, conductor 5), no pole,
  Lambda_f(n) = coefficients of the formal Dirichlet series -f'/f (recursion Lambda(n) = a(n) log n - sum_{d|n,1<d<n} a(n/d) Lambda(d)).
  The explicit formula is exact with these Lambda_f for compactly supported g (contour at Re s = c large; derived in RESULTS.md and
  checked numerically, see gate E).
* (B) F_c = (Z_1 + c Z_2)/2 with Z_1, Z_2 the Epstein zetas of x^2 + 5y^2 and 2x^2 + 2xy + 3y^2 (Mellin transforms of theta_1, theta_2).
  Z_1 + Z_2 = 2 zeta_K, Z_1 - Z_2 = 2 L(chi_-4) L(chi_5), so F_c = ((1+c)/2) zeta_K + ((1-c)/2) L(chi_-4) L(chi_5), F_c(1)-residue
  nonzero (pole at s = 1, Lambda has poles at s = 0, 1), A(1) = 1, completed Lambda_c(s) = (sqrt20/2pi)^s Gamma(s) F_c(s) = Lambda_c(1-s).
  c = 1 is zeta_K (excluded as a control). Chosen: c = 3 (primary: F = 2 zeta_K - L, A(2) = 3 so zeros expected far into Re s > 1)
  and c = 1/2 (gentler). Window data: k(tau) = 2 Re psi(1/2 + i tau) + log(20/4pi^2) (Gamma_C, conductor 20), pole term identical to
  zeta's, Lambda_F from -F'/F formal. Gate: F_c(2) from the two-form lattice sums equals the L-function combination.

## Zeros (procedure, both controls)
* Evaluate xi / Lambda_c with mpmath (dps 25-30), right half-plane only, left by xi(s) = xi(1-s), xi(conj s) = conj xi(s).
* Zero-free half-plane: sigma_0 = smallest sigma with sum_{n>=2}|A(n)| n^-sigma < 1 (computed, rigorous for sigma >= sigma_0); box
  [1 - sigma_0, sigma_0] x [t1, 100] (t1 = 0.3 for DH, 0.5 for B) by the argument principle with adaptive phase tracking (max phase step < 0.7),
  subdivided in height strips; sign changes of the real function xi(1/2 + it) on a 0.01 grid; each strip with N_box > N_line
  is refined by Newton/findroot in the right half; an extra real-axis scan for B (s(s-1)Lambda entire) for real zeros below t1.
* A zero is "off-line" if |beta - 1/2| > 1e-8 after refinement (30 digits). Table: gamma, beta.
* Known reference for DH: first zero off the line near 0.808517 + 85.699348 i (Balanzario-Sanchez-Ortiz; the register's value).

## Window forms
* N in {46, 185, 463}, L = log N (3.829, 5.220, 6.138), delta = min(L/4, 1/4), beta(w) = S((L/2 - |w|)/delta) exactly as in mp_window.py.
* Spans: "thesis" = {cosh(w/2) beta, cos(0.9 pi w/L) beta, w sinh(w/2) beta, three tapered Gaussians of width L/4, L/8, L/16} (M = 6);
  "cosine" = {cos(2 pi k w/L) beta, k = 0..15} (M = 16); extra "HF" span (DH only, see below).
* Q = Arch - Comb. Arch in real space (exact psi representation, constants/tails per kernel type listed above; for Gamma_R(s + a):
  A0 (psi(z0) + log(q/pi)) + 2[int_0^L (A0 - A(t)) e^{-2 z0 t}/(1 - e^{-2t}) dt + A0 sum_k e^{-(2z0 + 2k)L}/(2z0 + 2k)], z0 = 1/4 (a = 0), 3/4 (a = 1);
  for Gamma_C: as in mp_window.py with log(q/4pi^2)). Comb = 2 sum_{2<=n<N} Lambda_f(n) n^-1/2 A(log n) (A(log n) = 0 for n >= N, so complete).
* Precision: cosine span at 60 digits in mpmath exactly as mp_window.py (two tanh-sinh levels, inertia counted at 10x the level difference),
  A-matrices computed once per N and reused for every function; thesis span (and a float64 cosine cross-check) in float64 with the
  pontryagin_windows rule tol = max(100 x resolution shift, 1e-15 cond(Nm) max|eig|), two resolutions.
* Reported: inertia (n+, n0, n-) of Q, and of W = Q + Pole for pole-bearing functions, lowest 3 eigenvalues.
* Reach of the cosine span: highest frequency 2 pi 15/L = 24.6, 18.1, 15.4 for N = 46, 185, 463; resolution 2pi/L = 1.64, 1.20, 1.02.
* Gate E (explicit formula): for each control and a test function g(w) = cos(pi w/L)^8 cos(omega w) (L = log 46, omega chosen at an
  off-line zero height when one exists below 40), compare  sum_{zeros up to 100} ghat(tau_rho)^2 + Pole  with  Arch - Comb  (relative 1e-6 or better, rest
  truncation estimate given). This tests the conventions, including that off-line zeros enter through ghat at complex tau.
* HF (targeted) span, float64, DH only, when no DH off-line zero lies inside the cosine reach: {cos((omega_c + 2 pi j/L) w) beta : j = -3..3},
  omega_c = height of the lowest off-line zero, L = log 46; same Q construction. Purpose: point the span at a known off-line zero.

## Box/line count
photon_xi_count method on DH (real function xi(1/2+it), box [1 - sigma_0, sigma_0] x [t1, t2]): on a strip containing an off-line zero pair
(heights from the zero table; plus the standard strips of height 20 from 0.3 to 100). Expected: N_box - N_line = 2 per off-line pair
(each pair has two zeros in the upper-half box, 1/2 +- delta + i gamma, which no line sign change sees), equal elsewhere.

## Expected outcomes
1. Baselines: kappa(Q_zeta) = 1, kappa(Q_zeta_K) = 1; kappa(Q_eta) = 0, kappa(Q_L1L2) = 0, kappa(Q_chi-4) = 0, on both spans, three N
   (the 60-digit cosine spectra of zeta show many eigenvalues below 1e-38: counted as zero, not negative, by the 10x rule).
2. B (c = 3, 1/2): F has zeros with Re s > 1 at low height (A(2) = 3 resp. a strong 2^-s term), so off-line quartets inside the span reach ->
   n-(W) >= 1, kappa(Q) >= 2 on at least the finer-resolution cases (N = 46, cosine).
3. DH: first off-line zero at gamma = 85.7 is outside the reach 15-25 of every standard span, so the standard-span kappa(Q_DH) is
   expected to equal the baseline 0 unless DH has off-line zeros (sigma > 1) at low height (to be read from the zero table). HF span aims at 85.7.
4. Box count: N_box - N_line = 2 (per off-line pair) on strips containing off-line zeros, 0 elsewhere (modulo collisions/resolution).

## What would mean the instrument is blind
* Blind (window form): a control has an off-line quartet with gamma inside the span's reach (gamma <= 2 pi 15/L) and |beta - 1/2| >= 0.3,
  an explicit-formula gate E that passes, and still kappa(Q_control) (resp. n-(W)) equals the baseline value (0 pole-free / 1 resp. 0 for W) on
  every span and N where this holds -> the form does not see off-line zeros it should see.
* Blind (box count): the strip contains an off-line zero (confirmed by findroot with residual < 1e-15) and N_box = N_line.
* Not blind but out of reach: no off-line zero inside the reach; kappa equals baseline. This is reported as "no information", not as detection.
* A failed gate E or a baseline kappa differing from the existing receipts invalidates the control run (convention error), not the instrument.
