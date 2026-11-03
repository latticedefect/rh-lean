# horn_geodesics -- RESULTS (2026-11-03)

VERDICT: **the hyperbolic difference does not produce the primes.** The closed-geodesic length spectra of Delta(2,3,n)^+ converge to PSL2(Z)'s as n grows, and the
difference of the hyperbolic sums for the Gaussian family dies like c2(s)/n^2 (log-log slope 2.04-2.10 for n in 30..200; exact 3-point extrapolation d = 2e-10 ... 1e-6 for
s <= 1.5, against Pr(g_s) = 0.015 ... 0.86). No class of either group has a length within 1e-6 of 2 log m. Read through the conditional chain of
`hypDifference_carries_primes`: if the two trace formulas hold, then sigma = lim (S_n - S_inf^disc - g(0) log n) is **not** local; it must contain the prime sum
(sigma(h) = -g(0) log 2pi^2 - Pr(g) - Par_inf(h), with Hyp_n - Hyp_inf -> 0). The primes of zeta'/zeta(1+2ir) have to come out of the accumulating spectrum, not out of the geodesics.
Registered scorecard: H1 PASS, H2 FAIL (the registered threshold is only just crossed, 2.3e-2 against 2e-2; the decisive test is post-hoc, below), H3 PASS, H4 FAIL (ill-posed statistic), H5 not borne out. Validation V1-V5 all pass.

## What was computed
* PSL2(Z): all primitive hyperbolic classes with |tr| <= 200 (l <= 10.597): **4186** (cyclic words in R, L; a second run to |tr| <= 800 for the pushforward test).
* Delta(2,3,n)^+ for n = 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 24, 30, 40, 50, 60, 80, 100, 150, 200: primitive classes with |tr| <= 200 (4161 ... 4251 of them), with orbit
  sizes. n = 400, 800 only to |tr| <= 60 (validation). Method, tolerances and the reason it is independent of n: `proposal.md`; code `compute/sage/horn_geodesics/`; commands `RUN.md`.
* Sanity of the groups: the shortest traces of Delta(2,3,7) are 2.24698, 2.80194, 3.24698, 4.04892 (twice), 4.49396: the classical values (2 cos(2 pi/7) + 1, ...). First traces
  of every group: `tables.md` bottom.

## Validation (all pass; any failure would have voided the receipt)
* V1: shortlex tree sizes by word length (unpruned) = coefficients of the Steinberg growth series, n = 7, 8, 9, 10, 12, 16, 24, 30, 100, to length 22 (`data/v1_poincare.txt`).
* V2: PSL2(Z) primitive classes per trace t <= 200 from words = sum of narrow class numbers h+(D), every t (198 traces, 4186 classes) (`data/v2_psl2z.txt`).
* V3: Delta(2,3,400) and Delta(2,3,800): the 245 primitive classes with trace <= 40 equal, class for class (multiplicities included), the PSL2(Z) word classes pushed through
  rho_n (a = xy, b = x y^-1, recomputed in SL2(R)), max relative difference 2e-13 / 1e-13. This is a method-against-method check: Coxeter tree + E-representatives against free words.
* V4: n = 7, 12, 50 re-run with ball slack delta = 3 instead of 1.5: byte-identical class lists. Failed or ambiguous lookups: 0 for every n <= 200 (match error 3e-14 at n = 7,
  1.5e-6 at n = 150, 7e-6 at n = 200; separation of distinct elements >= 7e-4 relative). **n = 400 and 800 at |tr| <= 200 had 516 / 4187 failed lookups (float64 conditioning of the
  conjugators a^k, entries ~ n^2/10) and are not used**; the |tr| <= 60 runs of n = 400 (0 failures) and 800 (350 failures, class set at <= 40 still passes V3) are used only for V3.
* V5: N(x) x e^{-x} = 1.09-1.15 at x = 8, 9, 10 for every group tabulated (prime geodesic theorem, Li correction ~ 1.1).

## Result 1: the convergence picture (H1, H4, H5)
* The representations rho_n converge (tr(xy) = 2 cos(pi/n) -> 2). Class by class, the trace of the class of a PSL2(Z) word w deforms as t_n(w)/t_inf(w) = 1 - O(j^2 pi^2/(6 n^2)); the
  family x a^j has trace sin(j pi/n)/sin(pi/n) (a quantum integer), length 2 arccosh([j]_q/2) < 2 log j. Every Delta(2,3,n) class is the image of a PSL2(Z) class (quotient), the
  map is many-to-one once the cone wraps (t_inf >> n); there are **no classes without a PSL2(Z) partner**, so the "new short geodesics near the cone point" are not a separate set:
  they are the same classes with deformed, shorter lengths, and the classes of large t_inf merging.
* The deformation is continuous, with a clean scale: the least t_inf at which a class is deformed by more than 10% is t_break(n) = 26 (n = 100), 51 (n = 200): t_break ~ 0.255 n;
  length l_break = 2 arccosh(t_break/2) = 1.947 log n - 2.46 over n = 30 ... 200 (the prediction 2 log(n/pi) - 1 = 2 log n - 3.29 is off by a constant ~0.8, the slope ~2 holds).
  Fraction of PSL2(Z) classes of trace <= 200 that are 10%-tame: 0.03 (n = 30), 0.28 (40), 0.76 (100), 0.89 (200). Shortest Delta(2,3,n) class: trace 2.2470, 2.4142, 2.5321, 2.6180 for n = 7, 8, 9, 10: the class of x a^3, trace [3]_q = sin(3 pi/n)/sin(pi/n), tending to PSL2(Z)'s first trace 3 as n -> infinity (2.99605 at n = 100). The short geodesics of small n are the deformed old ones, not new ones near the cone point.
* H4 as registered (x_*(n) = largest x with |N_n/N_inf - 1| <= 5% for all x' in [3, x]) **fails**: x_* = 3.04-3.13 for n = 30-150, slope 0.53 against log n. The statistic is dominated by slivers
  (a deformed length leaves a cluster 0.009 earlier, N jumps 3 -> 5); counts agree with PSL2(Z)'s within 3.4% at x = 9 and 10 for every n >= 7, within 13% at x = 8 and 26% at x = 6 where the counts are ~50 (table in `tables.md`). H5 as registered (new classes with trace >= n/pi) is not
  borne out: nothing is new.

## Result 2: the hyperbolic sums and the law (H1)
Hyp(g_s) = sum over primitive classes and k >= 1 of l0/(2 sinh(k l0/2)) g_s(k l0), g_s(u) = exp(-u^2/(2 s^2)); same cutoff for all groups (truncation: |Hyp_inf(T=200) - Hyp_inf(T=100)| <= 1e-7 for s <= 1.5, 1.2e-3 at s = 2).

| n | s = 0.5 | 0.75 | 1.0 | 1.25 | 1.5 | 2.0 |
|---|---|---|---|---|---|---|
| 7 | +1.40e-1 | +4.64e-1 | +8.11e-1 | +1.157 | +1.498 | +2.166 |
| 12 | +3.13e-3 | +7.23e-2 | +2.89e-1 | +6.07e-1 | +9.48e-1 | +1.620 |
| 30 | +1.89e-4 | +6.17e-3 | +2.87e-2 | +9.03e-2 | +2.27e-1 | +7.28e-1 |
| 100 | +1.47e-5 | +5.10e-4 | +2.32e-3 | +6.84e-3 | +1.79e-2 | +1.06e-1 |
| 200 | +3.65e-6 | +1.27e-4 | +5.75e-4 | +1.69e-3 | +4.32e-3 | +2.65e-2 |
| Pr(g_s) | 0.0149 | 0.1360 | 0.3421 | 0.5899 | 0.8605 | 1.4369 |
| Hyp_inf | 5.22e-4 | 3.54e-2 | 0.1977 | 0.5522 | 1.1547 | 3.4086 |

(D_n(s) = Hyp_n - Hyp_inf; the full table for 19 values of n is in `tables.md`.) D_n(s) > 0 for every n, s tabulated.
**Law:** D_n(s) = c2(s)/n^2 + c4(s)/n^4 + d with d = 0: log-log slopes p = 2.071, 2.042, 2.052, 2.088, 2.095 (s = 0.5 ... 1.5; 1.77 at s = 2, truncation limited) on n in 30..200; exact fit through n = 100, 150, 200
gives c2 = 0.1453, 5.054, 22.95, 67.23, 171.0, (1113 at s = 2) and d = 2e-10, 3e-9, 3e-8, 8e-7, 1e-6 (= 1e-8 ... 1e-6 of Pr(g_s)). D_100/Pr = 1e-3 ... 2.1e-2 (s <= 1.5). H1 PASS (slopes in [1.5, 2.5], D_100/Pr <= 0.05).
The coefficient c2(s) grows fast with s (the deformation shifts lengths by about -j^2 pi^2/(3 n^2) with j ~ e^{l/2}): the 1/n^2 regime needs n >> e^{l/2} for the lengths the test function sees.

## Result 3: the primes (H2, decisive)
* **Registered H2.** Fit D_inf(s) (6 Gaussians) to A + B h_s(0) - (1/2pi) int h_s Re psi(1+ir) dr + Pr(g_s), A, B free: max residual 3.27e-2 = 2.28e-2 x max Pr. Registered rule: FAIL if >= 2e-2, PASS if <= 1e-3. **FAIL, but only by a factor 1.14**, and the test has little power: Pr(g_s) - (psi-integral) is nearly linear in s, so the
  2-parameter span {1, h(0)} absorbs 97.7% of it (without the Pr term the same fit leaves 9.0e-2 x max Pr, worse). On 19 values of s the residual is 4.4e-2 x max Pr. The measured D_inf is zero to 1e-6, so the
  residual is a statement about the target alone, and the Gaussians cannot see it clearly.
* **Post-hoc, not registered: narrow bumps** g_{u0}(u) = e^{-(u-u0)^2/2 sg^2} + e^{-(u+u0)^2/2 sg^2}, sg = 0.08 (g(0) ~ 0, h(0) constant), so the local terms are one free constant and the prime sum lives in a bump of height
  2 Lambda(m)/m at u0 = 2 log m. D_n(u0) scales as n^-2 exactly (D_100/D_200 = 3.8-5.6, table), 3-point D_inf(u0) = 6e-14, 1e-7, 3e-7, 4e-5, 4e-4, 7e-4, 1e-3, 2e-3, 2e-3 at u0 = 2 log m, m = 2, 3, 4, 5, 7, 8, 9, 11, 13,
  against Pr(g_u0) = 0.693, 0.732, 0.347, 0.644, 0.557, 0.179, 0.246, 0.436, 0.395. Over a scan of 216 values of u0 in [1, 5.3]: max |D_inf| = 2.2e-3 (the residual drift is the 1/n^2 expansion running out at u0 > 4),
  Pr ranges 0 ... 0.73; after one free constant the target (B' - psi-term + Pr) has residual max 0.54, rms 0.19, and **without Pr 0.097**: adding the prime sum makes the fit worse by a factor 5.6. At u0 = 2 log 2 the nearest class of every group is 0.04-0.54 away (PSL2(Z): the t = 3 class at 1.925), so Hyp is 1e-11 there, yet Pr = 0.693.
* Consequence (conditional on the two trace formulas and the conventions of `triangle_geometric/NOTES.md`, which were not re-checked here): `hypDiff_limit` gives sigma = (Hyp_n - Hyp_inf limit) + L + Cont_inf - Par_inf = 0 + (-g(0) log 2pi^2 - Pr(g)) - Par_inf. So `SpectralLimitIsLocal`
  (sigma = a g(0) + b h(0)) is false: the hypotheses of `hypDifference_carries_primes` cannot all hold; the prime sum sits in the limit of the accumulating spectrum, S_n - S_inf^disc - g(0) log n.

## Result 4: lengths 2 log m (H3)
Zero classes with |l - 2 log m| < 1e-6, m a prime power <= 100, for PSL2(Z) and for each of the 19 Delta(2,3,n): the nearest approach is 3.5e-6 (n = 8, m = 83), 2.8e-6 (n = 10, m = 29), 3.6e-6 (n = 12, m = 23), 1.4e-5 (n = 100, m = 17), 2.1e-4 (PSL2(Z), m = 97).
Within 1e-3 there are 1-8 prime-power hits per group (14 for PSL2(Z); 8-34 over all m <= 100, 56 for PSL2(Z)), of the order expected by chance (class density ~ e^l/l puts a few tens of the 99 targets within 1e-3 of some class, about 0.08 per group within 1e-6; 0 observed in each of 20 groups). The only structured near-misses are the trace-j classes, l = 2 arccosh(j/2) = 2 log j - 2/j^2 - ... (offset -0.27, -0.085, -0.020, -2.2e-3, -2.0e-4 at j = 3, 5, 10, 30, 100)
and in Delta(2,3,n) 2 arccosh([j]_q/2) < 2 log j (more negative). They sit **below** 2 log m, never on it, and their weight is not 2 Lambda(m)/m: the number of classes of trace t is of order t (sum of class numbers), not 1. Nearest class to 2 log 2 is the t = 3 class at 1.925 (offset +0.54).
H3 PASS.

## Reading for the horn route
1. The geodesic side is a smooth deformation: Hyp_n -> Hyp_inf with rate n^-2, no new terms, no 2 log m, no Lambda. A statement like `HypDifferenceCarriesPrimes` is, for the actual groups, false (not merely unproved), unless the other hypotheses already fail.
2. Therefore the primes of the scattering term (zeta'/zeta(1+2ir), via L + Cont) are balanced by the accumulating Laplace spectrum of the rungs: sigma(h) = -g(0) log 2pi^2 - Pr(g) - Par_inf(h). This is exactly step (2) of the horn plan (`horn_dissolve`: counting function against the scattering phase), now with a number to hit: the
  non-local part of the spectral limit is -Pr(g) - [smooth psi term].
3. For Lean: the one rigorous piece that this receipt suggests is geometric, a theorem about marked length spectra (lengths of a fixed word converge, uniformly on length <= L when n >> e^{L/2}); then Hyp_n -> Hyp_inf for admissible g by dominated convergence, which with the conditional ladder identity turns `hypDiff_limit` into a determination of sigma.

## Caveats
* Hyp uses the functional of `HyperbolicData.term_spec` (sum over conjugacy classes of primitive hyperbolic elements and powers; P and P^-1 counted separately unless conjugate); the identity of that with the trace formula's hyperbolic term was not re-derived.
* Lengths only up to |tr| <= 200 (l <= 10.6); s = 2 carries a 1e-3 truncation error, so every verdict above uses s <= 1.5 (and the bump family, whose support is far below the cutoff).
* The Coxeter machinery is float64 (orthonormal frame centred at the midpoint of E); reliable for n <= 200 at |tr| <= 200 (zero failed and zero ambiguous lookups; separation margin >= 10 x the match error); not for n >= 400 at that cutoff.
* H5 and the "tame/wrapped" columns of `tables.md` use a 10% deformation threshold of my choosing (post-hoc definition); they describe continuous deformation, not a discrete event.
* c0 and the factor in Par_inf are not used (absorbed in B); the conventions of `NOTES.md` section 1 were taken as given.

## Suggested LIVE_PROOF section 8 line
2026-11-03 (`compute/receipts/2026-11-03_horn_geodesics/`): NEG for "the hyperbolic difference carries the primes": the (2,3,n) closed-geodesic length spectra (n = 7 ... 200, |tr| <= 200, validated against Steinberg's growth series, class numbers and PSL2(Z) words pushed through rho_n) converge to PSL2(Z)'s with Hyp_n(g_s) - Hyp_inf(g_s) = c2(s)/n^2 (slope 2.04-2.10, limit 0 to 1e-6), no length 2 log m (nearest 3e-6), so by the conditional ladder identity sigma is nonlocal and the primes sit in the accumulating spectrum, not in the geodesics.
