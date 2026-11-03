# horn_geodesics -- proposal (registered 2026-11-03, before any computation)

Tom: "sonnet for each of them ... this will work in lean ... trust me" (the horn attack, step 1). Question: the Lean statement
`hypDifference_carries_primes` (`intake/raw/plans_2026-11-03/triangle_family/TriangleFamily.lean`, Part 8) says that, given the two trace formulas,
the scattering term, a *local* spectral limit (`SpectralLimitIsLocal`: sigma = a g(0) + b h(0)) and the von Mangoldt form of the zeta part, the
hyperbolic difference Hyp_n(h) - Hyp_inf(h) of the (2,3,n) ladder against PSL2(Z) converges to

    (a + log 2 pi^2) g(0) + b h(0) + Par_inf(h) + 2 sum_m Lambda(m) m^{-1} g(2 log m)         [target T(h)]

i.e. the closed geodesics of Delta(2,3,n) versus those of PSL2(Z) would have to produce, in the limit, terms of length 2 log m and weight 2 Lambda(m)/m.
This receipt computes the two length spectra and tests that. Nothing below has been computed; no timing probe has been run. Nothing of the
trace formula is used: only the geometric Hyp functional `sum_P sum_k l0/(2 sinh(k l0/2)) g(k l0)` of `HyperbolicData.term_spec`.

## Objects
* Delta(2,3,n)^+ in PSL2(R), n = 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 24, 30, 40, 50, 60, 80, 100, 150, 200, 400 (the last three for validation / the
  limit). Realised as the orientation-preserving subgroup of the Coxeter group W(2,3,n) in its geometric representation on R^{2,1}
  (simple roots, Gram G_ij = -cos(pi/m_ij)); x = s0 s1 (order 2), a = s1 s2 (order n), y = x a (order 3). Equivalent SL2(R) traces: tr x = 0, tr y = 1,
  tr(xy) = 2cos(pi/n).
* Primitive hyperbolic conjugacy classes {P} of Delta(2,3,n)^+ (P and P^{-1} counted separately unless conjugate), length l(P) = 2 arccosh(|tr P|/2),
  up to |tr| <= T = 200 (l <= 2 log 200 ~ 10.60), with multiplicities.
* PSL2(Z): same, from cyclic words in R = [[1,1],[0,1]], L = [[1,0],[1,1]] (not proper powers), same cutoff; cross-checked against the classical
  correspondence (primitive classes with trace t <-> sum of narrow class numbers h+(D) over the D whose fundamental solution of t^2 - D u^2 = 4 has t).
* Test functions g_s(u) = exp(-u^2/(2 s^2)), s in {0.5, 0.75, 1, 1.25, 1.5, 2} (h_s(r) = s sqrt(2 pi) exp(-s^2 r^2/2); g_s(0) = 1; h_s(0) = s sqrt(2 pi)).
  Hyp(g) = sum over primitive classes, k >= 1. Prime sum Pr(g) = 2 sum_{m>=2} Lambda(m) m^{-1} g(2 log m) (sum to m = 20000).

## Method (new code, `compute/sage/horn_geodesics/`; interpreter `sage -python`, numpy/scipy float64)
Reps with axis through a fixed compact segment E (the side of the fundamental triangle opposite the order-n vertex, from the order-2 to the order-3
vertex; length 0.28 at n = 7, 0.55 at n = infinity). Every closed geodesic crosses some translate of E, because the complement of the E-graph in the
orbifold is a disc with one cone point (a hyperbolic cone has no closed geodesic). So each class has a representative gamma with axis meeting E, and
d(m, gamma m) <= l + |E| for m the midpoint of E: independent of n, no spike penalty. The ball is enumerated by the shortlex-normal-form tree of the
Coxeter group (child w s accepted iff s is the least right descent of w s; w(alpha_s) > 0 iff l(w s) > l(w), tested on the sign of the column sum), pruned at
cosh d(m, w m) <= cosh(l_max + |E| + delta), delta = 1.5. Elements of even length with 3x3 trace tr3 > 3 and (tr3+1)^{1/2} <= T and axis meeting E
(sign test of the unit axis normal against the two vertices of E, tolerance 1e-9) form S'. Classes = connected components of S' under conjugation by
the finite set {a^k, a^k x, x a^k, x a^k x} (consecutive crossings of E-translates lie on the boundary of the same one of the two n-gon faces adjacent to E).
Primitivity: gamma is a proper power iff some gamma^k (k >= 2, trace <= T) is in S'.

## Validation gates (any failure = "method error", nothing claimed; results in RESULTS.md)
* V1 (Coxeter tree): number of tree elements by word length for n = 7, 8, 12 up to length 14 equals the coefficients of W(u) = 1/F(1/u),
  F(t) = sum over finite parabolics (-1)^{|J|}/W_J(t) (Steinberg), exactly.
* V2 (PSL2(Z)): primitive-class count per trace t <= 200 from words equals sum of h+(D) from the class-number formula, every t.
* V3 (method vs method): n = 400 against PSL2(Z): for t <= 40 the multiset of traces of Delta(2,3,400) primitive classes equals, class for class, the
  (rho_400-deformed, i.e. recomputed) PSL2(Z) word traces after sorting, relative error <= 1e-3, equal counts.
* V4 (stability): n = 7 and n = 12 re-run with delta = 3: identical class lists; no failed lookups, no ambiguous lookups in the union-find step; Sum 1/|orbit|
  consistent (orbit sizes sum to |S'|).
* V5: prime geodesic theorem sanity: N_n(x) / (e^x / x) in [0.8, 1.3] for x in [8, 10] for all n.

## Predictions (registered; pass/fail with numbers)
Write D_n(s) = Hyp_n(g_s) - Hyp_inf(g_s) (same length cutoff l0 <= 2 arccosh(100) for both; truncation error of Hyp at s <= 1.5 is < 1e-7, at s = 2 about 1e-4).

* **H1 (the difference dies; no prime term).** Reason: the representations rho_n converge to rho_inf algebraically (tr(xy) = 2cos(pi/n) -> 2); a closed geodesic of
  length l <= L stays out of the cone ball when n >> e^{L/2}; the classes then correspond one to one with deformed lengths. The family x a^j has trace
  sin(j pi/n)/sin(pi/n) (a quantum integer [j]_q) -> j, length 2 arccosh([j]_q/2) = 2 log j - 2/j^2 - j^2 pi^2/(3 n^2) + ...
  PASS: for every s <= 1.5, a log-log fit of |D_n(s)| against n on n in {30, ..., 400} has slope in [-2.5, -1.5], and |D_100(s)| <= 0.05 |Pr(g_s)|.
  FAIL (the registered alternative, "primes appear"): D_n(s) tends to a nonzero limit within 20% of Pr(g_s).
* **H2 (decisive verdict).** The target T(h) of the Lean theorem has a nonlocal part Par_inf(h) + Pr(g) = -g(0) log 2 - (1/2 pi) int h Re psi(1+ir) dr + c0 h(0) + Pr(g_s)
  (c0 unknown, absorbed in b). Fit the extrapolated limit D_inf(s) (s = 0.5 ... 2) to A + B h_s(0) - (1/2 pi) int h_s Re psi(1+ir) dr + Pr(g_s) with A, B free (6 data, 2 parameters).
  PASS "hyperbolic difference carries primes": max residual <= 1e-3 * max_s Pr(g_s). FAIL: max residual >= 2e-2 * max_s Pr(g_s). Prediction: FAIL (D_inf = 0).
* **H3 (lengths 2 log m).** No primitive class of PSL2(Z) or Delta(2,3,n) has |l - 2 log m| < 1e-6 for any prime power m <= 100 (nearest offsets ~ 2/m^2 and below for the
  x a^j family: l < 2 log j always since [j]_q <= j). Expected random hits < 0.05 per group. PASS = zero hits.
* **H4 (where the spectra part).** N_n(x) = #{primitive classes with l <= x}; x_*(n) = largest x with |N_n(x')/N_inf(x') - 1| <= 0.05 for all x' in [3, x]. Prediction x_*(n) ~ 2 log(n/pi) - 1
  (+- 1). PASS: slope of x_*(n) against log n in [1.5, 2.5] over n in {16, ..., 400} where x_* is below the cutoff.
* **H5 (new geodesics).** The classes with no PSL2(Z) partner (those that exist only because the cone wraps) have trace >= ~ n/pi, length >= ~ 2 log(n/pi); reported as the
  trace of the largest member of the family x a^j (n/pi = 2.2, 3.2, 5.7, ...).

## Cost / cap
BFS per n: ~ 10^6 - 10^7 tree elements (n = 7 the worst); class union: ~ 10^5 conjugations. n values run in parallel. Cap 90 minutes.
