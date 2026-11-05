# weil_levinson -- proposal (registered 2026-11-04, before any computation)

Tom: "I feel like the entropy will be the caanary in here that shows it", "Register it", "make it say something about positivity",
"don't think just close RH with whittens insight here take a wild swing" (hints register H97, on H96 and H95).
Nothing below has been computed. Change of object, stated: the previous turn proposed the entropy of Connes's semilocal projection
pair; that computation converged only at x = 2.99 (`cand_connes`). This proposal uses the same entropy idea on Weil's form itself,
where positivity is exact algebra (Levinson), so the run speaks about positivity directly.

## The object
Weil's form in the log variable is stationary: for real g, h supported in an interval,
W(g, h) = (1/2pi) int_R g^(tau) conj h^(tau) k(tau) dtau + int int g(u) h(v) 2cosh((u - v)/2) du dv
          - sum_{n>=2} Lambda(n) n^{-1/2} [A_{gh}(log n) + A_{gh}(-log n)],
k(tau) = Re psi(1/4 + i tau/2) - log pi, A_{gh}(t) = int g(w) h(w + t) dw. On even g this is the repo's `weilForm` (arch term
(1/pi) int_0^inf g^2 k, pole 2 M_0(g)^2, prime comb 2 sum Lambda(n) n^{-1/2} A_g(log n)). Weil: RH <=> W(g, g) >= 0 for all g.
Basis: phi_j(w) = B_4(w/delta - j), B_4 the centred cubic B-spline (integral 1), j = 0 .. N-1; the span has support length
L_N = (N + 3) delta, i.e. level x_N = exp(L_N). On this span W is the symmetric Toeplitz matrix T(i - j), with
T(m) = (delta^2/pi) int_0^inf sinc(delta tau/2)^8 cos(m delta tau) k(tau) dtau + 2 c^2 cosh(m delta/2)
       - sum_n Lambda(n) n^{-1/2} delta [B_8(m - log n/delta) + B_8(m + log n/delta)],
sinc x = sin x / x, c = delta (sinh(delta/4)/(delta/4))^4, B_8 the centred B-spline of order 8 (the autocorrelation of B_4).
Levinson-Durbin on T: reflection coefficients gamma_k, prediction errors E_k = E_{k-1}(1 - gamma_k^2), E_0 = T(0).
**Positivity is exact here**: T restricted to the first N translates is positive definite <=> E_k > 0 for k < N <=> |gamma_k| < 1.
**Entropy**: log det T_N = sum_{k<N} log E_k (the Gaussian entropy of the span), and e_k := log(E_k/T(0)) is its rate.
Witten's reading (H95, H97): an eigenvalue of T reaches 0 only through |gamma_k| = 1 (a zero mode; the negative-square count is an index).
Under RH the Toeplitz symbol is the zero measure: T(m) = 2 sum_{gamma>0} phi^(gamma)^2 cos(m delta gamma), a line spectrum, so E_k > 0
for all k and E_k decreases to 0 (Szego's entropy is -inf, the process is deterministic). An off-line zero adds 2cos(gamma t)cosh(beta t).

## Families (same T except the prime sum)
* Z: zeta (all n).
* C1: the comb x 1.01 (Lambda(n) -> 1.01 Lambda(n)); on record negative at level 3 (`widen_budget`: lambda(3) = -5.4e-4, photon-free
  Legendre windows) while zeta is positive (+9.45e-4).
* C2: primes {2, 3} only (all powers of 2 and 3, nothing else); equal to Z below x = 5; on record negative from x = 7.39 (`kerr_235`:
  every proper initial segment of primes is negative there).
* C3: the comb x 0.99 (reported only).

## Parameters (fixed now)
delta = 0.05 (primary) and 0.1 (check); N up to L_N <= log 55 (x <= 55). k(tau) from scipy psi (complex argument), float64;
tau-integral by Gauss-Legendre, 24 nodes per panel of width 0.5 on [0, 4000] (the integrand is below 1e-15 T(0) beyond).
Levinson in float64. Floor: E_k / T(0) < 1e-12 is "at the float floor"; e_k and signs below the floor are reported, not interpreted.

## Validation (before any scored number is read; failure = method error)
* V1 (the kernel is Weil's): with 10000 zeta zeros (Sage lcalc), max_m |T_Z(m) - 2 sum_{gamma>0} phi^(gamma)^2 cos(m delta gamma)|
  <= 1e-8 T(0) for all m used, at both delta. (phi^(tau) = delta sinc(delta tau/2)^4.)
* V2: positive definiteness by Levinson agrees with numpy eigvalsh (lambda_min sign) for every N with |lambda_min| > 1e-12 T(0), and
  log det agrees with sum log E_k to 1e-8 relative there.
* V3 (the controls fail where the record says): C1 first loses positivity (first k with E_k <= 0) at x* in [2.0, 4.0]; C2 at
  x* in [5.0, 7.5]; Z keeps E_k > 0 down to the floor or to x = 55. If V3 fails, the controls are reported as found and the canary
  criteria below are not scored.

## Registered criteria
* P (positivity, for zeta): the last level x_P such that E_k > 1e-12 T(0) for all k with x_k <= x_P, at delta = 0.05 and 0.1:
  reported as "Weil positivity on the B-spline span up to x_P, float64, above the floor". Not a proof; a receipted number.
* K (the canary; Tom's entropy claim): for each failing control c, k*_c = first k with E_k <= 0, and k_c = first k with
  e_k(c) - e_k(Z) <= -2 (the entropy rate falls e^2 below zeta's). lead_c = k*_c - k_c (lags).
  POS if lead >= 5 lags for C1 and C2 at delta = 0.05 and >= 3 lags at delta = 0.1 (the entropy warns at least 0.25 in log x before
  positivity is lost). NEG if lead <= 1 lag for both controls at both delta (the entropy falls only at the crossing). MIXED otherwise.
* Reported: e_k for Z, C1, C2, C3 against L; gamma_k; the shape of Z's entropy dive (e_k against L, fitted slope per unit L).

## Expectation stated before running
P: positivity holds for zeta up to the floor; the floor is reached early (the zeta form is nearly singular on windows: earlier
receipts put lambda_min near the float floor from x ~ e^2), so x_P may be small. K: uncertain; near a crossing E_k behaves like the
smallest eigenvalue, which approaches 0 over a range of L, so some lead is expected, its size is the question.

## The swing (for the record; not a test)
RH <=> the Toeplitz symbol of W is a positive measure <=> every |gamma_k| < 1 at every delta and N. Witten makes the crossing a zero
mode (an index jump); the base case x <= 2 is sealed (`photonFree_le_two`). What would close it is a local reason, the analog of
anomaly cancellation by a complete multiplet (here: the full Euler product), that forbids |gamma_k| = 1. This run does not supply it;
it measures whether the entropy rate sees a crossing coming.

## Not claimed
A proof of anything; positivity beyond the span and the float floor; anything about photon-free windows specifically (the pole is
included, as in Weil's criterion). Script: `compute/sage/weil_levinson/weil_levinson.py`, written after this proposal is committed.
Cap 60 min.
