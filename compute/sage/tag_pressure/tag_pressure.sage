# tag_pressure (2026-12-14). Tom: "compute the pressure with tags and the chemical potentials".
# Proposal (written before the run; the same text, with the model and OpenAI's definitions by paper line, is in
# compute/receipts/2026-12-14_tag_pressure/RUN.md):
#   QUESTION: (1) how sharp is the tag's slope: does min_{k<=K} v(lambda_k)/k approach (p-1)/p^2 as K grows to 20 p^2
#   (p <= 13)? (2) in the one-wire Bose system at a prime p, is the exact local pressure L_p below the geometric pressure
#   with the tag's chemical potential G(a + mu_p) at every grid point, what effective chemical potential mu_eff does L_p
#   carry against the certified mu_p, and is the saving G(a) - L_p the Bose occupation times mu to first order? (3) at the
#   real band primes (q = 3, X = 10^4 ... 10^8, m and A as in tensor_watch), what are the chemical potentials per quantum
#   (m d_p log p at each prime, total m S), the archimedean energy (m + A) log 3, the net R = m S - (m + A) log 3, and the
#   Boltzmann bound e^(1-R) on the fraction of degree the output can carry?
#   HYPOTHESIS: (1) v(lambda_k) >= k (p-1)/p^2 always, min v/k falling toward (p-1)/p^2 but above it at finite K;
#   (2) L_p <= G(a + mu_p) everywhere, mu_eff >= mu_p; where every contributing degree is < p, L_p is exactly geometric at
#   mu = lambda log p/(p-1), larger than mu_p by p^2/(p-1)^2; saving ~ mu * nbar, nbar = 1/(e^(a/T) - 1);
#   (3) R < 0 at every X, equal to minus the tensor_watch ledger loss (-1.3 ... -3.0), so e^(1-R) > 1: no constraint.
#   REFUTES: (1)-(2) any L_p > G(a + mu_p) beyond rounding or any v(lambda_k) < k (p-1)/p^2 (a stop); (3) R >= 0 at any X.
#   NODES: (none)
#
# Model (every value pinned by the price rules): per copy, one wire of length T (tap and row at distance T), energy a per
# degree, one Dwork tag at p. A sector is a direct sum of scalar multiples of unit wires (one per monomial), so H counts
# monomials and P adds lambda log|c|_p per scalar, soft-summed at width T. Per copy:
#   G(a)        = -T log(1 - e^(-a/T))                         geometric, no tag (= T * potential T a in their Lean)
#   G(a + mu_p) , mu_p = lambda (p-1)/p^2 log p               geometric with the tag's chemical potential
#   L_p         = T log sum_d exp(-(a d + lambda v(lambda_d) log p)/T)   local, exact Dwork valuations
# Dwork coefficients: theta(t) = exp(pi(t - t^p)) = sum lambda_k t^k, lambda_k = pi^k c_k, (k+1) c_(k+1) = c_k + c_(k-p+1)
# (from theta' = pi (1 - p t^(p-1)) theta and pi^(p-1) = -p); with e_k = k! c_k integers,
# e_(k+1) = e_k + k (k-1) ... (k-p+2) e_(k-p+1), and v(lambda_k) = k/(p-1) + v_p(e_k) - v_p(k!).
#
# Run: sage compute/sage/tag_pressure/tag_pressure.sage > compute/receipts/2026-12-14_tag_pressure/log.txt 2>&1

import math, time, subprocess

T0 = time.time()
def out(s=""):
    print(s, flush=True)
try:
    COMMIT = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
except Exception:
    COMMIT = "?"
out(f"tag_pressure  sage {version()}  commit {COMMIT}")
out()

def dwork_vals(p, K):
    """v(lambda_k), k = 0..K, exact rationals, normalized v_p(p) = 1."""
    e = [Integer(1)]
    for k in range(K):
        nxt = e[k]
        j = k - p + 1
        if j >= 0:
            ff = Integer(1)
            for i in range(p - 1):
                ff *= (k - i)
            nxt = nxt + ff * e[j]
        e.append(nxt)
    vals = []
    fv = 0
    for k in range(K + 1):
        if k > 0:
            fv += Integer(k).valuation(p)
        vals.append(QQ(k) / (p - 1) + e[k].valuation(p) - fv)
    return vals

# (1) sharpness of the slope
out("(1) Dwork's slope: v(lambda_k) >= k (p-1)/p^2; how close min v/k comes as K grows")
out(f"{'p':>3} {'(p-1)/p^2':>10} {'K':>6} {'min_k v/k (k<=K)':>17} {'at k':>6} {'min v/k on [K/2,K]':>19} "
    f"{'v/k at p^2':>11} {'v/k at 5p^2':>12} {'all v >= k d_p':>15}")
VALS = {}
for p in [2, 3, 5, 7, 11, 13]:
    K = 20 * p * p
    v = dwork_vals(p, K)
    VALS[p] = v
    dp = QQ(p - 1) / p ^ 2
    ok = all(v[k] >= k * dp for k in range(K + 1))
    best = min((v[k] / k, k) for k in range(1, K + 1))
    half = min(v[k] / k for k in range(K // 2, K + 1))
    out(f"{p:>3} {float(dp):>10.6f} {K:>6} {float(best[0]):>17.6f} {best[1]:>6} {float(half):>19.6f} "
        f"{float(v[p * p] / (p * p)):>11.6f} {float(v[5 * p * p] / (5 * p * p)):>12.6f} {str(ok):>15}")
out(f"[{time.time() - T0:.1f}s]")
out()

# (2) the one-wire pressure with one tag
RF = RealField(200)
def G(a, T):
    return -T * log(1 - exp(-a / T))

out("(2) One wire, one Dwork tag at p (T = 1): geometric G(a), with the tag's chemical potential G(a + mu_p), exact local L_p")
out(f"{'p':>6} {'a':>5} {'lambda':>7} {'G(a)':>12} {'G(a+mu_p)':>12} {'L_p':>12} {'slack':>10} {'mu_p':>11} "
    f"{'mu_eff':>11} {'mu_eff/mu_p':>11} {'saving G(a)-L_p':>15} {'mu_p*nbar':>11} {'mu_eff*nbar':>11}")
okP = True
T = RF(1)
worst = RF(0)
for p in [2, 3, 5, 7, 1009, 10007]:
    for a in [RF('0.1'), RF('0.5'), RF(1), RF(2)]:
        D = int(math.ceil(70 / float(a))) + 10
        if p in VALS and len(VALS[p]) > D:
            v = VALS[p]
        else:
            v = dwork_vals(p, D)
            VALS[p] = v
        lp = RF(p).log()
        for lam in [RF('0.01'), RF('0.1'), RF(1)]:
            mu = lam * RF(p - 1) / RF(p) ^ 2 * lp
            terms = [(-(a * d + lam * RF(v[d]) * lp) / T).exp() for d in range(D + 1)]
            L = T * log(sum(terms))
            G0, G1 = G(a, T), G(a + mu, T)
            slack = G1 - L
            if slack < RF('-1e-40'):
                okP = False
            worst = min(worst, slack)
            mu_eff = -T * log(1 - exp(-L / T)) - a
            nbar = 1 / (exp(a / T) - 1)
            out(f"{p:>6} {float(a):>5.2f} {float(lam):>7.3f} {float(G0):>12.8f} {float(G1):>12.8f} {float(L):>12.8f} "
                f"{float(slack):>10.2e} {float(mu):>11.4e} {float(mu_eff):>11.4e} {float(mu_eff / mu):>11.6f} "
                f"{float(G0 - L):>15.4e} {float(mu * nbar):>11.4e} {float(mu_eff * nbar):>11.4e}")
out(f"check: L_p <= G(a + mu_p) at every grid point: {okP} (least slack {float(worst):.3e})")
out(f"reference: p^2/(p-1)^2 = " + ", ".join(f"{p}: {float(QQ(p ^ 2) / (p - 1) ^ 2):.6f}" for p in [2, 3, 5, 7, 1009, 10007]))
out(f"[{time.time() - T0:.1f}s]")
out()

# (3) the chemical potentials at the real band primes
out("(3) Chemical potentials per quantum (units of lambda) at the band primes p in (X, 3X], q = 3, m = largest 3^u with m^2 <= X")
out(f"{'X':>10} {'m':>6} {'A':>2} {'mu at p~X':>10} {'mu at p~2X':>10} {'mu at p~3X':>10} {'total mS':>12} "
    f"{'energy (m+A)log3':>16} {'net R':>9} {'e^(1-R)':>9} {'Dwork small-d total':>19} {'excess over mS':>14}")
LOG3 = math.log(3)
for X in [10 ^ 4, 10 ^ 5, 10 ^ 6, 10 ^ 7, 10 ^ 8]:
    X = int(X)
    m = 1
    while (3 * m) ** 2 <= X:
        m *= 3
    A = int(math.floor(math.sqrt(math.log(m))))
    S, Ssmall = [], []
    lo, hi_all, CH = X + 1, 3 * X + 1, 10000000
    while lo < hi_all:
        hi = min(lo + CH, hi_all)
        for p in prime_range(lo, hi, py_ints=True):
            lp = math.log(p)
            S.append((p - 1.0r) / (float(p) * p) * lp)
            Ssmall.append(lp / (p - 1.0r))
        lo = hi
    Sv, Ssv = math.fsum(S), math.fsum(Ssmall)
    def mup(p):
        return m * (p - 1.0) / (float(p) * p) * math.log(p)
    p1, p2, p3 = next_prime(X), next_prime(2 * X), previous_prime(3 * X + 1)
    R = m * Sv - (m + A) * LOG3
    out(f"{X:>10} {m:>6} {A:>2} {mup(p1):>10.3e} {mup(p2):>10.3e} {mup(p3):>10.3e} {m * Sv:>12.5f} "
        f"{(m + A) * LOG3:>16.5f} {R:>9.5f} {math.exp(1 - R):>9.4f} {m * Ssv:>19.5f} {m * (Ssv - Sv):>14.3e}")
out(f"[{time.time() - T0:.1f}s]")
out()
out(f"total wall time {time.time() - T0:.1f}s")
