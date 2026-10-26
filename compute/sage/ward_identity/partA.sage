# partA.sage -- photon line of the Brandt Hecke series, Euler factor by Euler factor; Ward centering (a) as an operation;
# CM(-108) row vs L(eta0)*E (part E).  Usage: sage partA.sage p NMAX
import sys, time, json
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NMAX = int(sys.argv[2])
HG = '/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/exp_hecke_generator/'
t0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - t0), *a)
out = {'p': p, 'NMAX': NMAX}
d = np.load(HG + 'level_%d.npz' % p)
H = int(d['H']); u = [ZZ(round(x)) for x in d['u']]; primes = [int(q) for q in d['primes']]
Bq = {}
for q in primes:
    A = d['B%d' % q]; M = matrix(ZZ, H, H, [ZZ(round(x)) for x in A.flatten()])
    assert (A - np.array(M.numpy(dtype=float))).__abs__().max() == 0
    Bq[q] = M
W = matrix(ZZ, H, H); 
for a, b in enumerate(d['Wperm']): W[int(b), int(a)] = 1
assert W * W == 1 and all(W * Bq[q] == Bq[q] * W for q in primes)
assert all(all(sum(Bq[q].row(i)) == q + 1 for i in range(H)) for q in primes)
log("H =", H, "stored primes", primes)
one = vector(ZZ, [1] * H)
# ---- source of B(n): brandt_series (all n < NMAX) when feasible, else recursion from stored B_q (QMAX-smooth n)
use_series = (p <= 1013)
Bn = {}
if use_series:
    Br = BrandtModule(p)
    t = time.time(); S = Br.brandt_series(NMAX + 1); log("brandt_series(%d) in %.1fs" % (NMAX + 1, time.time() - t))
    def Bmat(n): return matrix(ZZ, H, H, lambda i, j: S[j, i][n])   # transpose: Sage hecke_matrix convention
    # consistency of the two data sources: series vs stored npz (B_q) and W
    ok = all(Bmat(q) == Bq[q] for q in primes if q <= NMAX) and (p > NMAX or Bmat(p) == W)
    out['series == stored B_q, W'] = bool(ok); log("series == stored B_q (and W):", ok)
    Ns = list(range(1, NMAX + 1))
    # photon line: row sums of every B(n)
    lam = {}
    t = time.time()
    for n in Ns:
        # row sums from the series directly (cheap): B(n) one
        rs = [sum(S[j, i][n] for j in range(H)) for i in range(H)]
        assert len(set(rs)) == 1, (n, rs)
        lam[n] = ZZ(rs[0])
    log("photon line from series for all n <= %d (%.1fs)" % (NMAX, time.time() - t))
else:
    QM = max(primes)
    Ns = [n for n in range(1, NMAX + 1) if all(f[0] in primes or f[0] == p for f in factor(n))] if NMAX > 1 else [1]
    def apply_pp(q, a, x):
        if q == p: 
            for _ in range(a): x = W * x
            return x
        y0, y1 = x, Bq[q] * x
        if a == 0: return y0
        for k in range(a - 1): y0, y1 = y1, Bq[q] * y1 - q * y0
        return y1
    lam = {}
    for n in Ns:
        x = one
        for (q, a) in factor(n): x = apply_pp(q, a, x)
        assert len(set(x)) == 1, n
        lam[n] = ZZ(x[0])
    log("photon line by recursion for %d smooth n <= %d" % (len(Ns), NMAX))
def sig_p(n):
    m = n
    while m % p == 0: m //= p
    return sigma(m, 1)
bad = [n for n in Ns if lam[n] != sig_p(n)]
out['lambda(n) == sigma1^(p)(n), all tested n'] = (len(bad) == 0); out['#n tested'] = len(Ns)
log("lambda(n) == sigma_1^(p)(n) on all %d tested n: %s" % (len(Ns), len(bad) == 0), bad[:5])
# ---- Euler factors per prime, from the data
R.<X> = PowerSeriesRing(QQ, default_prec=40)
eul = {}
for q in prime_range(2, NMAX + 1):
    K = 0
    while q ** (K + 1) <= NMAX and q ** (K + 1) in lam: K += 1
    if K < 1: continue
    ser = R(sum(lam[q ** k] * X ** k for k in range(K + 1))).add_bigoh(K + 1)
    if q == p: res = ser * (1 - X)
    else: res = ser * (1 - X) * (1 - q * X)
    eul[q] = (K, bool(res == R(1).add_bigoh(K + 1)))
out['Euler factor checks (q: (degree, ok))'] = {str(q): v for q, v in eul.items()}
log("Euler factor (1-X)(1-qX) [q != p], (1-X) [q = p]: all ok =", all(v[1] for v in eul.values()), " primes:", len(eul),
    " degrees at 2,3:", eul.get(2), eul.get(3))
# ---- candidates (alpha)..(delta), as Dirichlet coefficients
NN = min(NMAX, 2000)
def dirmul(a, b, N):
    c = [0] * (N + 1)
    for m in range(1, N + 1):
        if a[m] == 0: continue
        for k in range(1, N // m + 1): c[m * k] += a[m] * b[k]
    return c
sig = [0] + [sigma(n, 1) for n in range(1, NN + 1)]
Ec = [0] * (NN + 1)
for (m, c) in [(1, 1), (3, -1), (9, 3), (4, 2), (12, -2), (36, 6)]:
    if m <= NN: Ec[m] = c
lev = [0] * (NN + 1); lev[1] = 1
if p <= NN: lev[p] = -p          # (1 - p^{1-s}) = 1 - p * p^{-s}
alpha = dirmul(sig, lev, NN)
gamma = dirmul(sig, Ec, NN)
delta = dirmul(gamma, lev, NN)
# (beta): thesis restricted series vs (1-p^{-s})(1-p^{1-s}) zeta zeta(s-1)
lev2 = [0] * (NN + 1); lev2[1] = 1
if p <= NN: lev2[p] = -(p + 1)
if p * p <= NN: lev2[p * p] = p
beta = dirmul(sig, lev2, NN)
lam_res = [0] + [(lam[n] if (n in lam and n % p != 0) else 0) for n in range(1, NN + 1)]
tested = [n for n in range(1, NN + 1) if n in lam]
def first_fail(c, target):
    for n in tested:
        if c[n] != target[n]: return n
    return None
lamv = [0] + [lam.get(n, 0) for n in range(1, NN + 1)]
ff = {'alpha zeta zeta(s-1)(1-p^{1-s})': first_fail(alpha, lamv),
      'beta (1-p^-s)(1-p^{1-s}) zeta zeta(s-1) vs restricted': first_fail(beta, lam_res),
      'gamma zeta zeta(s-1) E': first_fail(gamma, lamv),
      'delta zeta zeta(s-1) E (1-p^{1-s})': first_fail(delta, lamv)}
out['first failing n (None = all tested n agree)'] = ff
log("first failing n:", ff)
tab = []
for n in range(1, 37):
    if n in lam: tab.append((n, int(lam[n]), int(alpha[n]), int(gamma[n]), int(delta[n])))
out['table n, lambda, alpha, gamma, delta'] = tab
# ---- (a) Ward centering as an operation on matrices: C(n) = B(n) - lambda(n) I
if use_series:
    Csmall = {n: Bmat(n) - lam[n] for n in range(1, 13)}
    out['C(1) == 0'] = bool(Csmall[1] == 0)
    out['C(n) one == 0 (n<=12)'] = bool(all(Csmall[n] * one == 0 for n in Csmall))
    out['C(6) == C(2)C(3) ?'] = bool(Csmall[6] == Csmall[2] * Csmall[3])
    out['C(4) == C(2)^2 - 2 I ?'] = bool(Csmall[4] == Csmall[2] ** 2 - 2)
    log("C(1)=0:", out['C(1) == 0'], " C(n)1=0:", out['C(n) one == 0 (n<=12)'], " C(6)=C(2)C(3)?", out['C(6) == C(2)C(3) ?'],
        " C(4)=C(2)^2-2?", out['C(4) == C(2)^2 - 2 I ?'])
json.dump(out, open('partA_%d.json' % p, 'w'), indent=1, default=str)
log("saved partA_%d.json" % p)
