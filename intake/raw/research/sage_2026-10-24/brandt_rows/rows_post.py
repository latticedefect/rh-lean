# Post-processing: off-window Deligne ratios (step 2) and the sieve-constant fit (step 4).
# Usage: sage -python rows_post.py p1 p2 ...   (reads rows_<p>.npz, inverse_<p>.json)
import sys, json, math
import numpy as np
Cs = []
for p in map(int, sys.argv[1:]):
    Z = {k: v for k, v in np.load("rows_%d.npz" % p).items()}
    N = int(Z["window"]); NMAX = int(Z["NMAX"]); dn = Z["dn"]; cusp = Z["cusp"]; cm = Z["cm"]
    n = np.arange(NMAX + 1, dtype=float)
    for r in range(3):
        rho = np.abs(cusp[r][1:]) / (dn[1:] * np.sqrt(n[1:]) * cm[r])
        off = rho[N:]                                    # n = N+1 .. NMAX
        offp = rho[N:min(NMAX, p - 1)]
        k = int(np.argmax(off))
        print("[p=%d] row %d: off-window (N < n <= %d) max |c(n)|/(d(n) sqrt n cm) = %.4f at n = %d, median %.4f, "
              "95th pct %.4f; n < p only: max %.4f" % (p, r, NMAX, off[k], N + 1 + k, np.median(off), np.percentile(off, 95), offp.max()))
    # D(n) (cross / dual pairings) off the window, against Deligne: |D(n)| <= d(n) sqrt(n) cm
    for f in range(3):
        D = Z["D_f%d_r1" % f]
        rho = np.abs(D[1:]) / (dn[1:] * np.sqrt(n[1:]) * 6.0)
        print("[p=%d] dual D(n) with fixed cell %d: max |D(n)|/(6 d(n) sqrt n) over n <= NMAX = %.4f, median over n > N = %.4f" % (
            p, f, rho.max(), np.median(rho[N:])))
    J = json.load(open("inverse_%d.json" % p))
    for e in J["step4"]:
        if "sup_spectral_over_cm" in e: Cs.append((p, e["K"], e["sup_spectral_over_cm"], e["sup_4a_over_cm2"]))
Cs.sort(key=lambda t: t[1])
print("sieve constant C(K) = sup_b sum_r ||sum b_n n^-1/2 T(n) P_r^c||^2 / (|b|^2 sum_r cm_r):")
for p, K, c, c4 in Cs: print("  p=%d K=%d C=%.4f  C/sqrt(K)=%.4f  [4a-form sup %.4f]" % (p, K, c, c / math.sqrt(K), c4))
lK = np.log([t[1] for t in Cs]); lC = np.log([t[2] for t in Cs])
print("fit over all (p, K): C(K) ~ %.3f * K^%.3f" % tuple(np.exp(np.polyfit(lK, lC, 1)[1:]).tolist() + [np.polyfit(lK, lC, 1)[0]]))
# per-row sieve constants C_r(K) = lambda_max(D G_r D)/cm_r, D = diag(n^-1/2), G_r the Hecke Gram of P_r^c
def hecke_gram(c, K):
    Gm = np.zeros((K - 1, K - 1))
    for m_ in range(1, K):
        for n_ in range(m_, K):
            g_ = math.gcd(m_, n_)
            v = sum(d * c[m_ * n_ // (d * d)] for d in range(1, g_ + 1) if g_ % d == 0)
            Gm[m_ - 1, n_ - 1] = Gm[n_ - 1, m_ - 1] = v
    return Gm
print("per-row sieve constants C_r(K):")
for p in map(int, sys.argv[1:]):
    Z = {k: v for k, v in np.load("rows_%d.npz" % p).items()}
    N = int(Z["window"]); cusp = Z["cusp"]; cm = Z["cm"]
    for K in sorted(set([max(4, N // 4), max(4, N // 2), N])):
        nn = np.arange(1, K, dtype=float); Dh = np.diag(nn ** -0.5)
        vals = []
        for r in (0, 1):
            Gm = Dh @ hecke_gram(cusp[r], K) @ Dh
            vals.append(float(np.linalg.eigvalsh(Gm).max()) / float(cm[r]))
        print("  p=%d K=%d: C_0 (trivial, cusp) = %.4f, C_eta = %.4f (= C_etabar)" % (p, K, vals[0], vals[1]))
