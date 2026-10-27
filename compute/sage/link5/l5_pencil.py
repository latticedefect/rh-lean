# l5_pencil.py -- pencil Grams on the same spans (P1, P3) at p = 5003, from the rows only (Hecke relations):
#   ip(T(m)XP, T(n)YP)      = sum_{d|(m,n)} d G_XY(mn/d^2)
#   pen_l(T(m)XP, T(n)YP)   = sum_{d|(m,n)} d [3l G_XY(k) - sum_{e|(l^2,k)} e G_XY(l^2 k/e^2)],  k = mn/d^2
# G_11 = G_WW = S (row r), G_1W = D (row r); W = T p commutes with T(n), W^2 = 1.  Normalisation <P,P> = G(1) = 1.
# Maps: M1 sampling v_g = sum_{n<e^a} g(log n) n^-1/2 T(n)P; M2 autocorrelation vec_k = sum_{n<e^2a} A_kk(log n) n^-1/2 T(n)P;
# (i) twisted: T(n)(1 + eps W)P; (ii) conductor-normalised: M1 + sum_{N0<=n<N0 e^a} g(log(n/N0))(n/N0)^-1/2 T(n)WP.
# Usage: sage -python l5_pencil.py  -> pencil_5003.npz, stdout
import sys, json, math, time
import numpy as np
from math import gcd
from l5core import *
T0 = time.time()
p = 5003; N = 46; N0 = 47
Z = np.load("rows_ext_5003_410000.npz"); NM = int(Z["NMAX"])
rows = {'eta': (Z["G11"].real, Z["D_r1"].real), 'P0': (Z["G00"].real, Z["D_r0"].real)}
print("rows to n = %d; S(1) eta = %g, P0 = %g; D imag max %.1e" % (NM, rows['eta'][0][1], rows['P0'][0][1], float(np.abs(Z["D_r1"].imag).max())))
# Deligne sanity of the extended eta row (photon-free): |S(n)| <= d(n) sqrt(n) S(1) ?  (cusp part = whole row)
S = rows['eta'][0]; nn = np.arange(NM + 1); dn = np.zeros(NM + 1)
for d_ in range(1, NM + 1): dn[d_::d_] += 1
rat = np.abs(S[1:]) / (dn[1:] * np.sqrt(nn[1:]) * S[1])
print("Deligne ratio max over 2..%d: %.4f (at n = %d); over n > 7560: %.4f" % (NM, rat[1:].max(), int(np.argmax(rat[1:])) + 2, rat[7560:].max()))
def divs(n):
    return [d for d in range(1, int(n ** 0.5) + 1) if n % d == 0 for d in ((d, n // d) if d * d != n else (d,))]
def gram(Gr, ms, ns, ell):
    """matrix over (m in ms, n in ns) of ip (ell=None) or pen_ell of (T(m)P, T(n)YP) with pairing row Gr."""
    Mx = np.zeros((len(ms), len(ns)))
    for i, m in enumerate(ms):
        for j, n in enumerate(ns):
            g = gcd(m, n); tot = 0.0
            for d in divs(g):
                k = m * n // (d * d)
                if ell is None:
                    tot += d * Gr[k]
                else:
                    l2 = ell * ell; inner = 3 * ell * Gr[k]
                    for e in divs(gcd(l2, k)): inner -= e * Gr[l2 * k // (e * e)]
                    tot += d * inner
            Mx[i, j] = tot
    return Mx
L5 = math.log(46); AS = {'L/2': L5 / 2, 'L/4': L5 / 4, 'L/8': L5 / 8}
out = {}
for tag, a in AS.items():
    sp = Span(a)
    n1 = [n for n in range(1, 400) if math.log(n) < a]
    n2 = [n for n in range(1, 4000) if math.log(n) < 2 * a]
    nd = [n for n in range(N0, 40000) if math.log(n / N0) < a]
    C1 = sp.f(np.log(np.array(n1, float))) / np.sqrt(np.array(n1, float))          # (22, len n1)
    Akk = np.array([np.diag(sp.corr(math.log(n))) for n in n2]).T                   # (22, len n2)
    C2 = Akk / np.sqrt(np.array(n2, float))
    Cd = sp.f(np.log(np.array(nd, float) / N0)) / np.sqrt(np.array(nd, float) / N0)
    need = max(max(n1) ** 2, max(n2) ** 2, max(nd) ** 2) * 9
    print("a=%s: M1 n<e^a: %s; M2 n<e^2a: %d terms (max %d); (ii) dual n in [%d, %d]; max index needed (l=3) %d vs rows %d"
          % (tag, n1, len(n2), max(n2), nd[0], nd[-1], need, NM), flush=True)
    for row, (Sr, Dr) in rows.items():
        s1 = Sr[1]
        for ell in (None, 2, 3):
            lt = 'ip' if ell is None else 'pen%d' % ell
            if ell is not None and max(nd) ** 2 * ell * ell > NM and ell == 3: lt3_ok = False
            GS1 = gram(Sr, n1, n1, ell) / s1; GD1 = gram(Dr, n1, n1, ell) / s1
            GS2 = gram(Sr, n2, n2, ell) / s1; GD2 = gram(Dr, n2, n2, ell) / s1
            out['%s_%s_%s_M1' % (tag, row, lt)] = C1 @ GS1 @ C1.T
            out['%s_%s_%s_M2' % (tag, row, lt)] = C2 @ GS2 @ C2.T
            for eps, et in ((1, 'p'), (-1, 'm')):
                out['%s_%s_%s_M1tw%s' % (tag, row, lt, et)] = 2 * C1 @ (GS1 + eps * GD1) @ C1.T
                out['%s_%s_%s_M2tw%s' % (tag, row, lt, et)] = 2 * C2 @ (GS2 + eps * GD2) @ C2.T
            if ell is None or max(nd) ** 2 * ell * ell <= NM:
                Gdd = gram(Sr, nd, nd, ell) / s1; G1d = gram(Dr, n1, nd, ell) / s1
                Mii = C1 @ GS1 @ C1.T + Cd @ Gdd @ Cd.T + C1 @ G1d @ Cd.T + (C1 @ G1d @ Cd.T).T
                out['%s_%s_%s_M1cond' % (tag, row, lt)] = Mii
            # the record's (x) / Gram test E: the dual orbit at frequency log n >= log N contributes A(log n) = 0 here
        print("   [%6.1fs] row %s done" % (time.time() - T0, row), flush=True)
    out['%s_E_dualpart_max' % tag] = np.array([max(abs(sp.corr(math.log(n))).max() for n in range(N, N + 5))])
np.savez("pencil_5003.npz", **out)
print("wrote pencil_5003.npz (%d matrices); %.1fs" % (len(out), time.time() - T0))
