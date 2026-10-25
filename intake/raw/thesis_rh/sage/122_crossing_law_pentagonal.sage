"""
122_crossing_law_pentagonal.sage
Certified even-mode window certificates at two further section depths (same
ball instrument as 100/102/103/104/120/121): N = 8 (k = 1..15) at
x in {30, 35, 40, 45, 50, 60}; N = 10 at x in {40, 50, 60, 80}. Per-point
c = -ln(qmin)/(gamma1*ln x); per-depth c = 1 crossing located by linear
interpolation between bracketing points (prior certified points from
receipts 102/104/120/121 included as constants). Ratios x*/N and L*/N
reported. Date 2026-07-02.
"""

from sage.all import (RealBallField, ComplexBallField, pi, euler_gamma,
                      prime_powers, Integer)
import json, os, math, time

PREC = 256
RBF = RealBallField(PREC)
CBF = ComplexBallField(PREC)
T0 = time.time()

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

checks = {}
data = {}
GAMMA1 = 14.134725141734693
PI = RBF(pi)
GAMMA = RBF(euler_gamma)
M_TOWER = 64


def build_matrix(X, EVEN):
    NE = len(EVEN)
    L = RBF(X).log()

    def a_k(k):
        return PI * k / L

    def M01(k, c):
        a = a_k(k)
        c = RBF(c)
        return (RBF(2) / L).sqrt() * (-c * L / 2).exp() * a * \
            (1 - RBF(-1) ** k * (c * L).exp()) / (a * a + c * c)

    def corr_g(i, j, t):
        ai, aj = a_k(i), a_k(j)
        U = L - t
        d, ss = ai - aj, ai + aj
        ph = aj * t

        def C(w, phase, wz):
            if wz:
                return U * phase.cos()
            return ((w * U + phase).sin() - phase.sin()) / w
        return (1 / L) * (C(d, -ph, i == j) - C(ss, ph, False))

    def A_sym(i, j, t):
        return (corr_g(i, j, t) + corr_g(j, i, t)) / 2

    def I_sin(s, a):
        z = CBF(-s, a)
        return ((z * CBF(L)).exp() - 1) / z

    def I_ucos(s, a):
        z = CBF(-s, a)
        zL = z * CBF(L)
        return (zL.exp() * (zL - 1) + 1) / (z * z)

    def LA(i, j, s):
        ai, aj = a_k(i), a_k(j)
        if i == j:
            z = CBF(-s, ai)
            Jcos = (((z * CBF(L)).exp() - 1) / z).real()
            Ku = I_ucos(s, ai).real()
            Isn = I_sin(s, ai).imag()
            return (1 / L) * (L * Jcos - Ku + Isn / ai)
        d, ss = ai - aj, ai + aj
        ci = (1 / L) * (1 / ss - 1 / d)
        cj = (1 / L) * (1 / d + 1 / ss)
        return ci * I_sin(s, ai).imag() + cj * I_sin(s, aj).imag()

    def tail_exact(i, j, M):
        Mb = RBF(M)
        smin = 2 * Mb + RBF(1) / 2
        ai, aj = a_k(i), a_k(j)

        def geo_bound(coefabs):
            C = coefabs * (L * smin + 2) / (smin * smin)
            return C * (-smin * L).exp() / (1 - (-2 * L).exp())
        if i == j:
            a = ai
            alpha = CBF(RBF(1) / 4, a / 2)
            psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
            psi1 = RBF(Mb + 1).psi()
            z2A = CBF(2).zeta(CBF(Mb) + alpha)
            rat = (psiA.real() - psi1) + z2A.real() / (2 * L) - psiA.imag() / (L * a)
            gb = geo_bound(2 * (1 / L) * (L + 1 + 1 / a) * (1 + smin * L))
        else:
            d, ss = ai - aj, ai + aj
            ci = (1 / L) * (1 / ss - 1 / d)
            cj = (1 / L) * (1 / d + 1 / ss)
            rat = RBF(0)
            for (c, a) in [(ci, ai), (cj, aj)]:
                alpha = CBF(RBF(1) / 4, a / 2)
                psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
                rat += -2 * c * (psiA.imag() / 2)
            gb = geo_bound(2 * (abs(ci) + abs(cj)))
        return rat.add_error(gb.upper())

    def arch_tower(i, j):
        A0 = A_sym(i, j, RBF(0))
        acc = (-GAMMA - PI.log()) * A0
        for m in range(M_TOWER):
            s = RBF(2 * m) + RBF(1) / 2
            acc += A0 / (m + 1) - 2 * LA(i, j, s)
        acc += tail_exact(i, j, M_TOWER)
        return acc

    M0 = {k: M01(k, RBF(-1) / 2) for k in EVEN}
    M1 = {k: M01(k, RBF(1) / 2) for k in EVEN}
    MB = [[RBF(0)] * NE for _ in range(NE)]
    for I, ki in enumerate(EVEN):
        for J, kj in enumerate(EVEN):
            MB[I][J] = M0[ki] * M1[kj] + M1[ki] * M0[kj]
    for n in prime_powers(2, X + 1):
        n = int(n)
        ln = RBF(n).log()
        if not (ln < L):
            continue
        lam = RBF(int(Integer(n).prime_factors()[0])).log()
        wgt = 2 * lam / RBF(n).sqrt()
        for I, ki in enumerate(EVEN):
            for J, kj in enumerate(EVEN):
                if J >= I:
                    c = A_sym(ki, kj, ln)
                    MB[I][J] -= wgt * c
                    if I != J:
                        MB[J][I] -= wgt * c
    for I, ki in enumerate(EVEN):
        for J, kj in enumerate(EVEN):
            if J >= I:
                v = arch_tower(ki, kj)
                MB[I][J] += v
                if I != J:
                    MB[J][I] += v
    return MB


def cholesky_factor(MB, q, NE):
    A = [[MB[I][J] - (RBF(q) if I == J else RBF(0)) for J in range(NE)]
         for I in range(NE)]
    Lo = [[RBF(0)] * NE for _ in range(NE)]
    for k in range(NE):
        piv = A[k][k] - sum((Lo[k][r] * Lo[k][r] for r in range(k)), RBF(0))
        if not (piv > 0):
            return None
        Lo[k][k] = piv.sqrt()
        for i2 in range(k + 1, NE):
            Lo[i2][k] = (A[i2][k] - sum((Lo[i2][r] * Lo[k][r] for r in range(k)),
                                        RBF(0))) / Lo[k][k]
    return Lo


def certify(X, EVEN):
    from mpmath import mp
    NE = len(EVEN)
    MB = build_matrix(X, EVEN)
    Lo0 = cholesky_factor(MB, 0, NE)
    pd = Lo0 is not None
    ub, lo = None, 0.0
    if pd:
        mp.dps = 60
        Mm = mp.matrix([[mp.mpf(MB[I][J].mid().exact_rational())
                         for J in range(NE)] for I in range(NE)])
        E, Q = mp.eigsy(Mm)
        idx = min(range(NE), key=lambda i: E[i])
        v = [RBF(str(Q[r, idx])) for r in range(NE)]
        num = sum(v[I] * MB[I][J] * v[J] for I in range(NE) for J in range(NE))
        den = sum((vi * vi for vi in v), RBF(0))
        ub = float((num / den).upper())
        lo_b, hi_b = RBF(0), RBF(2) * RBF(ub)
        for _ in range(90):
            mid = (lo_b + hi_b) / 2
            if cholesky_factor(MB, mid, NE) is not None:
                lo_b = mid
            else:
                hi_b = mid
        lo = float(lo_b.lower())
    return pd, lo, ub



EV8 = [1, 3, 5, 7, 9, 11, 13, 15]
EV10 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]

rows = []
for (X, EVEN, tag) in [(30, EV8, "N8"), (35, EV8, "N8"), (40, EV8, "N8"),
                       (45, EV8, "N8"), (50, EV8, "N8"), (60, EV8, "N8"),
                       (40, EV10, "N10"), (50, EV10, "N10"),
                       (60, EV10, "N10"), (80, EV10, "N10")]:
    pd, lo, ub = certify(X, EVEN)
    q = (lo + ub) / 2 if pd else float('nan')
    L = math.log(X)
    c = -math.log(q) / (GAMMA1 * L) if pd and q > 0 else float('nan')
    rows.append({'x': int(X), 'N': len(EVEN), 'tag': tag, 'PD': bool(pd),
                 'qmin_lower': lo, 'qmin_upper': ub, 'L': L, 'c': c})
    checks['P-122b PD x=%d %s' % (X, tag)] = bool(pd)
    print("  x=%-4d %-4s PD=%-5s qmin=%.6e  c=%.5f  (%.0fs)"
          % (X, tag, pd, q, c, time.time() - T0), flush=True)

data['new_points'] = rows

# prior certified points (receipts 102/104/120/121), as (x, c)
prior = {
    'N6': [(20, 1.04510), (30, 0.99611), (40, 0.93228), (50, 0.91539)],
    'N10': [(20, 1.52622), (30, 1.44547)]}
series = {'N6': list(prior['N6']), 'N8': [], 'N10': list(prior['N10'])}
for r in rows:
    series[r['tag']].append((r['x'], r['c']))
for k in series:
    series[k].sort()

def crossing(pts):
    for (x1, c1), (x2, c2) in zip(pts, pts[1:]):
        if c1 >= 1.0 > c2:
            return x1 + (c1 - 1.0) * (x2 - x1) / (c1 - c2)
    return None

xstars = {}
for k, pts in series.items():
    xs = crossing(pts)
    xstars[k] = xs
    n = int(k[1:])
    if xs:
        print("  %s: x* = %.2f   x*/N = %.3f   L*/N = %.4f"
              % (k, xs, xs / n, math.log(xs) / n))
    else:
        print("  %s: no crossing in scanned range" % k)
data['crossings'] = {k: (float(v) if v else None) for k, v in xstars.items()}

checks['P-122a x*(8) in [34, 46]'] = bool(
    xstars['N8'] is not None and 34 <= xstars['N8'] <= 46)
checks['P-122a x*(10) in [42.5, 57.5]'] = bool(
    xstars['N10'] is not None and 42.5 <= xstars['N10'] <= 57.5)

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))

with open(os.path.join(OUTDIR, "122_crossing_law_pentagonal.json"), "w") as f:
    json.dump({"checks": {c2: bool(v) for c2, v in checks.items()},
               "data": data,
               "params": {"prec_bits": PREC, "M_tower": M_TOWER,
                          "modes_N8": [int(k) for k in EV8],
                          "modes_N10": [int(k) for k in EV10]},
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
print("saved -> _out/122_crossing_law_pentagonal.json")
