"""
120_hbar_floor_law_fit.sage
Certified N = 10 even-mode window certificates at x in {8, 13} (same ball
instrument as 100/102/103/104: 256-bit closed forms, exact digamma/Hurwitz
tower tail, interval Cholesky + bisection), joining the certified N = 10
x = 5 point (receipt 104). Then: affine fit -ln(qmin_N10) = A*L + B on the
three certified points; per-point c(L) = -ln(qmin)/(gamma1*L); the intercept
and (c-1) values reported as ratios against the constants
{2*pi/49, 1/49, 1/(6*phi^4), ln(2*pi), euler_gamma + ln(pi)} — data only.
N = 6 certified ladder printed alongside (receipts 100/102/103/104).
Date 2026-07-02.
"""
from sage.all import (RealBallField, ComplexBallField, pi, euler_gamma,
                      prime_powers, Integer, golden_ratio)
import json, os, math, time
import numpy as np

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


def chol_solve(Lo, b, NE):
    y = [RBF(0)] * NE
    for i in range(NE):
        y[i] = (b[i] - sum((Lo[i][r] * y[r] for r in range(i)), RBF(0))) / Lo[i][i]
    x = [RBF(0)] * NE
    for i in reversed(range(NE)):
        x[i] = (y[i] - sum((Lo[r][i] * x[r] for r in range(i + 1, NE)),
                           RBF(0))) / Lo[i][i]
    return x


def certify(X, EVEN):
    # upper bound via dps-60 mpmath eigenvector from ball midpoints, Rayleigh
    # evaluated rigorously in balls (102's instrument note: float64/ball
    # inverse-iteration is unusable below ~1e-16)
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


# ---------------- certified N = 10 points ----------------
EV10 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
n10 = {}
n10[5] = (1.326636069243e-16, 1.326727e-16)  # placeholder; replaced from receipt below

def load(name):
    with open(os.path.join(OUTDIR, name)) as f:
        return json.load(f)

r104 = load("104_x30_and_N10_certificates.json")
n10[5] = (r104['data']['x5_N10']['lower'], r104['data']['x5_N10']['upper'])

for X in [8, 13]:
    pd, lo, ub = certify(X, EV10)
    n10[X] = (lo, ub)
    checks['P-h1 x=%d N=10 PD certified' % X] = bool(pd)
    print("  x=%-3d N=10: PD=%s bracket=[%.6e, %.6e]  (%.0fs)"
          % (X, pd, lo, ub, time.time() - T0), flush=True)

BAND = {8: (3e-21, 3e-18), 13: (1e-24, 1e-21)}
for X in [8, 13]:
    lo, ub = n10[X]
    q = (lo + ub) / 2
    checks['P-h1 band x=%d: qmin in [%.0e, %.0e]' % (X, BAND[X][0], BAND[X][1])] = \
        bool(BAND[X][0] <= q <= BAND[X][1])

# ---------------- the fit ----------------
rows = []
for X in sorted(n10.keys()):
    lo, ub = n10[X]
    q = (lo + ub) / 2
    L = math.log(X)
    rows.append({'x': int(X), 'L': L, 'qmin': q,
                 'neg_ln_qmin': -math.log(q),
                 'c': -math.log(q) / (GAMMA1 * L),
                 'c_minus_1': -math.log(q) / (GAMMA1 * L) - 1.0})
data['n10_points'] = rows

A2 = np.array([[r['L'], 1.0] for r in rows])
y2 = np.array([r['neg_ln_qmin'] for r in rows])
Afit, Bfit = np.linalg.lstsq(A2, y2, rcond=None)[0]
resid = float(np.max(np.abs(A2 @ np.array([Afit, Bfit]) - y2)))
data['fit_affine_N10'] = {'A_slope': float(Afit), 'B_intercept': float(Bfit),
                          'max_resid_ln_units': resid,
                          'A_over_gamma1': float(Afit / GAMMA1)}
checks['P-h2 slope A in [0.9, 1.3]*gamma1'] = bool(
    0.9 * GAMMA1 <= Afit <= 1.3 * GAMMA1)

phi = float(golden_ratio)
CANDS = {'two_pi_over_49': 2 * math.pi / 49, 'one_over_49': 1.0 / 49,
         'wedge_1_over_6phi4': 1.0 / (6 * phi ** 4),
         'ln_two_pi': math.log(2 * math.pi),
         'gamma_plus_ln_pi': float(euler_gamma) + math.log(math.pi)}
ratio_table = {}
for name, val in CANDS.items():
    ratio_table['B/' + name] = float(Bfit / val)
    for r in rows:
        ratio_table['c_minus_1(x=%d)/%s' % (r['x'], name)] = float(
            r['c_minus_1'] / val)
data['candidate_ratios'] = ratio_table

# N = 6 certified ladder alongside (from receipts)
lad6 = {}
r100 = load("100_qw5_even_ball_pd.json")
lad6[5] = (r100['data']['qmin_certified_lower_bound'],
           r100['data']['qmin_certified_upper_bound'])
r102 = load("102_qw_ladder_ball_pd.json")
for row in r102['data']['windows']:
    lad6[int(row['x'])] = (row['lower_certified'], row['upper_certified'])
data['n6_ladder_ref'] = {str(k): [lad6[k][0], lad6[k][1]] for k in sorted(lad6)}

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
for r in rows:
    print("  x=%-3d L=%7.4f qmin=%13.6e  c=%8.5f  c-1=%9.5f"
          % (r['x'], r['L'], r['qmin'], r['c'], r['c_minus_1']))
print("  fit: -ln q = %.5f*L + %.5f   (A/gamma1 = %.5f, resid %.3f)"
      % (Afit, Bfit, Afit / GAMMA1, resid))
for name in CANDS:
    print("  B/%-22s = %10.4f" % (name, ratio_table['B/' + name]))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))

with open(os.path.join(OUTDIR, "120_hbar_floor_law_fit.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"prec_bits": PREC, "M_tower": M_TOWER,
                          "modes_N10": [int(k) for k in EV10]},
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/120_hbar_floor_law_fit.json")
