"""
103_bracket_scaling_x20.sage
Scaling analysis of the certified window brackets (receipts 100, 102) against
gamma_1 * L, L = log x, gamma_1 = 14.134725...; plus a certified run at the
out-of-sample window x = 20 (same instrument as 100/102: 256-bit ball closed
forms, exact tower tail, interval Cholesky + inverse-iteration Rayleigh).
Reports: c(x) = -ln(qmin)/(gamma_1 L) at all certified windows; affine fit of
-ln(qmin) vs gamma_1 L on the last five windows; c = c_inf + b/L fit on the
last four; the x = 20 certified bracket vs the registered interval
[7e-22, 5e-20]; fitted constants printed beside 1, 2*pi/49, 49 (ratios only).
OUTPUT: data only. Date 2026-07-02.
"""
from sage.all import (RealBallField, ComplexBallField, pi, euler_gamma,
                      prime_powers, Integer)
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

EVEN = [1, 3, 5, 7, 9, 11]
NE = len(EVEN)
PI = RBF(pi)
GAMMA = RBF(euler_gamma)
M_TOWER = 64


def build_matrix(X):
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


def cholesky_factor(MB, q):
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


def chol_solve(Lo, b):
    y = [RBF(0)] * NE
    for i in range(NE):
        y[i] = (b[i] - sum((Lo[i][r] * y[r] for r in range(i)), RBF(0))) / Lo[i][i]
    x = [RBF(0)] * NE
    for i in reversed(range(NE)):
        x[i] = (y[i] - sum((Lo[r][i] * x[r] for r in range(i + 1, NE)), RBF(0))) / Lo[i][i]
    return x


def certify(X):
    MB = build_matrix(X)
    Mc = np.array([[float(MB[I][J].mid()) for J in range(NE)] for I in range(NE)])
    Lo0 = cholesky_factor(MB, 0)
    pd = Lo0 is not None
    ub, lo = None, 0.0
    if pd:
        v = [RBF(float(x)) for x in np.linalg.eigh(Mc)[1][:, 0]]
        for _ in range(4):
            v = chol_solve(Lo0, v)
            nrm = sum((vi * vi for vi in v), RBF(0)).sqrt()
            v = [vi / nrm for vi in v]
        num = sum(v[I] * MB[I][J] * v[J] for I in range(NE) for J in range(NE))
        den = sum((vi * vi for vi in v), RBF(0))
        ub = float((num / den).upper())
        lo_b, hi_b = RBF(0), RBF(2) * RBF(ub)
        for _ in range(70):
            mid = (lo_b + hi_b) / 2
            if cholesky_factor(MB, mid) is not None:
                lo_b = mid
            else:
                hi_b = mid
        lo = float(lo_b.lower())
    return pd, lo, ub


# ---------------- certified ladder from receipts + x = 20 ----------------
def load(name):
    with open(os.path.join(OUTDIR, name)) as f:
        return json.load(f)

lad = {}
r100 = load("100_qw5_even_ball_pd.json")
lad[5] = (r100['data']['qmin_certified_lower_bound'],
          r100['data']['qmin_certified_upper_bound'])
r102 = load("102_qw_ladder_ball_pd.json")
for row in r102['data']['windows']:
    lad[int(row['x'])] = (row['lower_certified'], row['upper_certified'])

pd20, lo20, ub20 = certify(20)
lad[20] = (lo20, ub20)
data['x20'] = {'pd_certified': bool(pd20), 'lower': lo20, 'upper': ub20}
checks['P1 x=20 PD certified'] = bool(pd20)
checks['P2 REGISTERED out-of-sample: certified qmin(20) in [7e-22, 5e-20]'] = bool(
    pd20 and 7e-22 <= lo20 and ub20 <= 5e-20)
print("  x=20: PD=%s bracket=[%.6e, %.6e]  (%.0fs)" % (pd20, lo20, ub20,
                                                       time.time() - T0), flush=True)

# ---------------- the c(x) table and fits ----------------
xs = sorted(lad.keys())
table = []
for x in xs:
    lo, ub = lad[x]
    q = (lo + ub) / 2
    Lx = math.log(x)
    c = -math.log(q) / (GAMMA1 * Lx)
    table.append({'x': x, 'L': Lx, 'qmin': q, 'neg_ln_qmin': -math.log(q),
                  'gamma1_L': GAMMA1 * Lx, 'c': c})
data['ladder'] = table

# affine fit -ln q = m*(gamma1 L) + b on the last five windows
tail5 = table[-5:]
A = np.array([[r['gamma1_L'], 1.0] for r in tail5])
y = np.array([r['neg_ln_qmin'] for r in tail5])
m5, b5 = np.linalg.lstsq(A, y, rcond=None)[0]
resid5 = float(np.max(np.abs(A @ np.array([m5, b5]) - y)))
data['fit_affine_last5'] = {'slope_c': float(m5), 'intercept': float(b5),
                            'max_resid': resid5,
                            'rate_per_L': float(m5 * GAMMA1),
                            'gamma1_minus_rate': float(GAMMA1 - m5 * GAMMA1)}

# c = c_inf + b/L on the last four
tail4 = table[-4:]
A2 = np.array([[1.0, 1.0 / r['L']] for r in tail4])
y2 = np.array([r['c'] for r in tail4])
cinf, bb = np.linalg.lstsq(A2, y2, rcond=None)[0]
data['fit_c_last4'] = {'c_inf': float(cinf), 'b': float(bb)}

# constants beside candidates (ratios only; no claim)
cands = {'one': 1.0, 'two_pi_over_49': 2 * math.pi / 49, 'forty_nine': 49.0,
         'gamma1': GAMMA1, 'pi': math.pi}
diag = {}
for name, val in cands.items():
    diag['slope_c/' + name] = float(m5 / val)
    diag['intercept/' + name] = float(b5 / val)
    diag['gap_rate/' + name] = float((GAMMA1 - m5 * GAMMA1) / val)
data['constant_ratios'] = diag

checks['S1 c(x) within [0.9, 1.3] at every certified window'] = bool(
    all(0.9 < r['c'] < 1.3 for r in table))
checks['S2 affine fit residual (last 5) < 0.5 in ln units'] = bool(resid5 < 0.5)

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 103_bracket_scaling_x20 -- the certified brackets vs gamma_1 * L")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  %-4s %8s %14s %12s %10s" % ("x", "L", "qmin", "gamma1*L", "c"))
for r in table:
    print("  %-4d %8.4f %14.6e %12.4f %10.5f" % (r['x'], r['L'], r['qmin'],
                                                 r['gamma1_L'], r['c']))
print("-" * 78)
print("  affine (last 5): -ln q = %.5f*(g1 L) + %.4f   max resid %.3f" % (m5, b5, resid5))
print("  rate/L = %.4f   gamma1 - rate = %.4f" % (m5 * GAMMA1, GAMMA1 - m5 * GAMMA1))
print("  c-fit (last 4): c_inf = %.4f  b = %.4f" % (cinf, bb))
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "103_bracket_scaling_x20.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"prec_bits": PREC, "M_tower": M_TOWER, "modes": EVEN},
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/103_bracket_scaling_x20.json")
