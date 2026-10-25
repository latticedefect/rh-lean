"""
104_x30_and_N10_certificates.sage
Certified ball runs (same instrument as 100/102/103: 256-bit ball closed forms,
exact digamma/Hurwitz tower tail, interval Cholesky + inverse-iteration
Rayleigh), registered in proof.md 2026-07-02:
  (i)  x = 30, N = 6 even modes (out-of-sample: registered qmin in
       [7e-23, 1.5e-20], c in [0.95, 1.06]);
  (ii) x = 5, N = 10 even modes (section-vs-window gap at certified grade;
       receipt 96 float value at N = 10: 1.33e-16).
Also: the c(x) ladder from receipts 100/102/103 + the new x = 30 point;
candidate-constant ratios (data only). Date 2026-07-02.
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
    NE = len(EVEN)
    MB = build_matrix(X, EVEN)
    Mc = np.array([[float(MB[I][J].mid()) for J in range(NE)] for I in range(NE)])
    Lo0 = cholesky_factor(MB, 0, NE)
    pd = Lo0 is not None
    ub, lo = None, 0.0
    if pd:
        v = [RBF(float(x)) for x in np.linalg.eigh(Mc)[1][:, 0]]
        for _ in range(6):
            v = chol_solve(Lo0, v, NE)
            nrm = sum((vi * vi for vi in v), RBF(0)).sqrt()
            v = [vi / nrm for vi in v]
        num = sum(v[I] * MB[I][J] * v[J] for I in range(NE) for J in range(NE))
        den = sum((vi * vi for vi in v), RBF(0))
        ub = float((num / den).upper())
        lo_b, hi_b = RBF(0), RBF(2) * RBF(ub)
        for _ in range(80):
            mid = (lo_b + hi_b) / 2
            if cholesky_factor(MB, mid, NE) is not None:
                lo_b = mid
            else:
                hi_b = mid
        lo = float(lo_b.lower())
    return pd, lo, ub


# ---------------- (i) x = 30, N = 6 ----------------
EV6 = [1, 3, 5, 7, 9, 11]
pd30, lo30, ub30 = certify(30, EV6)
L30 = math.log(30.0)
c30 = -math.log((lo30 + ub30) / 2) / (GAMMA1 * L30) if pd30 else None
data['x30_N6'] = {'pd': bool(pd30), 'lower': lo30, 'upper': ub30, 'c': c30}
checks['P1 x=30 PD certified'] = bool(pd30)
checks['P2 REGISTERED qmin(30) in [7e-23, 1.5e-20]'] = bool(
    pd30 and 7e-23 <= lo30 and ub30 <= 1.5e-20)
checks['P3 REGISTERED c(30) in [0.95, 1.06]'] = bool(
    pd30 and 0.95 <= c30 <= 1.06)
print("  x=30 N=6: PD=%s bracket=[%.6e, %.6e] c=%.5f  (%.0fs)"
      % (pd30, lo30, ub30, c30, time.time() - T0), flush=True)

# ---------------- (ii) x = 5, N = 10 ----------------
EV10 = [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]
pd5, lo5, ub5 = certify(5, EV10)
data['x5_N10'] = {'pd': bool(pd5), 'lower': lo5, 'upper': ub5,
                  'receipt96_float_N10': 1.33e-16,
                  'x5_N6_certified': 4.805644784236e-13}
checks['P4 x=5 N=10 PD certified'] = bool(pd5)
print("  x=5 N=10: PD=%s bracket=[%.6e, %.6e]  (%.0fs)"
      % (pd5, lo5, ub5, time.time() - T0), flush=True)

# ---------------- ladder table with x = 30 appended ----------------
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
r103 = load("103_bracket_scaling_x20.json")
lad[20] = (r103['data']['x20']['lower'], r103['data']['x20']['upper'])
lad[30] = (lo30, ub30)
table = []
for x in sorted(lad.keys()):
    lo, ub = lad[x]
    q = (lo + ub) / 2
    Lx = math.log(x)
    table.append({'x': int(x), 'qmin': q, 'c': -math.log(q) / (GAMMA1 * Lx)})
data['ladder'] = table

# c_inf fits on the last four and last five points (data)
for tag, tail in [('last4', table[-4:]), ('last5', table[-5:])]:
    A2 = np.array([[1.0, 1.0 / math.log(r['x'])] for r in tail])
    y2 = np.array([r['c'] for r in tail])
    cinf, bb = np.linalg.lstsq(A2, y2, rcond=None)[0]
    data['fit_c_' + tag] = {'c_inf': float(cinf), 'b': float(bb)}

# candidate ratios for the floor-law constant (data only)
cands = {'one': 1.0, 'two_pi_over_49': 2 * math.pi / 49,
         'wedge_1_over_6phi4': 1.0 / (6 * ((1 + math.sqrt(5)) / 2) ** 4),
         'forty_nine': 49.0}
if pd5:
    q5c = (lo5 + ub5) / 2
    L5 = math.log(5.0)
    floor_c = -math.log(q5c) / (GAMMA1 * L5)
    data['x5_floor'] = {'c_N10': float(floor_c),
                        'c_N6': -math.log(4.805644784236e-13) / (GAMMA1 * L5),
                        'candidate_ratios': {k: float((floor_c - 1.0) / v)
                                             for k, v in cands.items()}}

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
for r in table:
    print("  x=%-4d qmin=%14.6e  c=%.5f" % (r['x'], r['qmin'], r['c']))
print("  c_inf(last4) = %.4f  c_inf(last5) = %.4f"
      % (data['fit_c_last4']['c_inf'], data['fit_c_last5']['c_inf']))
if pd5:
    print("  x=5: c(N=6) = %.4f -> c(N=10) = %.4f" %
          (data['x5_floor']['c_N6'], data['x5_floor']['c_N10']))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))

with open(os.path.join(OUTDIR, "104_x30_and_N10_certificates.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"prec_bits": PREC, "M_tower": M_TOWER},
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/104_x30_and_N10_certificates.json")
