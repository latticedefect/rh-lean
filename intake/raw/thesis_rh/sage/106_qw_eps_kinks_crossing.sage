"""
106_qw_eps_kinks_crossing.sage
Epsilon-kink test (eps = 0.02) at x0 in {5, 6, 7}: certified qmin at x0 +/- eps
and x0, one-sided derivative of ln(qmin) vs L on each side, jump = s+ - s-;
plus the bottom TWO eigenvalues of the center matrix at each point (avoided-
crossing diagnosis for the 6.4-6.6 cliff seen in 105). Same instrument.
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
    for n in prime_powers(2, int(math.floor(X)) + 1):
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




EPS = 0.02
X0S = [5.0, 6.0, 7.0]
pts = []
for x0 in X0S:
    pts += [x0 - EPS, x0, x0 + EPS]
pts += [6.3, 6.45, 6.5, 6.55, 6.7]   # the 105 cliff region, bottom-two eigen tracking

res = {}
for X in pts:
    MB = build_matrix(X)
    Mc = np.array([[float(MB[I][J].mid()) for J in range(NE)] for I in range(NE)])
    ev = np.sort(np.linalg.eigvalsh(Mc))
    Lo0 = cholesky_factor(MB, 0)
    pd = Lo0 is not None
    ub, lo = None, 0.0
    if pd:
        v = [RBF(float(t)) for t in np.linalg.eigh(Mc)[1][:, 0]]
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
    res[X] = {'pd': pd, 'lo': lo, 'ub': ub, 'ev0': float(ev[0]), 'ev1': float(ev[1])}
    print("  x=%.2f PD=%s qmin=%.6e  ev1=%.4e  gap ev1/ev0=%.2f  (%.0fs)" % (
        X, pd, lo, float(ev[1]), float(ev[1]/ev[0]) if ev[0] > 0 else float('nan'),
        time.time() - T0), flush=True)

data['points'] = {("%.2f" % k): v for k, v in res.items()}
checks['E1 PD certified at all points'] = bool(all(v['pd'] for v in res.values()))

jumps = {}
for x0 in X0S:
    q = {X: 0.5 * (res[X]['lo'] + res[X]['ub']) for X in (x0 - EPS, x0, x0 + EPS)}
    Lm, L0, Lp = math.log(x0 - EPS), math.log(x0), math.log(x0 + EPS)
    sm = (math.log(q[x0]) - math.log(q[x0 - EPS])) / (L0 - Lm)
    sp = (math.log(q[x0 + EPS]) - math.log(q[x0])) / (Lp - L0)
    jumps[x0] = {'s_minus': sm, 's_plus': sp, 'jump': sp - sm}
data['eps_jumps'] = {("%.0f" % k): v for k, v in jumps.items()}
J = {k: v['jump'] for k, v in jumps.items()}
checks['E2 entry jumps at 5 and 7 both exceed 3x the control jump at 6'] = bool(
    abs(J[5.0]) > 3 * abs(J[6.0]) and abs(J[7.0]) > 3 * abs(J[6.0]))
r75 = J[7.0] / J[5.0] if J[5.0] != 0 else float('nan')
data['J7_over_J5'] = r75
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 106_qw_eps_kinks_crossing -- eps = 0.02 kinks + bottom-two eigen tracking")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
for x0 in X0S:
    jj = jumps[x0]
    print("  x0=%.0f  s-=%+.3f  s+=%+.3f  jump=%+.3f" % (x0, jj['s_minus'],
                                                         jj['s_plus'], jj['jump']))
print("  J(7)/J(5) = %.3f   candidates: comb 1.02 | gap 1.77 | weyl-ricci 2.83" % r75)
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "106_qw_eps_kinks_crossing.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"prec_bits": PREC, "M_tower": M_TOWER, "modes": EVEN,
                          "eps": EPS},
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/106_qw_eps_kinks_crossing.json")
