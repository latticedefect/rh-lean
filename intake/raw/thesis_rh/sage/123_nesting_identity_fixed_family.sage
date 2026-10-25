"""
123_nesting_identity_fixed_family.sage
The window form on a FIXED mode family across levels. Modes: the x = 5
N = 6 even sines (a_k = pi*k/L5, support [-L5/2, L5/2], L5 = ln 5).
For x' in {8, 13, 30}: assemble the form with teeth n <= x', where a tooth
at t = ln n contributes through the autocorrelation of the fixed family
(zero for t >= L5: the shifted supports are disjoint — arithmetic fact,
n >= 5 <=> ln n >= L5). Reported: (a) the blind closed-form corr value at
beyond-support teeth (the formula evaluated outside its derivation range);
(b) the overlap length max(0, L5 - t) per tooth; (c) entrywise max
|M_{x'} - M_5| for the guarded assembly; (d) qmin and Cholesky-factor
entrywise max diff. Ball instrument as in 100/102/120/121/122. Date
2026-07-02.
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
PI = RBF(pi)
GAMMA = RBF(euler_gamma)
M_TOWER = 64
X_MODES = 5
EVEN = [1, 3, 5, 7, 9, 11]
NE = len(EVEN)
L5 = RBF(X_MODES).log()


def a_k(k):
    return PI * k / L5


def M01(k, c):
    a = a_k(k)
    c = RBF(c)
    return (RBF(2) / L5).sqrt() * (-c * L5 / 2).exp() * a * \
        (1 - RBF(-1) ** k * (c * L5).exp()) / (a * a + c * c)


def corr_blind(i, j, t):
    """The closed form evaluated with no support guard (valid only t in
    [0, L5]; beyond, it reports what an unguarded pipeline would drink)."""
    ai, aj = a_k(i), a_k(j)
    U = L5 - t
    d, ss = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase, wz):
        if wz:
            return U * phase.cos()
        return ((w * U + phase).sin() - phase.sin()) / w
    return (1 / L5) * (C(d, -ph, i == j) - C(ss, ph, False))


def A_sym_guarded(i, j, t):
    if not (t < L5):
        return RBF(0)
    return (corr_blind(i, j, t) + corr_blind(j, i, t)) / 2


def I_sin(s, a):
    z = CBF(-s, a)
    return ((z * CBF(L5)).exp() - 1) / z


def I_ucos(s, a):
    z = CBF(-s, a)
    zL = z * CBF(L5)
    return (zL.exp() * (zL - 1) + 1) / (z * z)


def LA(i, j, s):
    ai, aj = a_k(i), a_k(j)
    if i == j:
        z = CBF(-s, ai)
        Jcos = (((z * CBF(L5)).exp() - 1) / z).real()
        Ku = I_ucos(s, ai).real()
        Isn = I_sin(s, ai).imag()
        return (1 / L5) * (L5 * Jcos - Ku + Isn / ai)
    d, ss = ai - aj, ai + aj
    ci = (1 / L5) * (1 / ss - 1 / d)
    cj = (1 / L5) * (1 / d + 1 / ss)
    return ci * I_sin(s, ai).imag() + cj * I_sin(s, aj).imag()


def tail_exact(i, j, M):
    Mb = RBF(M)
    smin = 2 * Mb + RBF(1) / 2
    ai, aj = a_k(i), a_k(j)

    def geo_bound(coefabs):
        C = coefabs * (L5 * smin + 2) / (smin * smin)
        return C * (-smin * L5).exp() / (1 - (-2 * L5).exp())
    if i == j:
        a = ai
        alpha = CBF(RBF(1) / 4, a / 2)
        psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
        psi1 = RBF(Mb + 1).psi()
        z2A = CBF(2).zeta(CBF(Mb) + alpha)
        rat = (psiA.real() - psi1) + z2A.real() / (2 * L5) - psiA.imag() / (L5 * a)
        gb = geo_bound(2 * (1 / L5) * (L5 + 1 + 1 / a) * (1 + smin * L5))
    else:
        d, ss = ai - aj, ai + aj
        ci = (1 / L5) * (1 / ss - 1 / d)
        cj = (1 / L5) * (1 / d + 1 / ss)
        rat = RBF(0)
        for (c, a) in [(ci, ai), (cj, aj)]:
            alpha = CBF(RBF(1) / 4, a / 2)
            psiA = CBF(Mb + alpha.real(), alpha.imag()).psi()
            rat += -2 * c * (psiA.imag() / 2)
        gb = geo_bound(2 * (abs(ci) + abs(cj)))
    return rat.add_error(gb.upper())


def arch_tower(i, j):
    A0 = A_sym_guarded(i, j, RBF(0))
    acc = (-GAMMA - PI.log()) * A0
    for m in range(M_TOWER):
        s = RBF(2 * m) + RBF(1) / 2
        acc += A0 / (m + 1) - 2 * LA(i, j, s)
    acc += tail_exact(i, j, M_TOWER)
    return acc


def build_fixed_family(X_teeth):
    M0 = {k: M01(k, RBF(-1) / 2) for k in EVEN}
    M1 = {k: M01(k, RBF(1) / 2) for k in EVEN}
    MB = [[RBF(0)] * NE for _ in range(NE)]
    for I, ki in enumerate(EVEN):
        for J, kj in enumerate(EVEN):
            MB[I][J] = M0[ki] * M1[kj] + M1[ki] * M0[kj]
    for n in prime_powers(2, X_teeth + 1):
        n = int(n)
        ln = RBF(n).log()
        lam = RBF(int(Integer(n).prime_factors()[0])).log()
        wgt = 2 * lam / RBF(n).sqrt()
        for I, ki in enumerate(EVEN):
            for J, kj in enumerate(EVEN):
                if J >= I:
                    c = A_sym_guarded(ki, kj, ln)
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


# (a)+(b): beyond-support teeth — blind closed form vs overlap arithmetic
beyond = []
for n in [5, 7, 8, 9, 11, 13, 16, 25, 27, 29]:
    t = RBF(n).log()
    overlap = max(0.0, float((L5 - t).mid()))
    blind_max = max(abs(float(corr_blind(i, j, t).mid()))
                    for i in EVEN for j in EVEN)
    beyond.append({'n': int(n), 'ln_n': float(t.mid()), 'overlap': overlap,
                   'blind_corr_max': blind_max})
data['beyond_support_teeth'] = beyond
blind_nonzero = max(b['blind_corr_max'] for b in beyond if b['n'] > 5)
checks['P-123a blind closed form nonzero beyond support (max > 1e-3)'] = \
    bool(blind_nonzero > 1e-3)
checks['P-123b overlap empty for all n >= 5'] = \
    bool(all(b['overlap'] <= 0.0 for b in beyond))

# (c)+(d): guarded assembly across levels
M5 = build_fixed_family(5)
Lo5 = cholesky_factor(M5, 0)
qmin5 = None
if Lo5 is not None:
    lo_b, hi_b = RBF(0), RBF("1e-10")
    for _ in range(90):
        mid = (lo_b + hi_b) / 2
        if cholesky_factor(M5, mid) is not None:
            lo_b = mid
        else:
            hi_b = mid
    qmin5 = float(lo_b.lower())
data['qmin_x5'] = qmin5

REF_QMIN = 4.805644784236e-13
checks['x=5 family qmin reproduces certified 4.8056e-13 (rel 1e-9)'] = \
    bool(qmin5 is not None and abs(qmin5 - REF_QMIN) / REF_QMIN < 1e-9)

lvl_rows = []
for XP in [8, 13, 30]:
    MX = build_fixed_family(XP)
    entry_max = max(abs(float((MX[I][J] - M5[I][J]).mid()))
                    for I in range(NE) for J in range(NE))
    rad_max = max(float(MX[I][J].rad()) + float(M5[I][J].rad())
                  for I in range(NE) for J in range(NE))
    LoX = cholesky_factor(MX, 0)
    chol_max = max(abs(float((LoX[I][J] - Lo5[I][J]).mid()))
                   for I in range(NE) for J in range(NE))
    lvl_rows.append({'x_teeth': int(XP), 'entry_max_dev': entry_max,
                     'ball_width_bound': rad_max, 'chol_max_dev': chol_max})
    checks['P-123c M_%d|family == M_5 (dev <= ball width)' % XP] = \
        bool(entry_max <= max(rad_max, 1e-60))
    print("  x'=%-3d entry_dev=%.3e (ballw %.3e)  chol_dev=%.3e  (%.0fs)"
          % (XP, entry_max, rad_max, chol_max, time.time() - T0), flush=True)
data['levels'] = lvl_rows

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  blind corr max beyond support: %.4f ; qmin(x=5 family) = %.9e"
      % (blind_nonzero, qmin5))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))

with open(os.path.join(OUTDIR, "123_nesting_identity_fixed_family.json"),
          "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"prec_bits": PREC, "M_tower": M_TOWER,
                          "modes": [int(k) for k in EVEN],
                          "x_modes": X_MODES},
               "all_pass": bool(all(checks.values()))}, f, indent=2,
              default=float)
print("saved -> _out/123_nesting_identity_fixed_family.json")
