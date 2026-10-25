"""
156b_block_identity_gate.sage
The identity gate 156 omitted: per-block finite-difference vs analytic
second sigma-derivatives on the {R,Q} 2x2 at sigma = 1/2 (pole / arch /
comb separately, entrywise). Localizes 156's 30% block-sum discrepancy
(-0.0425 analytic vs -0.0328 measured). Data only. Date 2026-07-03.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 30
T0 = time.time()

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")

HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')
X = 5
L = mp.log(X)
LO, HI0 = -L / 2, L / 2

with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json")) as f:
    r98 = json.load(f)
TAU = mp.mpf(repr([r for r in r98['data']['rows'] if r['x'] == 5][0]['tau_c']))


def I_exp(c, lo, hi):
    if abs(c) < mp.mpf('1e-30'):
        return hi - lo
    return (mp.e**(c * hi) - mp.e**(c * lo)) / c


def I_exp_cos(c, tau, phi, lo, hi):
    den = c * c + tau * tau

    def F(w):
        return mp.e**(c * w) * (c * mp.cos(tau * w + phi)
                                + tau * mp.sin(tau * w + phi)) / den
    return F(hi) - F(lo)


def m0(idx, c):
    if idx == 0:
        return (I_exp(c + HALF, LO, HI0) + I_exp(c - HALF, LO, HI0)) / 2
    return I_exp_cos(c, TAU, mp.mpf(0), LO, HI0)


def corr2(i, j, t):
    lo, hi = LO, HI0 - t
    if hi <= lo:
        return mp.mpf(0)
    if i == 0 and j == 0:
        return (mp.sinh(hi + t / 2) - mp.sinh(lo + t / 2)) / 2 \
            + mp.cosh(t / 2) * (hi - lo) / 2
    if i == 1 and j == 1:
        return (mp.sin(TAU * (2 * hi + t)) - mp.sin(TAU * (2 * lo + t))) \
            / (4 * TAU) + mp.cos(TAU * t) * (hi - lo) / 2
    if i == 0 and j == 1:
        return (I_exp_cos(HALF, TAU, TAU * t, lo, hi)
                + I_exp_cos(-HALF, TAU, TAU * t, lo, hi)) / 2
    return (mp.e**(t / 2) * I_exp_cos(HALF, TAU, mp.mpf(0), lo, hi)
            + mp.e**(-t / 2) * I_exp_cos(-HALF, TAU, mp.mpf(0), lo, hi)) / 2


def A2sym(i, j, u):
    return (corr2(i, j, u) + corr2(j, i, u)) / 2


TEETH = []
for n in prime_powers(2, X + 1):
    n = int(n)
    if n >= 2 and mp.log(n) < L:
        TEETH.append((n, mp.log(n), mp.log(int(Integer(n).prime_factors()[0]))))


def pole_M(sigma):
    legA = [m0(i, sigma - 1) for i in range(2)]
    legB = [m0(i, sigma) for i in range(2)]
    return [[legA[I] * legB[J] + legB[I] * legA[J] for J in range(2)]
            for I in range(2)]


def comb_M(sigma):
    M = [[mp.mpf(0)] * 2 for _ in range(2)]
    for (n, ln, lam) in TEETH:
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I in range(2):
            for J in range(2):
                M[I][J] -= wgt * A2sym(I, J, ln)
    return M


def arch_M(sigma):
    M = [[mp.mpf(0)] * 2 for _ in range(2)]
    for I in range(2):
        for J in range(2):
            A0 = A2sym(I, J, mp.mpf(0))
            s1, s2 = sigma, 1 - sigma

            def f(u):
                K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
                return (mp.e**(-2 * u) * A0 - K * A2sym(I, J, u)) \
                    / (1 - mp.e**(-2 * u))
            core = mp.quad(f, [EPS, L])
            M[I][J] = (-mp.euler - mp.log(mp.pi)) * A0 \
                + 2 * (core + f(EPS) * EPS) \
                - A0 * mp.log(1 - mp.e**(-2 * L))
    return M


def fd2(fun, h):
    Mp, Mm, M0 = fun(HALF + h), fun(HALF - h), fun(HALF)
    return [[(Mp[i][j] + Mm[i][j] - 2 * M0[i][j]) / (h * h) for j in range(2)]
            for i in range(2)]


# analytic blocks (156's formulas)
AN = {}
AN['pole'] = [[mp.diff(lambda s, I=I, J=J: m0(I, s - 1) * m0(J, s)
                       + m0(I, s) * m0(J, s - 1), HALF, n=2)
               for J in range(2)] for I in range(2)]
AN['comb'] = [[mp.mpf(0)] * 2 for _ in range(2)]
for (n, ln, lam) in TEETH:
    for I in range(2):
        for J in range(2):
            AN['comb'][I][J] -= lam * ln * ln * 2 * mp.mpf(n)**(-HALF) \
                * A2sym(I, J, ln)
AN['arch'] = [[-2 * mp.quad(lambda u, I=I, J=J:
                            u * u * (mp.e**(-HALF * u) + mp.e**(-HALF * u)) / 2
                            * A2sym(I, J, u) / (1 - mp.e**(-2 * u)), [EPS, L])
               for J in range(2)] for I in range(2)]

out = {}
h = mp.mpf('0.01')
for name, fun in [('pole', pole_M), ('comb', comb_M), ('arch', arch_M)]:
    FD = fd2(fun, h)
    dev = max(abs(FD[i][j] - AN[name][i][j]) for i in range(2) for j in range(2))
    out[name] = {'fd': [[float(FD[i][j]) for j in range(2)] for i in range(2)],
                 'analytic': [[float(AN[name][i][j]) for j in range(2)]
                              for i in range(2)],
                 'max_dev': float(dev)}
    print("  %s: max|FD - analytic| = %.3e" % (name, float(dev)), flush=True)
    print("     FD       :", [["%.5f" % out[name]['fd'][i][j] for j in range(2)]
                              for i in range(2)], flush=True)
    print("     analytic :", [["%.5f" % out[name]['analytic'][i][j]
                               for j in range(2)] for i in range(2)], flush=True)

out['runtime_seconds'] = float(time.time() - T0)
with open(os.path.join(OUTDIR, "156b_block_identity_gate.json"), "w") as f:
    json.dump(out, f, indent=1, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/156b_block_identity_gate.json  (%.0fs)"
      % out['runtime_seconds'])
