"""
98_delta_cell_ghost_kappa.sage
The delta-cell mechanism tests (registered in the ledger before this run):
  P1  ONE-CELL INVARIANCE: central-well width tau_c (first zero crossing of
      V = k - comb) satisfies tau_c * L / pi in [0.5, 2.5] at every window
      x in {3,4,5,6,8,10,13}; also record depth V(0), comb(0), and the central
      delta-strength S_c = int_0^{tau_c} |V| dtau.
  P2  GHOST DECAY = THRESHOLD RESONANCE: the ghost eigenvector of A - P
      (6 even modes, u-form build of 95) reconstructed as g(w) on the half-window,
      fitted to e^{-kappa w} on w in [0.15, 0.45]*(L/2): kappa in [0.2, 1.0] at
      every window and compared to the threshold value 1/2.
OUTPUT: data only.  Date 2026-07-02.
"""
from sage.all import prime_powers, Integer
import mpmath as mp
import json, os, time

mp.mp.dps = 25
T0 = time.time()

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

checks = {}
data = {}

HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')
EVEN6 = [1, 3, 5, 7, 9, 11]


def k_arch(tau):
    return mp.re(mp.psi(0, mp.mpc(0.25, tau / 2))) - mp.log(mp.pi)


def comb(x, tau):
    tot = mp.mpf(0)
    L = mp.log(x)
    for n in prime_powers(2, int(x) + 1):
        n = int(n)
        if n < 2 or mp.log(n) >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        tot += 2 * lam / mp.sqrt(n) * mp.cos(tau * mp.log(n))
    return tot


def V(x, tau):
    return k_arch(tau) - comb(x, tau)


def build_ctx(x, modes):
    L = mp.log(x)

    def a_k(k):
        return mp.pi * k / L

    def M01(k, c):
        a = a_k(k)
        return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
            (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)

    def corr(i, j, t):
        ai, aj = a_k(i), a_k(j)
        U = L - t
        d, ssum = ai - aj, ai + aj
        ph = aj * t

        def C(w, phase):
            if abs(w) < mp.mpf('1e-30'):
                return U * mp.cos(phase)
            return (mp.sin(w * U + phase) - mp.sin(phase)) / w
        return (1 / L) * (C(d, -ph) - C(ssum, ph))

    def A_sym(i, j, u):
        return (corr(i, j, u) + corr(j, i, u)) / 2

    def arch(i, j):
        A0 = A_sym(i, j, mp.mpf(0))

        def f(u):
            return (mp.e**(-2 * u) * A0 - mp.e**(-u / 2) * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
        return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (mp.quad(f, [EPS, L]) + f(EPS) * EPS) \
            - A0 * mp.log(1 - mp.e**(-2 * L))
    return {'x': int(x), 'L': L, 'modes': list(modes), 'a_k': a_k, 'M01': M01,
            'corr': corr, 'A_sym': A_sym, 'arch': arch}


def build_AP(ctx):
    modes = ctx['modes']
    n_m = len(modes)
    AP = mp.zeros(n_m, n_m)
    for n in prime_powers(2, ctx['x'] + 1):
        n = int(n)
        if n < 2 or mp.log(n) >= ctx['L']:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = 2 * lam / mp.sqrt(n)
        for I, ki in enumerate(modes):
            for J in range(I, n_m):
                kj = modes[J]
                c = ctx['A_sym'](ki, kj, mp.log(n))
                AP[I, J] -= wgt * c
                if I != J:
                    AP[J, I] -= wgt * c
    for I, ki in enumerate(modes):
        for J in range(I, n_m):
            kj = modes[J]
            v = ctx['arch'](ki, kj)
            AP[I, J] += v
            if I != J:
                AP[J, I] += v
    return AP


rows = []
for x in [3, 4, 5, 6, 8, 10, 13]:
    L = mp.log(x)
    # P1: first crossing of V
    tau = mp.mpf('1e-4')
    step = mp.mpf('0.05')
    v0 = V(x, tau)
    tprev = tau
    while tau < 60 and V(x, tau) < 0:
        tprev = tau
        tau += step
    a, b = tprev, tau
    for _ in range(60):
        m = (a + b) / 2
        if V(x, m) < 0:
            a = m
        else:
            b = m
    tau_c = (a + b) / 2
    cell = float(tau_c * L / mp.pi)
    Sc = mp.quad(lambda t: -V(x, t), [mp.mpf('1e-6'), tau_c])
    # P2: ghost decay fit
    ctx = build_ctx(x, EVEN6)
    AP = build_AP(ctx)
    Eb, Vb = mp.eigsy(AP)
    ebl = [mp.mpf(Eb[i]) for i in range(6)]
    imin = min(range(6), key=lambda i: ebl[i])
    cvec = [Vb[r, imin] for r in range(6)]

    def g_ghost(w):
        # even reconstruction; w = distance from the mirror (centered coordinate)
        s = w + L / 2
        return sum(cvec[r] * mp.sqrt(2 / L) * mp.sin(ctx['a_k'](EVEN6[r]) * s)
                   for r in range(6))
    wlo, whi = mp.mpf('0.15') * L / 2, mp.mpf('0.45') * L / 2
    npts = 12
    ws = [wlo + (whi - wlo) * i / (npts - 1) for i in range(npts)]
    lg = [mp.log(abs(g_ghost(w))) for w in ws]
    n = len(ws)
    sw = sum(ws); sl = sum(lg)
    sww = sum(w * w for w in ws); swl = sum(ws[i] * lg[i] for i in range(n))
    kappa = -float((n * swl - sw * sl) / (n * sww - sw * sw))
    rows.append({'x': int(x), 'V0': float(V(x, mp.mpf('1e-6'))),
                 'comb0': float(comb(x, mp.mpf(0))), 'tau_c': float(tau_c),
                 'cell_2WT': cell, 'delta_strength': float(Sc),
                 'ghost_eig': float(min(ebl)), 'kappa_fit': kappa})
    print("  x=%2d tau_c=%.4f cell=%.3f depth=%.3f S_c=%.3f kappa=%.4f (%.0fs)" % (
        x, float(tau_c), cell, rows[-1]['V0'], float(Sc), kappa, time.time() - T0),
        flush=True)

data['rows'] = rows
checks['P1 one-cell invariance: tau_c * L / pi in [0.5, 2.5] at every window'] = bool(
    all(0.5 <= r['cell_2WT'] <= 2.5 for r in rows))
checks['P2 ghost decay kappa in [0.2, 1.0] at every window (threshold value 1/2)'] = bool(
    all(0.2 <= r['kappa_fit'] <= 1.0 for r in rows))
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 98_delta_cell_ghost_kappa -- one-cell invariance and the threshold resonance")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
for r in rows:
    print("  x=%2d  tau_c=%.4f  cell=%.3f  V(0)=%.3f  S_c=%.3f  kappa=%.4f" % (
        r['x'], r['tau_c'], r['cell_2WT'], r['V0'], r['delta_strength'], r['kappa_fit']))
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/98_delta_cell_ghost_kappa.json")
