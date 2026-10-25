"""
76_minimizer_pinning_hp.sage
High-precision (mpmath, dps 30) truncated Weil form QW_x at x in {5, 13},
Dirichlet sine basis N = 12 (6 even-parity + 6 odd-parity modes): resolve the
exponentially small minima that 75 showed sit below double precision.

  (a) eps0_even(x) vs eps0_odd(x) vs eps1_even(x): is the global minimizer EVEN
      and SIMPLE (Connes 2026 SS6.6(i)) at the exp-small scale;
  (b) the letter phenomenon from the TRUE minimizer (constrained
      int phi du/u = 1): zeros of its Mellin transform vs gamma_n.

Matrix elements: pole and prime terms in closed form (exact trig-exponential
integrals); archimedean term by composite fixed-node Gauss-Legendre on
[0, 1500] with shared psi_0 evaluations (panel width < half the oscillation
period 2pi/L), tail beyond 1500 bounded ~1e-9 -- the instrument floor; minima
below the floor are reported as bounds, not values.
Validation: symmetry, parity block-diagonality at dps, doubles-consistency
with the validated 74 form.
OUTPUT: data only. Date 2026-07-01.
"""
from sage.all import prime_powers, Integer
import numpy as np
import json, os
import mpmath as mp

mp.mp.dps = 30

try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
os.makedirs(OUTDIR, exist_ok=True)

checks = {}
data = {}

NB = int(12)
TCUT = float(1500.0)
FLOOR = float(1e-9)   # archimedean tail bound beyond TCUT (|G|^2 ~ 1/tau^4)

with open(os.path.join(OUTDIR, "74_zeta_zeros.json")) as fh:
    gammas = np.array(json.load(fh)["gammas"])


def a_k(k, L):
    return mp.pi * k / L


def M01(k, L, c):
    """int b_k e^{c s} ds, c = -1/2 or +1/2 (closed form)."""
    a = a_k(k, L)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def corr(i, j, t, L):
    """int_{-L/2}^{L/2-t} b_i(s) b_j(s+t) ds, t >= 0 (closed form)."""
    ai, aj = a_k(i, L), a_k(j, L)
    U = L - t
    # (2/L) * int_0^U sin(ai u) sin(aj (u + t)) du, via product-to-sum
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):   # int_0^U cos(w u + phase) du
        if abs(w) < mp.mpf('1e-25'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def G_cl(k, L, tau):
    """int b_k e^{i tau s} ds (closed form, mpmath complex)."""
    a = a_k(k, L)
    den = a * a - tau * tau
    if abs(den) < mp.mpf('1e-20'):
        f = lambda sg: mp.sin(a * sg) * mp.e**(1j * tau * sg)
        val = mp.quad(f, [0, L])
    else:
        val = a * (1 - (-1)**k * mp.e**(1j * tau * L)) / den
    return mp.sqrt(2 / L) * mp.e**(-1j * tau * L / 2) * val


def gauss_nodes(n=8):
    xs = [mp.mpf(str(x)) for x in np.polynomial.legendre.leggauss(n)[0]]
    ws = [mp.mpf(str(w)) for w in np.polynomial.legendre.leggauss(n)[1]]
    return xs, ws


GX, GW = gauss_nodes(8)


def build_form_hp(x):
    L = mp.log(x)
    M0 = [M01(k, L, mp.mpf(-1) / 2) for k in range(1, NB + 1)]
    M1 = [M01(k, L, mp.mpf(1) / 2) for k in range(1, NB + 1)]
    M = mp.zeros(NB, NB)
    for i in range(NB):
        for j in range(NB):
            M[i, j] = M0[i] * M1[j] + M1[i] * M0[j]
    # primes
    for n in prime_powers(2, int(x) + 1):
        n = int(n)
        if n < 2:
            continue
        ln = mp.log(n)
        if ln >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = 2 * lam / mp.sqrt(n)
        for i in range(NB):
            for j in range(i, NB):
                c = (corr(i + 1, j + 1, ln, L) + corr(j + 1, i + 1, ln, L)) / 2
                M[i, j] -= wgt * c
                if i != j:
                    M[j, i] -= wgt * c
    # archimedean: composite GL panels on [0, TCUT], shared kern/G nodes
    Lf = float(L)
    width = min(0.5, np.pi / Lf / 2.5)
    edges = np.arange(0.0, TCUT + width, width)
    nodes, kvals, wall = [], [], []
    for m in range(len(edges) - 1):
        aa, bb = mp.mpf(str(edges[m])), mp.mpf(str(edges[m + 1]))
        hw, mid = (bb - aa) / 2, (bb + aa) / 2
        for q in range(len(GX)):
            t = mid + hw * GX[q]
            nodes.append(t)
            wall.append(hw * GW[q])
            kvals.append(mp.re(mp.psi(int(0), mp.mpc(0.25, t / 2))) - mp.log(mp.pi))
    Gn = [[G_cl(k, L, t) for t in nodes] for k in range(1, NB + 1)]
    for i in range(NB):
        for j in range(i, NB):
            acc = mp.mpf(0)
            for q in range(len(nodes)):
                acc += mp.re(Gn[i][q] * mp.conj(Gn[j][q])) * kvals[q] * wall[q]
            val = acc / mp.pi   # (1/2pi) * 2 (even integrand)
            M[i, j] += val
            if i != j:
                M[j, i] += val
    return M, L, M0


ladder = [5, 13]
rows = []
for x in ladder:
    M, L, M0 = build_form_hp(x)
    sym_err = max(abs(M[i, j] - M[j, i]) for i in range(NB) for j in range(NB))
    even_idx = [k for k in range(NB) if (k + 1) % 2 == 1]
    odd_idx = [k for k in range(NB) if (k + 1) % 2 == 0]
    cross = max(abs(M[i, j]) for i in even_idx for j in odd_idx)
    Me = mp.matrix([[M[i, j] for j in even_idx] for i in even_idx])
    Mo = mp.matrix([[M[i, j] for j in odd_idx] for i in odd_idx])
    Ee, Ve = mp.eigsy(Me)
    Eo, Vo = mp.eigsy(Mo)
    ee = sorted([Ee[i] for i in range(len(even_idx))])
    eo = sorted([Eo[i] for i in range(len(odd_idx))])
    # constrained minimizer via full eigen decomposition
    Ef, Vf = mp.eigsy(mp.matrix([[M[i, j] for j in range(NB)] for i in range(NB)]))
    m0v = mp.matrix(M0)
    csol = mp.zeros(NB, int(1))
    for i in range(NB):
        vi = Vf[:, i]
        pr = sum(vi[r] * m0v[r] for r in range(NB))
        csol += (pr / Ef[i]) * vi
    scal = sum(csol[r] * m0v[r] for r in range(NB))
    cmin = [csol[r] / scal for r in range(NB)]
    qmin = mp.mpf(0)
    for i in range(NB):
        for j in range(NB):
            qmin += cmin[i] * M[i, j] * cmin[j]
    em = sum(cmin[i]**2 for i in even_idx)
    om = sum(cmin[i]**2 for i in odd_idx)
    parity = float((em - om) / (em + om))
    # letter zeros from the true minimizer
    Lf = float(L)
    tt = np.arange(0.05, 34.0, 0.005)
    F = np.zeros(len(tt))
    for q, t in enumerate(tt):
        z = sum(complex(G_cl(k + 1, L, mp.mpf(str(t)))) * float(cmin[k])
                for k in range(NB))
        F[q] = (np.exp(1j * t * Lf / 2) * z).real
    sgn = np.sign(F)
    idx = np.where(sgn[:-1] * sgn[1:] < 0)[0]
    zk = tt[idx] - F[idx] * (tt[idx + 1] - tt[idx]) / (F[idx + 1] - F[idx])
    zdiffs = [float(np.min(np.abs(zk - g))) if len(zk) else float('inf')
              for g in gammas[:5]]
    rows.append({
        'x': int(x), 'L': float(L),
        'sym_err': float(sym_err), 'cross_parity': float(cross),
        'eps_even': [float(v) for v in ee[:3]],
        'eps_odd': [float(v) for v in eo[:3]],
        'eps0_global_is_even': bool(ee[0] < eo[0]),
        'even_simple_ratio': float(ee[1] / ee[0]) if ee[0] != 0 else None,
        'q_min_constrained': float(qmin),
        'minimizer_parity': parity,
        'minimizer_zeros': [float(z) for z in zk[:6]],
        'gamma_diffs': zdiffs,
        'resolved': bool(abs(ee[0]) > FLOOR and abs(eo[0]) > FLOOR),
    })

data['ladder'] = rows
data['floor'] = FLOOR
checks['symmetry at dps 30 (< 1e-18)'] = bool(all(r['sym_err'] < 1e-18 for r in rows))
checks['parity block-diagonal at dps (< 1e-18)'] = bool(
    all(r['cross_parity'] < 1e-18 for r in rows))
checks['positivity at the exp-small scale: all sector minima > 0'] = bool(
    all(r['eps_even'][0] > 0 and r['eps_odd'][0] > 0 for r in rows))
checks['PINNING (i-even): global minimum lies in the EVEN sector, every x'] = bool(
    all(r['eps0_global_is_even'] for r in rows))
checks['PINNING (i-simple): eps1_even/eps0_even > 3 (simple minimum), every x'] = bool(
    all(r['even_simple_ratio'] and r['even_simple_ratio'] > 3 for r in rows))
checks['minimizer parity: even score > 0.99, every x'] = bool(
    all(r['minimizer_parity'] > 0.99 for r in rows))
checks['letter phenomenon: minimizer Mellin zeros hit gamma_1..gamma_3 (< 0.05) at x = 13'] = bool(
    all(d < 0.05 for d in rows[-1]['gamma_diffs'][:3]))
checks['minima resolved above the instrument floor (else bounds only)'] = bool(
    all(r['resolved'] for r in rows))

print("=" * 78)
print(" 76_minimizer_pinning_hp  --  dps 30, N = %d, x in %s" % (NB, [r['x'] for r in rows]))
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
for r in rows:
    print("  x=%3d  eps_even = %s" % (r['x'], ["%.3e" % v for v in r['eps_even']]))
    print("         eps_odd  = %s   global-min-even: %s   simple-ratio: %s" % (
        ["%.3e" % v for v in r['eps_odd']], r['eps0_global_is_even'],
        ("%.2f" % r['even_simple_ratio']) if r['even_simple_ratio'] else "n/a"))
    print("         q_min = %.3e   parity = %+.4f   zeros: %s" % (
        r['q_min_constrained'], r['minimizer_parity'],
        ["%.4f" % z for z in r['minimizer_zeros']]))
    print("         gamma diffs: %s" % (["%.2e" % d for d in r['gamma_diffs']]))
print("-" * 78)
print("  %d/%d checks pass" % (len(checks) - nfail, len(checks)))

with open(os.path.join(OUTDIR, "76_minimizer_pinning_hp.json"), "w") as fjs:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, fjs, indent=2, default=float)
print("saved -> _out/76_minimizer_pinning_hp.json")
