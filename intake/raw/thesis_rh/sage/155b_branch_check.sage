"""
155b_branch_check.sage
Verification rider on 155: is the finite-difference "curvature" of the sorted
minimum a BRANCH ARTIFACT? At sigma = 1/2 +- h: (i) Rayleigh quotient of the
FIXED certified eigenvector v (the v-branch; M'(1/2)=0 so its curvature =
v^T M'' v / v^T v exactly); (ii) full eigenvalue list; (iii) overlap of each
off-line eigenvector with v (which branch continues v). Also prints stage-1's
qmin for the anchor-gate diagnosis. Data only. Date 2026-07-03.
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
EVEN6 = [1, 3, 5, 7, 9, 11]
X = 5
L = mp.log(X)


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


def arch_entry(i, j, sigma):
    A0 = A_sym(i, j, mp.mpf(0))
    s1, s2 = sigma, 1 - sigma

    def f(u):
        K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
        return (mp.e**(-2 * u) * A0 - K * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
    core = mp.quad(f, [EPS, L])
    patch = f(EPS) * EPS
    tail = -A0 * mp.log(1 - mp.e**(-2 * L))
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + patch) + tail


TEETH = []
for n in prime_powers(2, X + 1):
    n = int(n)
    if n >= 2 and mp.log(n) < L:
        TEETH.append((n, mp.log(n), mp.log(int(Integer(n).prime_factors()[0]))))


def build_form(sigma):
    n_m = len(EVEN6)
    legA = {k: M01(k, sigma - 1) for k in EVEN6}
    legB = {k: M01(k, sigma) for k in EVEN6}
    M = mp.zeros(n_m, n_m)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            M[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for (n, ln, lam) in TEETH:
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, n_m):
                c = A_sym(ki, EVEN6[J], ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I, ki in enumerate(EVEN6):
        for J in range(I, n_m):
            v = arch_entry(ki, EVEN6[J], sigma)
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M


NM = len(EVEN6)
out = {}

M0 = build_form(HALF)
E0, V0 = mp.eigsy(M0)
evs0 = [mp.mpf(E0[i]) for i in range(NM)]
order0 = sorted(range(NM), key=lambda i: evs0[i])
i0 = order0[0]
v = [V0[r, i0] for r in range(NM)]
vn = mp.sqrt(sum(x * x for x in v))
v = [x / vn for x in v]
out['qmin_half_thisrun'] = float(evs0[i0])
out['eigs_half'] = [float(evs0[i]) for i in order0]
print("  qmin(1/2) this pipeline = %.12e" % float(evs0[i0]), flush=True)

rows = []
for hs in ['0.005', '0.01', '0.02']:
    h = mp.mpf(hs)
    row = {'h': float(h)}
    for sgn, tag in [(1, 'plus'), (-1, 'minus')]:
        M = build_form(HALF + sgn * h)
        E, V = mp.eigsy(M)
        evs = [mp.mpf(E[i]) for i in range(NM)]
        order = sorted(range(NM), key=lambda i: evs[i])
        # Rayleigh quotient of the FIXED vector v
        Mv = [sum(M[r, c] * v[c] for c in range(NM)) for r in range(NM)]
        ray = sum(v[r] * Mv[r] for r in range(NM))
        # overlap of each eigenvector with v
        ovl = []
        for i in order:
            w = [V[r, i] for r in range(NM)]
            wn = mp.sqrt(sum(x * x for x in w))
            ovl.append(float(abs(sum(w[r] * v[r] for r in range(NM)) / wn)))
        row[tag] = {'sorted_eigs': [float(evs[i]) for i in order],
                    'rayleigh_fixed_v': float(ray),
                    'overlap_with_v_sorted': ovl}
    # branch curvature from the fixed-v Rayleigh (exact for the v-branch)
    row['d2_rayleigh'] = float((mp.mpf(repr(row['plus']['rayleigh_fixed_v']))
                                + mp.mpf(repr(row['minus']['rayleigh_fixed_v']))
                                - 2 * evs0[i0]) / (h * h))
    row['d2_sortedmin'] = float((mp.mpf(repr(row['plus']['sorted_eigs'][0]))
                                 + mp.mpf(repr(row['minus']['sorted_eigs'][0]))
                                 - 2 * evs0[i0]) / (h * h))
    rows.append(row)
    print("  h=%s  d2(Rayleigh|v) = %.6e   d2(sorted min) = %.6e" % (
        hs, row['d2_rayleigh'], row['d2_sortedmin']), flush=True)
    print("     overlaps(+h, sorted) =", ["%.3f" % o for o in
                                          row['plus']['overlap_with_v_sorted']],
          flush=True)
out['rows'] = rows
out['runtime_seconds'] = float(time.time() - T0)

with open(os.path.join(OUTDIR, "155b_branch_check.json"), "w") as f:
    json.dump(out, f, indent=1, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/155b_branch_check.json  (%.0fs)" % out['runtime_seconds'])
