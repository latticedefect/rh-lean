"""
155c_diving_direction.sage
Rider on 155b: identify the off-line diving direction. At sigma = 1/2 +- h
compute the sorted-min eigenvector w and report its overlaps (raw numbers,
no hypothesis gates) against: (i) the pole-leg vector m0(k) = M01(k, -1/2)
(receipt 92's convention), (ii) the certified minimizer v, (iii) same for
the second-lowest eigenvector. Data only. Date 2026-07-03.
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
            val = arch_entry(ki, EVEN6[J], sigma)
            M[I, J] += val
            if I != J:
                M[J, I] += val
    return M


def unit(vec):
    nrm = mp.sqrt(sum(x * x for x in vec))
    return [x / nrm for x in vec]


def ovl(a, b):
    return float(abs(sum(a[r] * b[r] for r in range(len(a)))))


NM = len(EVEN6)
m0 = unit([M01(k, -HALF) for k in EVEN6])

M0 = build_form(HALF)
E0, V0 = mp.eigsy(M0)
evs0 = [mp.mpf(E0[i]) for i in range(NM)]
order0 = sorted(range(NM), key=lambda i: evs0[i])
v = unit([V0[r, order0[0]] for r in range(NM)])

out = {'overlap_v_m0_online': ovl(v, m0)}
print("  on-line: |<v, m0>| = %.6f" % out['overlap_v_m0_online'], flush=True)

rows = []
for hs in ['0.005', '0.01', '0.02']:
    h = mp.mpf(hs)
    row = {'h': float(h)}
    for sgn, tag in [(1, 'plus'), (-1, 'minus')]:
        M = build_form(HALF + sgn * h)
        E, V = mp.eigsy(M)
        evs = [mp.mpf(E[i]) for i in range(NM)]
        order = sorted(range(NM), key=lambda i: evs[i])
        w1 = unit([V[r, order[0]] for r in range(NM)])
        w2 = unit([V[r, order[1]] for r in range(NM)])
        row[tag] = {
            'eig_min': float(evs[order[0]]),
            'ovl_min_m0': ovl(w1, m0), 'ovl_min_v': ovl(w1, v),
            'ovl_2nd_m0': ovl(w2, m0), 'ovl_2nd_v': ovl(w2, v)}
    rows.append(row)
    p = row['plus']
    print("  h=%s (+): min-eig %.3e  |<w,m0>|=%.4f |<w,v>|=%.4f ; 2nd: m0 %.4f v %.4f"
          % (hs, p['eig_min'], p['ovl_min_m0'], p['ovl_min_v'],
             p['ovl_2nd_m0'], p['ovl_2nd_v']), flush=True)
out['rows'] = rows
out['runtime_seconds'] = float(time.time() - T0)

with open(os.path.join(OUTDIR, "155c_diving_direction.json"), "w") as f:
    json.dump(out, f, indent=1, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/155c_diving_direction.json  (%.0fs)" % out['runtime_seconds'])
