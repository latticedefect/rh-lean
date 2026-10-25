"""
157_clock_component.sage
The corrected 157 (see the reassembly entry in proof.md): the third
component of the off-line dive = the antisymmetric pole-leg assembly
D(sigma) = leg(sigma) - leg(1-sigma) (the window's golden block / the
clock, the FE involution's 2-cycle difference; vanishes identically at
sigma = 1/2). Instrument at x = 5, EVEN6 modes: for h in {0.005, 0.01,
0.02}, sigma = 1/2 + h: the sorted-min (diving) eigenvector w of
M(sigma); captures of w in span{m0}, span{m0, Q}, span{m0, Q, D},
span{m0, D}; the D-alone overlap; same for the certified v. All
vectors in mode coordinates (legs are M01 values; Q is the cell-hum
expansion; m0 = M01(., -1/2)). Prediction P-157a-prime: capture(w) in
{m0, Q, D} >= 0.8 with the gain carried by D. Data only. 2026-07-03.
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

checks = {}
data = {}
HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')
X = 5
L = mp.log(X)
LO, HI0 = -L / 2, L / 2
EVEN6 = [1, 3, 5, 7, 9, 11]
NM = len(EVEN6)

with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json")) as f:
    r98 = json.load(f)
TAU = mp.mpf(repr([r for r in r98['data']['rows'] if r['x'] == 5][0]['tau_c']))


def a_k(k):
    return mp.pi * k / L


def M01(k, c):
    a = a_k(k)
    return mp.sqrt(2 / L) * mp.e**(-c * L / 2) * a * \
        (1 - (-1)**k * mp.e**(c * L)) / (a * a + c * c)


def corr6(i, j, t):
    ai, aj = a_k(i), a_k(j)
    U = L - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L) * (C(d, -ph) - C(ssum, ph))


def A6sym(i, j, u):
    return (corr6(i, j, u) + corr6(j, i, u)) / 2


def I_exp_cos(c, tau, phi, lo, hi):
    den = c * c + tau * tau

    def F(w):
        return mp.e**(c * w) * (c * mp.cos(tau * w + phi)
                                + tau * mp.sin(tau * w + phi)) / den
    return F(hi) - F(lo)


TEETH = []
for n in prime_powers(2, X + 1):
    n = int(n)
    if n >= 2 and mp.log(n) < L:
        TEETH.append((n, mp.log(n), mp.log(int(Integer(n).prime_factors()[0]))))


def arch_entry(i, j, sigma):
    A0 = A6sym(i, j, mp.mpf(0))
    s1, s2 = sigma, 1 - sigma

    def f(u):
        K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
        return (mp.e**(-2 * u) * A0 - K * A6sym(i, j, u)) / (1 - mp.e**(-2 * u))
    core = mp.quad(f, [EPS, L])
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + f(EPS) * EPS) \
        - A0 * mp.log(1 - mp.e**(-2 * L))


def build_6(sigma):
    legA = {k: M01(k, sigma - 1) for k in EVEN6}
    legB = {k: M01(k, sigma) for k in EVEN6}
    M = mp.zeros(NM, NM)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            M[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for (n, ln, lam) in TEETH:
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, NM):
                c = A6sym(ki, EVEN6[J], ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I, ki in enumerate(EVEN6):
        for J in range(I, NM):
            val = arch_entry(ki, EVEN6[J], sigma)
            M[I, J] += val
            if I != J:
                M[J, I] += val
    return M


def unit(v):
    n = mp.sqrt(sum(x * x for x in v))
    return [x / n for x in v]


def gs_capture(vecs, target):
    # orthonormalize vecs (Gram-Schmidt), return ||proj target||^2
    basis = []
    for v in vecs:
        u = list(v)
        for b in basis:
            c = sum(u[i] * b[i] for i in range(NM))
            u = [u[i] - c * b[i] for i in range(NM)]
        nrm = mp.sqrt(sum(x * x for x in u))
        if nrm > mp.mpf('1e-25'):
            basis.append([x / nrm for x in u])
    return float(sum(sum(target[i] * b[i] for i in range(NM))**2 for b in basis))


# fixed vectors
m0v = unit([M01(k, -HALF) for k in EVEN6])


def mode_coeff_Q(k):
    sgn = mp.mpf((-1)**((k - 1) // 2))
    a = a_k(k)
    if abs(TAU - a) < mp.mpf('1e-25'):
        val = (HI0 - LO) / 2 + mp.sin(2 * TAU * HI0) / (2 * TAU)
    else:
        val = (mp.sin((TAU - a) * HI0) - mp.sin((TAU - a) * LO)) / (2 * (TAU - a)) \
            + (mp.sin((TAU + a) * HI0) - mp.sin((TAU + a) * LO)) / (2 * (TAU + a))
    return sgn * mp.sqrt(2 / L) * val


Qv = unit([mode_coeff_Q(k) for k in EVEN6])

M0 = build_6(HALF)
E0, V0 = mp.eigsy(M0)
evs0 = [mp.mpf(E0[i]) for i in range(NM)]
o0 = sorted(range(NM), key=lambda i: evs0[i])
vcert = unit([V0[r, o0[0]] for r in range(NM)])

rows = []
for hs in ['0.005', '0.01', '0.02']:
    h = mp.mpf(hs)
    sig = HALF + h
    M = build_6(sig)
    E, V = mp.eigsy(M)
    evs = [mp.mpf(E[i]) for i in range(NM)]
    o = sorted(range(NM), key=lambda i: evs[i])
    w = unit([V[r, o[0]] for r in range(NM)])
    # the antisymmetric leg assembly D(sigma) = leg(sigma) - leg(1-sigma)
    legB = [M01(k, sig) for k in EVEN6]
    legA = [M01(k, sig - 1) for k in EVEN6]
    D = unit([legA[i] - legB[i] for i in range(NM)])
    row = {'h': float(h), 'eig_min': float(evs[o[0]]),
           'w_ovl_D': float(abs(sum(w[i] * D[i] for i in range(NM)))),
           'w_cap_m0': gs_capture([m0v], w),
           'w_cap_m0_Q': gs_capture([m0v, Qv], w),
           'w_cap_m0_D': gs_capture([m0v, D], w),
           'w_cap_m0_Q_D': gs_capture([m0v, Qv, D], w),
           'v_cap_m0_Q_D': gs_capture([m0v, Qv, D], vcert),
           'D_ovl_m0': float(abs(sum(D[i] * m0v[i] for i in range(NM))))}
    rows.append(row)
    print("  h=%s |<w,D>|=%.4f  cap(m0)=%.3f cap(m0,Q)=%.3f cap(m0,D)=%.3f "
          "cap(m0,Q,D)=%.3f  [v: %.3f]  <D,m0>=%.3f" % (
              hs, row['w_ovl_D'], row['w_cap_m0'], row['w_cap_m0_Q'],
              row['w_cap_m0_D'], row['w_cap_m0_Q_D'], row['v_cap_m0_Q_D'],
              row['D_ovl_m0']), flush=True)
data['rows'] = rows

cap3 = [r['w_cap_m0_Q_D'] for r in rows]
gainD = [r['w_cap_m0_Q_D'] - r['w_cap_m0_Q'] for r in rows]
gainQ = [r['w_cap_m0_Q'] - r['w_cap_m0'] for r in rows]
checks["P-157a' diving branch captured >= 0.8 in span{m0,Q,D} at every h"] = bool(
    all(c >= 0.8 for c in cap3))
checks["P-157a' the gain is carried by D (gain_D > gain_Q at every h)"] = bool(
    all(gd > gq for gd, gq in zip(gainD, gainQ)))
data['gain_from_D'] = gainD
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
nfail = 0
for k, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", k))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "157_clock_component.json"), "w") as f:
    json.dump({"checks": {c: bool(val) for c, val in checks.items()},
               "data": data, "all_pass": bool(all(checks.values()))},
              f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/157_clock_component.json")
