"""
142_rq_knife_shadow.sage
The {R,Q} knife shadow at x = 5. Basis R(w) = cosh(w/2) (pole leg's
even completion), Q(w) = cos(tau_c w) with tau_c loaded from receipt
98 (_out/98_delta_cell_ghost_kappa.json, x = 5 row). kappa solved
from m0(R) - kappa*m0(Q) = 0 (pole moment killed exactly); weilForm
entries via 95's u-form pipeline (pole legs M0(f, sigma-1)/M0(f,
sigma); comb Lambda(n)(n^-sigma + n^{sigma-1}) at prime powers
log n < L; archimedean u-form kernel), correlations in closed form
(exp/cos primitives), hard cutoff on [-L/2, L/2] (95's convention;
edge values R(L/2), Q(L/2) recorded). Sigma sweep {0.50, 0.48, 0.46,
0.44, 0.42, 0.40} on the 2x2 form; W(g_minus), W(g_plus) at every
sigma with g_-/+ = R -/+ kappa*Q. mpmath dps 25. Data only.
Date 2026-07-03.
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

checks = {}
data = {}

HALF = mp.mpf(1) / 2
EPS = mp.mpf('1e-10')

# --- tau_c from receipt 98 (x = 5 row) ---
with open(os.path.join(OUTDIR, "98_delta_cell_ghost_kappa.json")) as f:
    r98 = json.load(f)
row5 = [r for r in r98['data']['rows'] if r['x'] == 5][0]
TAU = mp.mpf(repr(row5['tau_c']))
data['tau_c_from_98'] = float(TAU)
data['cell_2WT_from_98'] = float(row5['cell_2WT'])

X = 5
L = mp.log(X)
LO, HI0 = -L / 2, L / 2


def I_exp(c, lo, hi):
    if abs(c) < mp.mpf('1e-30'):
        return hi - lo
    return (mp.e**(c * hi) - mp.e**(c * lo)) / c


def I_exp_cos(c, tau, phi, lo, hi):
    # int e^{cw} cos(tau w + phi) dw
    den = c * c + tau * tau

    def F(w):
        return mp.e**(c * w) * (c * mp.cos(tau * w + phi)
                                + tau * mp.sin(tau * w + phi)) / den
    return F(hi) - F(lo)


# --- basis: index 0 = R = cosh(w/2), index 1 = Q = cos(TAU w) ---
def m0(idx, c):
    # int_{-L/2}^{L/2} f(w) e^{cw} dw
    if idx == 0:
        return (I_exp(c + HALF, LO, HI0) + I_exp(c - HALF, LO, HI0)) / 2
    return I_exp_cos(c, TAU, mp.mpf(0), LO, HI0)


def corr(i, j, t):
    # int_{-L/2}^{L/2 - t} f_i(w) f_j(w + t) dw,  t in [0, L)
    lo, hi = LO, HI0 - t
    if hi <= lo:
        return mp.mpf(0)
    if i == 0 and j == 0:
        # cosh(w/2)cosh((w+t)/2) = [cosh(w + t/2) + cosh(t/2)]/2
        return (mp.sinh(hi + t / 2) - mp.sinh(lo + t / 2)) / 2 \
            + mp.cosh(t / 2) * (hi - lo) / 2
    if i == 1 and j == 1:
        # cos(tau w)cos(tau(w+t)) = [cos(tau(2w+t)) + cos(tau t)]/2
        return (mp.sin(TAU * (2 * hi + t)) - mp.sin(TAU * (2 * lo + t))) \
            / (4 * TAU) + mp.cos(TAU * t) * (hi - lo) / 2
    if i == 0 and j == 1:
        # cosh(w/2) cos(tau(w+t))
        return (I_exp_cos(HALF, TAU, TAU * t, lo, hi)
                + I_exp_cos(-HALF, TAU, TAU * t, lo, hi)) / 2
    # i == 1, j == 0: cos(tau w) cosh((w+t)/2)
    return (mp.e**(t / 2) * I_exp_cos(HALF, TAU, mp.mpf(0), lo, hi)
            + mp.e**(-t / 2) * I_exp_cos(-HALF, TAU, mp.mpf(0), lo, hi)) / 2


def A_sym(i, j, u):
    return (corr(i, j, u) + corr(j, i, u)) / 2


def arch(i, j, sigma):
    # 95's u-form kernel, verbatim, on this basis
    A0 = A_sym(i, j, mp.mpf(0))
    s1, s2 = sigma, 1 - sigma

    def f(u):
        K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
        return (mp.e**(-2 * u) * A0 - K * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
    core = mp.quad(f, [EPS, L])
    patch = f(EPS) * EPS
    tail = -A0 * mp.log(1 - mp.e**(-2 * L))
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + patch) + tail


def build_form(sigma):
    legA = [m0(i, sigma - 1) for i in range(2)]
    legB = [m0(i, sigma) for i in range(2)]
    M = mp.zeros(int(2), int(2))
    P = mp.zeros(int(2), int(2))
    for I in range(2):
        for J in range(2):
            P[I, J] = legA[I] * legB[J] + legB[I] * legA[J]
            M[I, J] = P[I, J]
    for n in prime_powers(2, X + 1):
        n = int(n)
        if n < 2:
            continue
        ln = mp.log(n)
        if ln >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I in range(2):
            for J in range(I, 2):
                c = A_sym(I, J, ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I in range(2):
        for J in range(I, 2):
            v = arch(I, J, sigma)
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M, P


# --- kappa from pole kill (even basis: m0 at c = -1/2) ---
m0R = m0(0, -HALF)
m0Q = m0(1, -HALF)
data['m0_R'] = float(m0R)
data['m0_Q'] = float(m0Q)
data['edge_values'] = {'R_at_L2': float(mp.cosh(L / 4)),
                       'Q_at_L2': float(mp.cos(TAU * L / 2))}
checks['P-142a kappa well-defined (|m0_Q| > 1e-8)'] = bool(abs(m0Q) > mp.mpf('1e-8'))
kappa = m0R / m0Q
data['kappa'] = float(kappa)

vminus = [mp.mpf(1), -kappa]   # g_- = R - kappa Q  (167-class sign, proposal A2)
vplus = [mp.mpf(1), kappa]     # g_+ = R + kappa Q


def qform(M, v):
    return sum(v[i] * M[i, j] * v[j] for i in range(2) for j in range(2))


def norm2(v):
    # L2 norm^2 of v0*R + v1*Q from the t=0 correlations
    return sum(v[i] * v[j] * A_sym(i, j, mp.mpf(0))
               for i in range(2) for j in range(2))


sweep = []
for ssig in ['0.50', '0.48', '0.46', '0.44', '0.42', '0.40']:
    sig = mp.mpf(ssig)
    M, P = build_form(sig)
    ev = sorted([mp.mpf(e) for e in mp.eigsy(M, eigvals_only=True)])
    Wm, Wp = qform(M, vminus), qform(M, vplus)
    sweep.append({'sigma': float(sig), 'qmin': float(ev[0]),
                  'eigs': [float(e) for e in ev],
                  'W_gminus': float(Wm), 'W_gplus': float(Wp),
                  'pole_gminus': float(qform(P, vminus)),
                  'pole_gplus': float(qform(P, vplus))})
    print("  sigma=%s qmin=%.6e W(g-)=%.6e W(g+)=%.6e (%.0fs)"
          % (ssig, float(ev[0]), float(Wm), float(Wp), time.time() - T0),
          flush=True)
data['sweep'] = sweep

q_half = sweep[0]['qmin']
checks['P-142b knife edge survives: qmin(1/2) > qmin(sigma) all off-line sigma'] = bool(
    all(r['qmin'] < q_half for r in sweep[1:]))
Wm5, Wp5 = sweep[0]['W_gminus'], sweep[0]['W_gplus']
checks['P-142c golden-class sign lower: W(g-) < W(g+) at sigma=1/2'] = bool(Wm5 < Wp5)
checks['P-142d stability on the family: W(g-) > 0 at sigma=1/2'] = bool(Wm5 > 0)
checks['gate: pole term of g_- is zero at sigma=1/2 (< 1e-20)'] = bool(
    abs(mp.mpf(repr(sweep[0]['pole_gminus']))) < mp.mpf('1e-20'))

nm, npl = norm2(vminus), norm2(vplus)
data['weil_energy_ratio'] = {'gminus': float(Wm5 / nm), 'gplus': float(Wp5 / npl)}
data['norms2'] = {'gminus': float(nm), 'gplus': float(npl)}

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  kappa = %.8f   m0_R = %.6f  m0_Q = %.6f" % (data['kappa'],
                                                     data['m0_R'], data['m0_Q']))
print("  qmin(sigma):", [(r['sigma'], "%.3e" % r['qmin']) for r in sweep])
print("  W(g-)/norm = %.3e   W(g+)/norm = %.3e"
      % (data['weil_energy_ratio']['gminus'], data['weil_energy_ratio']['gplus']))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "142_rq_knife_shadow.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "params": {"x": X, "sigma_sweep": [0.50, 0.48, 0.46, 0.44,
                                                  0.42, 0.40]}},
              f, indent=2, default=float)
print("saved -> _out/142_rq_knife_shadow.json")
