"""
97_symbol_well_szego.sage
The one-symbol reduction of A - P (even sector): V(tau) = k(tau) + comb_x(tau),
k(tau) = Re psi(1/4 + i tau/2) - ln pi (the archimedean symbol = 2 theta'(tau)),
comb_x(tau) = 2 sum_{n <= x} Lambda(n) n^{-1/2} cos(tau log n).
  A  well structure per window x in {3,4,5,6,8,10,13}: sign changes of V on [0, 60],
     the negative set {V < 0} (measure and components), Szego count (L/pi)*|{V<0}|
     vs the measured one-ghost n_neg(A-P) = 1 (scripts 95/96).
     REGISTERED: Szego count in (0, 2) at every window.
  B  the zero-energy bridge identity: (-d^2/dw^2 + 1/4) e^{-w/2} = 0 (symbolic,
     exact) and the pole-leg/ghost alignment already measured (0.9955..0.99999)
     recorded beside it.
  C  the threshold detuning: at sigma = 1/2 - d the first tower mode moves to
     s0 = 1/2 + ... -- record V_sigma(0) for d in {0, 1e-3, 1e-2} (the well depth's
     sigma-response; the knife's symbol-level face).
OUTPUT: data only.  Date 2026-07-02.
"""
from sage.all import prime_powers, Integer, var, diff, exp, symbolic_expression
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


def k_arch(tau):
    return mp.re(mp.psi(0, mp.mpc(0.25, tau / 2))) - mp.log(mp.pi)


def comb(x, tau, sigma=None):
    tot = mp.mpf(0)
    L = mp.log(x)
    for n in prime_powers(2, int(x) + 1):
        n = int(n)
        if n < 2:
            continue
        if mp.log(n) >= L:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        if sigma is None:
            w = 2 * lam / mp.sqrt(n)
        else:
            w = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        tot += w * mp.cos(tau * mp.log(n))
    return tot


def V(x, tau):
    # A - P = ARCH - PRIMES: the comb is SUBTRACTED (sign fixed after first run's
    # registered error; gate check D below settles it against the matrix).
    return k_arch(tau) - comb(x, tau)


# ---------------- A : well structure and Szego count per window ----------------
MEASURED_NNEG = {3: 1, 4: 1, 5: 1, 6: 1, 8: 1, 10: 1, 13: 1}
TMAX = mp.mpf(60)
NGRID = 6000
rows = []
for x in [3, 4, 5, 6, 8, 10, 13]:
    L = mp.log(x)
    grid = [TMAX * i / NGRID for i in range(NGRID + 1)]
    vals = [V(x, t) for t in grid]
    signs = [1 if v > 0 else -1 for v in vals]
    crossings = [i for i in range(NGRID) if signs[i] != signs[i + 1]]
    # refine crossings by bisection
    xings = []
    for i in crossings:
        a, b = grid[i], grid[i + 1]
        for _ in range(60):
            m = (a + b) / 2
            if (1 if V(x, m) > 0 else -1) == signs[i]:
                a = m
            else:
                b = m
        xings.append(float((a + b) / 2))
    # negative-set measure by fine trapezoid on indicator (using refined xings)
    neg_measure = mp.mpf(0)
    pts = [mp.mpf(0)] + [mp.mpf(str(c)) for c in xings] + [TMAX]
    ncomp = 0
    for a, b in zip(pts[:-1], pts[1:]):
        mid = (a + b) / 2
        if V(x, mid) < 0:
            neg_measure += (b - a)
            ncomp += 1
    szego = float(L * neg_measure / mp.pi)
    rows.append({'x': int(x), 'V0': float(V(x, mp.mpf(0))),
                 'sign_changes_0_60': len(xings), 'crossings': xings[:8],
                 'neg_measure': float(neg_measure), 'n_neg_components': int(ncomp),
                 'szego_count': szego, 'measured_n_neg': MEASURED_NNEG[x]})
    print("  A x=%2d V(0)=%+.4f xings=%d |neg|=%.4f szego=%.3f (measured n_neg=%d) (%.0fs)"
          % (x, rows[-1]['V0'], len(xings), rows[-1]['neg_measure'], szego,
             MEASURED_NNEG[x], time.time() - T0), flush=True)
data['wells'] = rows
checks['A  REGISTERED: Szego count (L/pi)|{V<0}| in (0,2) at every window'] = bool(
    all(0 < r['szego_count'] < 2 for r in rows))
checks['A2 V(0) < 0 at every window (the residual well exists)'] = bool(
    all(r['V0'] < 0 for r in rows))

# ---------------- B : the zero-energy bridge identity (exact, symbolic) --------
w = var('w')
resid = symbolic_expression(-diff(exp(-w / 2), w, 2) + exp(-w / 2) / 4).simplify_full()
data['zero_energy_identity'] = str(resid)
checks['B  (-d2/dw2 + 1/4) e^{-w/2} = 0 EXACT (symbolic)'] = bool(resid == 0)
data['alignment_measured'] = {'3': 0.995515, '4': 0.998664, '5': 0.998682,
                              '6': 0.999437, '8': 0.999097, '10': 0.999991,
                              '13': 0.999176}

# ---------------- C : threshold detuning at the symbol level ----------------
det_rows = []
for d in ['0', '1e-3', '1e-2']:
    dd = mp.mpf(d)
    sig = mp.mpf(1) / 2 - dd
    # arch symbol at sigma: Re psi(sigma/2 + i tau/2) symmetrized with (1-sigma)/2
    def k_sig(tau):
        return (mp.re(mp.psi(0, mp.mpc(sig / 2, tau / 2))) +
                mp.re(mp.psi(0, mp.mpc((1 - sig) / 2, tau / 2)))) / 2 - mp.log(mp.pi)
    v0 = k_sig(mp.mpf(0)) + comb(5, mp.mpf(0), sigma=sig)
    det_rows.append({'d': d, 'V_sigma(0)_x5': float(v0)})
    print("  C d=%s V_sigma(0)=%+.6f  (%.0fs)" % (d, float(v0), time.time() - T0),
          flush=True)
data['detuning'] = det_rows

# ---------------- D : sign gate -- symbol form vs matrix entry ----------------
# <phi_1, (A-P) phi_1> two ways at x = 5: (i) ARCH(1,1) - PRIMES(1,1) from the
# closed forms (u-form arch as in 95); (ii) (1/pi) int |ghat_1|^2 V(tau) dtau.
X5 = 5
L5 = mp.log(X5)
EPS = mp.mpf('1e-10')


def a_k5(k):
    return mp.pi * k / L5


def corr5(i, j, t):
    ai, aj = a_k5(i), a_k5(j)
    U = L5 - t
    d, ssum = ai - aj, ai + aj
    ph = aj * t

    def C(w, phase):
        if abs(w) < mp.mpf('1e-30'):
            return U * mp.cos(phase)
        return (mp.sin(w * U + phase) - mp.sin(phase)) / w
    return (1 / L5) * (C(d, -ph) - C(ssum, ph))


def A_sym5(i, j, u):
    return (corr5(i, j, u) + corr5(j, i, u)) / 2


def arch5(i, j):
    A0 = A_sym5(i, j, mp.mpf(0))

    def f(u):
        return (mp.e**(-2 * u) * A0 - mp.e**(-u / 2) * A_sym5(i, j, u)) / (1 - mp.e**(-2 * u))
    return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (mp.quad(f, [EPS, L5]) + f(EPS) * EPS) \
        - A0 * mp.log(1 - mp.e**(-2 * L5))


prime11 = mp.mpf(0)
for n in prime_powers(2, X5 + 1):
    n = int(n)
    if n < 2 or mp.log(n) >= L5:
        continue
    lam = mp.log(int(Integer(n).prime_factors()[0]))
    prime11 += 2 * lam / mp.sqrt(n) * A_sym5(1, 1, mp.log(n))
ap_matrix = arch5(1, 1) - prime11


def ghat1sq(tau):
    a = a_k5(1)
    den = a * a - tau * tau
    if abs(den) < mp.mpf('1e-15'):
        return abs(mp.quad(lambda sg: mp.sqrt(2 / L5) * mp.sin(a * sg) *
                           mp.e**(1j * tau * sg), [0, L5]))**2
    val = mp.sqrt(2 / L5) * a * (1 - (-1)**1 * mp.e**(1j * tau * L5)) / den
    return abs(val)**2


ap_symbol = mp.quad(lambda t: ghat1sq(t) * V(X5, t), [0, 30, 120, 400]) / mp.pi
data['sign_gate'] = {'matrix_(1,1)': float(ap_matrix), 'symbol_(1,1)': float(ap_symbol),
                     'rel_dev': float(abs(ap_matrix - ap_symbol) / abs(ap_matrix))}
checks['D  SIGN GATE: symbol form (V = k - comb) reproduces matrix (A-P)(1,1) (rel < 1e-2)'] = bool(
    data['sign_gate']['rel_dev'] < 0.01)

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 97_symbol_well_szego -- the one-symbol reduction: wells, Szego, zero-energy")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
for r in rows:
    print("  x=%2d  V(0)=%+.4f  |{V<0}|=%.4f  szego=%.3f  measured n_neg=%d" % (
        r['x'], r['V0'], r['neg_measure'], r['szego_count'], r['measured_n_neg']))
print("  zero-energy identity residual:", data['zero_energy_identity'])
print("  detuning:", [(r['d'], "%.6f" % r['V_sigma(0)_x5']) for r in det_rows])
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "97_symbol_well_szego.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/97_symbol_well_szego.json")
