"""
96_knife_width_parallel.sage
Fine structure of the knife edge (sigma-generalized u-form of 95), parallel over jobs
(@parallel, 7 cpus):
  A  KNIFE WIDTH at x = 5 (6 even modes): qmin(1/2 - d) for
     d in {1e-6, 3e-6, 1e-5, 3e-5, 1e-4, 1e-3, 3e-3, 1e-2}; bracket the sign crossing.
     REGISTERED PREDICTION (from 95's break coeff -0.045 d^2 vs margin 4.806e-13):
     crossing at d_c ~ 3.3e-6.
  B  REFINEMENT continued at sigma = 1/2: N = 12, 14 even modes (with 95's 6/8/10:
     does qmin(N) saturate or keep falling).
  C  LADDER extended: x = 10, 13 (6 even modes): qmin, charge, deficit, alignment,
     n_neg(A-P) (signature-law instances).
mpmath dps 25.  OUTPUT: data only.  Date 2026-07-02.
"""
from sage.all import prime_powers, Integer, parallel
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

    def arch(i, j, sigma):
        A0 = A_sym(i, j, mp.mpf(0))
        s1, s2 = sigma, 1 - sigma

        def f(u):
            K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
            return (mp.e**(-2 * u) * A0 - K * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
        core = mp.quad(f, [EPS, L])
        return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + f(EPS) * EPS) \
            - A0 * mp.log(1 - mp.e**(-2 * L))
    return {'x': int(x), 'L': L, 'modes': list(modes), 'a_k': a_k, 'M01': M01,
            'corr': corr, 'A_sym': A_sym, 'arch': arch}


def build_form(ctx, sigma):
    modes = ctx['modes']
    n_m = len(modes)
    legA = {k: ctx['M01'](k, sigma - 1) for k in modes}
    legB = {k: ctx['M01'](k, sigma) for k in modes}
    M = mp.zeros(n_m, n_m)
    POLE = mp.zeros(n_m, n_m)
    for I, ki in enumerate(modes):
        for J, kj in enumerate(modes):
            POLE[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
            M[I, J] = POLE[I, J]
    for n in prime_powers(2, ctx['x'] + 1):
        n = int(n)
        if n < 2:
            continue
        ln = mp.log(n)
        if ln >= ctx['L']:
            continue
        lam = mp.log(int(Integer(n).prime_factors()[0]))
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I, ki in enumerate(modes):
            for J in range(I, n_m):
                kj = modes[J]
                c = ctx['A_sym'](ki, kj, ln)
                M[I, J] -= wgt * c
                if I != J:
                    M[J, I] -= wgt * c
    for I, ki in enumerate(modes):
        for J in range(I, n_m):
            kj = modes[J]
            v = ctx['arch'](ki, kj, sigma)
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M, POLE


def eigs(M):
    n = M.rows
    return sorted([mp.mpf(e) for e in
                   mp.eigsy(mp.matrix([[M[i, j] for j in range(n)] for i in range(n)]),
                            eigvals_only=True)])


EVEN6 = [1, 3, 5, 7, 9, 11]
DELTAS = ['1e-6', '3e-6', '1e-5', '3e-5', '1e-4', '1e-3', '3e-3', '1e-2']
NLISTS = {12: [2 * i + 1 for i in range(12)], 14: [2 * i + 1 for i in range(14)]}

JOBS = [('sigma', d) for d in DELTAS] + [('refine', n) for n in [12, 14]] + \
       [('window', x) for x in [10, 13]]


@parallel(ncpus=7)
def job(kind, p):
    mp.mp.dps = 25
    if kind == 'sigma':
        d = mp.mpf(p)
        ctx = build_ctx(5, EVEN6)
        M, _ = build_form(ctx, HALF - d)
        ev = eigs(M)
        return {'kind': kind, 'p': p, 'qmin': float(ev[0])}
    if kind == 'refine':
        ctx = build_ctx(5, NLISTS[p])
        M, _ = build_form(ctx, HALF)
        ev = eigs(M)
        return {'kind': kind, 'p': p, 'qmin': float(ev[0]),
                'low_eigs': [float(e) for e in ev[:4]]}
    if kind == 'window':
        ctx = build_ctx(p, EVEN6)
        M, POLE = build_form(ctx, HALF)
        n_m = len(EVEN6)
        ev = eigs(M)
        AP = mp.matrix([[M[i, j] - POLE[i, j] for j in range(n_m)] for i in range(n_m)])
        Eb, Vb = mp.eigsy(AP)
        ebl = [mp.mpf(Eb[i]) for i in range(n_m)]
        imin = min(range(n_m), key=lambda i: ebl[i])
        m0 = [ctx['M01'](k, -HALF) for k in EVEN6]
        m0n = mp.sqrt(sum(v * v for v in m0))
        vneg = [Vb[r, imin] for r in range(n_m)]
        vn = mp.sqrt(sum(v * v for v in vneg))
        align = abs(sum(vneg[r] * m0[r] for r in range(n_m))) / (vn * m0n)
        n_neg = sum(1 for e in ebl if e < -mp.mpf('1e-20'))
        return {'kind': kind, 'p': p, 'qmin': float(ev[0]),
                'charge_2m0sq': float(2 * m0n**2), 'deficit': float(-min(ebl)),
                'alignment': float(align), 'n_neg_AP': int(n_neg)}


results = []
for (args, _), out in job(JOBS):
    results.append(out)
    print("  done:", out, "(%.0fs)" % (time.time() - T0), flush=True)

sig_rows = sorted([r for r in results if r['kind'] == 'sigma'], key=lambda r: float(r['p']))
ref_rows = sorted([r for r in results if r['kind'] == 'refine'], key=lambda r: r['p'])
win_rows = sorted([r for r in results if r['kind'] == 'window'], key=lambda r: r['p'])
data['knife'] = sig_rows
data['refine'] = ref_rows
data['windows'] = win_rows

pos_ds = [float(r['p']) for r in sig_rows if r['qmin'] > 0]
neg_ds = [float(r['p']) for r in sig_rows if r['qmin'] < 0]
data['knife_bracket'] = {'largest_positive_d': max(pos_ds) if pos_ds else None,
                         'smallest_negative_d': min(neg_ds) if neg_ds else None,
                         'registered_prediction_dc': 3.3e-6}
checks['A  knife has finite width: some d positive, some negative (crossing bracketed)'] = bool(
    pos_ds and neg_ds)
checks['B  refinement N=12,14: qmin still > 0'] = bool(all(r['qmin'] > 0 for r in ref_rows))
checks['C  windows x=10,13: n_neg(A-P)=1 and qmin > 0'] = bool(
    all(r['n_neg_AP'] == 1 and r['qmin'] > 0 for r in win_rows))

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 96_knife_width_parallel")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  knife: ", [(r['p'], "%.3e" % r['qmin']) for r in sig_rows])
print("  bracket:", data['knife_bracket'])
print("  refine:", [(r['p'], "%.3e" % r['qmin']) for r in ref_rows])
print("  windows:", [(r['p'], "%.2e" % r['qmin'], "%.4f" % r['alignment'],
                      r['n_neg_AP']) for r in win_rows])
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "96_knife_width_parallel.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/96_knife_width_parallel.json")
