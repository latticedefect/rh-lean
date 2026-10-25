"""
95_sigma_uform_fast.sage
Fast implementation of 94's three registered tests via the sigma-generalized u-form:
the tower over modes s_m = 2m + sigma and 2m + (1-sigma) resums geometrically to
  Arch_sigma(i,j) = (-gamma - ln pi) A0
    + 2 int_0^L [e^{-2u} A0 - K_sigma(u) A(u)] / (1 - e^{-2u}) du
    - A0 ln(1 - e^{-2L}),      K_sigma(u) = (e^{-sigma u} + e^{-(1-sigma) u})/2
(one compact quad per entry per sigma; K_{1/2} recovers script 90's validated form;
K manifestly sigma <-> 1-sigma symmetric). Pole legs M01(k, sigma-1), M01(k, sigma);
comb weights Lambda(n) (n^-sigma + n^{sigma-1}).
  A  SIGMA SWEEP (x=5, 6 even modes): anchor at sigma=1/2 vs script 90's qmin;
     FE symmetry (0.46 vs 0.54) exact; qmin(sigma) knife edge at 1/2 (registered).
  B  N-REFINEMENT at sigma=1/2: even basis 6 -> 8 -> 10 modes; qmin floors (registered).
  C  X-LADDER x in {3,4,5,6,8}: charge 2|m0|^2, deficit |lambda_-(A-P)|, alignment,
     n_neg(A-P) (signature law instances), qmin -- the barely-true curve.
mpmath dps 25.  OUTPUT: data only.  Date 2026-07-02.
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


def build_ctx(x, modes):
    L = mp.log(x)
    ctx = {'x': int(x), 'L': L, 'modes': list(modes)}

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

    def arch_u_sigma(i, j, sigma):
        A0 = A_sym(i, j, mp.mpf(0))
        s1, s2 = sigma, 1 - sigma

        def f(u):
            K = (mp.e**(-s1 * u) + mp.e**(-s2 * u)) / 2
            return (mp.e**(-2 * u) * A0 - K * A_sym(i, j, u)) / (1 - mp.e**(-2 * u))
        core = mp.quad(f, [EPS, L])
        patch = f(EPS) * EPS
        tail = -A0 * mp.log(1 - mp.e**(-2 * L))
        return (-mp.euler - mp.log(mp.pi)) * A0 + 2 * (core + patch) + tail

    ctx.update(a_k=a_k, M01=M01, corr=corr, A_sym=A_sym, arch=arch_u_sigma)
    return ctx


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

# ---------------- A : sigma sweep at x = 5 ----------------
ctx5 = build_ctx(5, EVEN6)
sweep = []
for ssig in ['0.50', '0.48', '0.46', '0.44', '0.42', '0.40']:
    sig = mp.mpf(ssig)
    M, P = build_form(ctx5, sig)
    ev = eigs(M)
    sweep.append({'sigma': float(sig), 'qmin': float(ev[0]),
                  'eigs': [float(e) for e in ev]})
    print("  A sigma=%s qmin=%.6e  (%.0fs)" % (ssig, float(ev[0]), time.time() - T0),
          flush=True)
data['sweep'] = sweep
q_half = sweep[0]['qmin']
checks['A0 anchor: sigma=1/2 reproduces 90/91/92 qmin (abs dev < 5e-15)'] = bool(
    abs(mp.mpf(repr(q_half)) - mp.mpf('4.8056447842364870533e-13')) < mp.mpf('5e-15'))
M46, _ = build_form(ctx5, mp.mpf('0.46'))
M54, _ = build_form(ctx5, mp.mpf('0.54'))
sym_dev = max(abs(M46[i, j] - M54[i, j]) for i in range(6) for j in range(6))
data['fe_symmetry_dev_046_054'] = float(sym_dev)
checks['A1 FE symmetry sigma<->1-sigma on the even block (dev < 1e-20)'] = bool(
    sym_dev < mp.mpf('1e-20'))
checks['A2 knife edge: qmin(1/2) > qmin(sigma) for every off-line sigma'] = bool(
    all(r['qmin'] < q_half for r in sweep[1:]))
d1 = (sweep[1]['qmin'] - q_half) / (0.02**2)
d2 = (sweep[2]['qmin'] - q_half) / (0.04**2)
data['break_coeff_002_004'] = [float(d1), float(d2)]

# ---------------- B : N-refinement at sigma = 1/2 ----------------
refine = []
for modes in [EVEN6, [1, 3, 5, 7, 9, 11, 13, 15], [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]]:
    ctxN = build_ctx(5, modes)
    M, P = build_form(ctxN, HALF)
    ev = eigs(M)
    refine.append({'n_even_modes': len(modes), 'qmin': float(ev[0]),
                   'low_eigs': [float(e) for e in ev[:4]]})
    print("  B N=%d qmin=%.6e  (%.0fs)" % (len(modes), float(ev[0]), time.time() - T0),
          flush=True)
data['refinement'] = refine
checks['B  refinement floor: qmin(N) > 0 as even basis deepens 6->8->10'] = bool(
    all(r['qmin'] > 0 for r in refine))

# ---------------- C : x-ladder anatomy ----------------
ladder = []
for x in [3, 4, 5, 6, 8]:
    ctxx = build_ctx(x, EVEN6)
    M, P = build_form(ctxx, HALF)
    n_m = len(EVEN6)
    ev = eigs(M)
    AP = mp.matrix([[M[i, j] - P[i, j] for j in range(n_m)] for i in range(n_m)])
    Eb, Vb = mp.eigsy(AP)
    ebl = [mp.mpf(Eb[i]) for i in range(n_m)]
    imin = min(range(n_m), key=lambda i: ebl[i])
    m0 = [ctxx['M01'](k, -HALF) for k in EVEN6]
    m0n = mp.sqrt(sum(v * v for v in m0))
    vneg = [Vb[r, imin] for r in range(n_m)]
    vn = mp.sqrt(sum(v * v for v in vneg))
    align = abs(sum(vneg[r] * m0[r] for r in range(n_m))) / (vn * m0n)
    n_neg = sum(1 for e in ebl if e < -mp.mpf('1e-20'))
    ladder.append({'x': int(x), 'qmin': float(ev[0]),
                   'charge_2m0sq': float(2 * m0n**2),
                   'deficit': float(-min(ebl)), 'alignment': float(align),
                   'n_neg_AP': int(n_neg)})
    print("  C x=%d qmin=%.4e charge=%.6f deficit=%.6f align=%.6f n_neg=%d (%.0fs)" % (
        x, float(ev[0]), ladder[-1]['charge_2m0sq'], ladder[-1]['deficit'],
        ladder[-1]['alignment'], n_neg, time.time() - T0), flush=True)
data['ladder'] = ladder
checks['C1 signature law on the ladder: exactly ONE negative direction of A-P at every x'] = bool(
    all(r['n_neg_AP'] == 1 for r in ladder))
checks['C2 mirror pays at every x: charge > deficit and qmin > 0'] = bool(
    all(r['charge_2m0sq'] > r['deficit'] and r['qmin'] > 0 for r in ladder))

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 95_sigma_uform_fast -- sigma law / N floor / barely-true curve (u-form)")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  qmin(sigma):", [(r['sigma'], "%.3e" % r['qmin']) for r in sweep])
print("  break coeff (0.02, 0.04):", ["%.4e" % c for c in data['break_coeff_002_004']])
print("  qmin(N):", [(r['n_even_modes'], "%.3e" % r['qmin']) for r in refine])
print("  ladder:", [(r['x'], "%.2e" % r['qmin'], "%.4f" % r['alignment'],
                     r['n_neg_AP']) for r in ladder])
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks),
                                        data['runtime_seconds']))

with open(os.path.join(OUTDIR, "95_sigma_uform_fast.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/95_sigma_uform_fast.json")
