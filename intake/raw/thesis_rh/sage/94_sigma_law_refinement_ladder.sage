"""
94_sigma_law_refinement_ladder.sage
Three registered tests on the truncated Weil form (even sector), from the sigma-family
generalization of 90's closed forms (pole legs c = sigma-1 and c = sigma; comb weights
Lambda(n)[n^-sigma + n^(sigma-1)]; symmetrized archimedean tower at modes 2m+sigma and
2m+(1-sigma)):
  A  SIGMA SWEEP (January 7.8.6 law probe, x = 5): sigma <-> 1-sigma symmetry of the
     even-sector matrix (exact by construction on the even block -- verified numerically);
     bottom eigenvalue qmin(sigma) for sigma in {0.50,...,0.40}: the knife edge at 1/2
     (registered: critical at 1/2; quadratic break with the log^2-comb Hessian).
  B  N-REFINEMENT at sigma = 1/2, x = 5: even basis deepened 6 -> 8 -> 10 modes;
     qmin(N) (registered prediction 2: FLOORS, does not cross zero).
  C  X-LADDER anatomy, x in {3,4,5,6,8}: pole charge 2|m0|^2, deficit |lambda_-(A-P)|,
     alignment |<v,m0>|, and qmin -- the barely-true curve per window.
Tower sums: mp.nsum (Richardson) for accuracy-critical entries (B, C qmin at x<=5);
direct sum m<=3000 with O(1/M) tail flag for sweep points off the line (signals O(1e-4..1e-2)).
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

    def LA(i, j, s):
        return mp.quad(lambda u: mp.e**(-s * u) * A_sym(i, j, u), [0, L])

    ctx.update(a_k=a_k, M01=M01, corr=corr, A_sym=A_sym, LA=LA)
    return ctx


def arch_entry(ctx, i, j, sigma, mode='nsum', MDIR=3000):
    A0 = ctx['A_sym'](i, j, mp.mpf(0))
    s1, s2 = sigma, 1 - sigma

    def bracket(m):
        return A0 / (m + 1) - ctx['LA'](i, j, 2 * m + s1) - ctx['LA'](i, j, 2 * m + s2)
    if mode == 'nsum':
        tow = mp.nsum(bracket, [0, mp.inf])
        tail = mp.mpf(0)
    else:
        tow = mp.mpf(0)
        for m in range(MDIR):
            tow += bracket(m)
        tail = abs(A0) / MDIR  # O(1/M) bound flag, recorded not added
    return (-mp.euler - mp.log(mp.pi)) * A0 + tow, tail


def build_form(ctx, sigma, arch_mode='nsum'):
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
    tails = []
    for I, ki in enumerate(modes):
        for J in range(I, n_m):
            kj = modes[J]
            v, tl = arch_entry(ctx, ki, kj, sigma, mode=arch_mode)
            tails.append(float(tl))
            M[I, J] += v
            if I != J:
                M[J, I] += v
    return M, POLE, (max(tails) if tails else 0.0)


def eigs(M):
    n = M.rows
    ev = mp.eigsy(mp.matrix([[M[i, j] for j in range(n)] for i in range(n)]),
                  eigvals_only=True)
    return sorted([mp.mpf(e) for e in ev])


# ---------------- A : sigma sweep at x = 5, 6 even modes ----------------
EVEN6 = [1, 3, 5, 7, 9, 11]
ctx5 = build_ctx(5, EVEN6)
sweep = []
sigmas = ['0.50', '0.48', '0.46', '0.44', '0.42', '0.40']
for ssig in sigmas:
    sig = mp.mpf(ssig)
    M, P, tl = build_form(ctx5, sig, arch_mode='direct')
    ev = eigs(M)
    sweep.append({'sigma': float(sig), 'qmin': float(ev[0]),
                  'eigs': [float(e) for e in ev], 'arch_tail_flag': tl})
    print("  A sweep sigma=%s  qmin=%.6e  (tail flag %.1e, %.0fs)" % (
        ssig, float(ev[0]), tl, time.time() - T0))
# FE symmetry check: sigma = 0.46 vs 0.54 (exact on even block)
M46, _, _ = build_form(ctx5, mp.mpf('0.46'), arch_mode='direct')
M54, _, _ = build_form(ctx5, mp.mpf('0.54'), arch_mode='direct')
sym_dev = max(abs(M46[i, j] - M54[i, j]) for i in range(6) for j in range(6))
data['sweep'] = sweep
data['fe_symmetry_dev_046_054'] = float(sym_dev)
checks['A1 FE symmetry sigma<->1-sigma exact on even block (dev < 1e-18)'] = bool(
    sym_dev < mp.mpf('1e-18'))
q_half = sweep[0]['qmin']
checks['A2 knife edge: qmin(1/2) > qmin(sigma) for every off-line sigma'] = bool(
    all(r['qmin'] < q_half for r in sweep[1:]))
# quadratic-coefficient fit near 1/2 (registered: break ~ -C (sigma-1/2)^2)
d1 = (sweep[1]['qmin'] - q_half) / (0.02**2)
d2 = (sweep[2]['qmin'] - q_half) / (0.04**2)
data['break_coeff_002_004'] = [float(d1), float(d2)]

# ---------------- B : N-refinement at sigma = 1/2 ----------------
refine = []
for modes in [EVEN6, [1, 3, 5, 7, 9, 11, 13, 15], [1, 3, 5, 7, 9, 11, 13, 15, 17, 19]]:
    ctxN = build_ctx(5, modes)
    M, P, _ = build_form(ctxN, HALF, arch_mode='nsum')
    ev = eigs(M)
    refine.append({'n_even_modes': len(modes), 'qmin': float(ev[0]),
                   'low_eigs': [float(e) for e in ev[:4]]})
    print("  B refine N=%d  qmin=%.6e  (%.0fs)" % (len(modes), float(ev[0]), time.time() - T0))
data['refinement'] = refine
checks['B  refinement floor: qmin(N) stays > 0 as even basis deepens 6->8->10'] = bool(
    all(r['qmin'] > 0 for r in refine))

# ---------------- C : x-ladder anatomy ----------------
ladder = []
for x in [3, 4, 5, 6, 8]:
    modesx = EVEN6
    ctxx = build_ctx(x, modesx)
    amode = 'nsum' if x <= 5 else 'direct'
    M, P, tl = build_form(ctxx, HALF, arch_mode=amode)
    n_m = len(modesx)
    ev = eigs(M)
    # A-P = M - POLE ; charge, deficit, alignment
    AP = mp.matrix([[M[i, j] - P[i, j] for j in range(n_m)] for i in range(n_m)])
    Eb, Vb = mp.eigsy(AP)
    ebl = [mp.mpf(Eb[i]) for i in range(n_m)]
    imin = min(range(n_m), key=lambda i: ebl[i])
    m0 = [ctxx['M01'](k, -HALF) for k in modesx]
    m0n = mp.sqrt(sum(v * v for v in m0))
    vneg = [Vb[r, imin] for r in range(n_m)]
    vn = mp.sqrt(sum(v * v for v in vneg))
    align = abs(sum(vneg[r] * m0[r] for r in range(n_m))) / (vn * m0n)
    n_neg = sum(1 for e in ebl if e < -mp.mpf('1e-20'))
    ladder.append({'x': int(x), 'qmin': float(ev[0]),
                   'charge_2m0sq': float(2 * m0n**2),
                   'deficit': float(-min(ebl)), 'alignment': float(align),
                   'n_neg_AP': int(n_neg), 'arch_tail_flag': float(tl)})
    print("  C x=%d qmin=%.4e charge=%.6f deficit=%.6f align=%.6f n_neg=%d (%.0fs)" % (
        x, float(ev[0]), float(2 * m0n**2), float(-min(ebl)), float(align),
        n_neg, time.time() - T0))
data['ladder'] = ladder
checks['C1 signature law on the ladder: exactly ONE negative direction of A-P at every x'] = bool(
    all(r['n_neg_AP'] == 1 for r in ladder))
checks['C2 mirror pays at every x: charge > deficit, qmin > 0'] = bool(
    all(r['charge_2m0sq'] > r['deficit'] and r['qmin'] > 0 for r in ladder))

data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
print(" 94_sigma_law_refinement_ladder -- sigma law / N floor / barely-true curve")
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("-" * 78)
print("  qmin(sigma):", [(r['sigma'], "%.3e" % r['qmin']) for r in sweep])
print("  break coeff (0.02, 0.04):", ["%.4e" % c for c in data['break_coeff_002_004']])
print("  qmin(N):", [(r['n_even_modes'], "%.3e" % r['qmin']) for r in refine])
print("  ladder:", [(r['x'], "%.2e" % r['qmin'], "%.4f" % r['alignment']) for r in ladder])
print("-" * 78)
print("  %d/%d checks pass  (%.0fs)" % (len(checks) - nfail, len(checks), data['runtime_seconds']))

with open(os.path.join(OUTDIR, "94_sigma_law_refinement_ladder.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "data": data,
               "all_pass": bool(all(checks.values()))}, f, indent=2, default=float)
print("saved -> _out/94_sigma_law_refinement_ladder.json")
