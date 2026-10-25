"""
158_sigma_quadratic.sage
Quadratic behavior of the window form near sigma = 1/2 (registration in
proof.md, 2026-07-03, BEFORE this run). Instrument: the 156/157 builder
(EVEN6 modes, x = 5; pole legs M01, comb teeth, arch entries), blocks
built separately: M(sigma) = P(sigma) - C(sigma) + A(sigma).
Grid sigma = 1/2 + h, h in {-0.02,-0.01,-0.005,0,0.005,0.01,0.02}.
Observables per sigma: qmin; Rayleigh along the frozen 1/2-eigenvector v
(total and per block); Rayleigh along the normalized mirror difference
D(sigma) = leg(sigma) - leg(1-sigma) for sigma != 1/2. Central second
differences at 1/2 (h = 0.01 and 0.005 stencils). Ratios to 36 recorded
as data. 2026-07-03.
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
EVEN6 = [1, 3, 5, 7, 9, 11]
NM = len(EVEN6)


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


def build_blocks(sigma):
    legA = {k: M01(k, sigma - 1) for k in EVEN6}
    legB = {k: M01(k, sigma) for k in EVEN6}
    P = mp.zeros(NM, NM)
    C = mp.zeros(NM, NM)
    A = mp.zeros(NM, NM)
    for I, ki in enumerate(EVEN6):
        for J, kj in enumerate(EVEN6):
            P[I, J] = legA[ki] * legB[kj] + legB[ki] * legA[kj]
    for (n, ln, lam) in TEETH:
        wgt = lam * (mp.mpf(n)**(-sigma) + mp.mpf(n)**(sigma - 1))
        for I, ki in enumerate(EVEN6):
            for J in range(I, NM):
                c = A6sym(ki, EVEN6[J], ln)
                C[I, J] += wgt * c
                if I != J:
                    C[J, I] += wgt * c
    for I, ki in enumerate(EVEN6):
        for J in range(I, NM):
            val = arch_entry(ki, EVEN6[J], sigma)
            A[I, J] += val
            if I != J:
                A[J, I] += val
    return P, C, A


def unit(v):
    n = mp.sqrt(sum(x * x for x in v))
    return [x / n for x in v]


def ray(v, M):
    return float(sum(v[i] * sum(M[i, j] * v[j] for j in range(NM))
                     for i in range(NM)))


# the frozen 1/2-eigenvector
P0, C0, A0m = build_blocks(HALF)
M0 = P0 - C0 + A0m
E0, V0 = mp.eigsy(M0)
evs0 = [mp.mpf(E0[i]) for i in range(NM)]
o0 = sorted(range(NM), key=lambda i: evs0[i])
v = unit([V0[r, o0[0]] for r in range(NM)])

HS = ['-0.02', '-0.01', '-0.005', '0', '0.005', '0.01', '0.02']
rows = {}
for hs in HS:
    h = mp.mpf(hs)
    sig = HALF + h
    P, C, A = build_blocks(sig)
    M = P - C + A
    E, _ = mp.eigsy(M)
    evs = sorted(float(E[i]) for i in range(NM))
    row = {'sigma': float(sig), 'qmin': evs[0],
           'R_v': ray(v, M), 'R_v_pole': ray(v, P),
           'R_v_comb': ray(v, C), 'R_v_arch': ray(v, A)}
    if hs != '0':
        legA = [M01(k, sig - 1) for k in EVEN6]
        legB = [M01(k, sig) for k in EVEN6]
        D = unit([legA[i] - legB[i] for i in range(NM)])
        row['R_D'] = ray(D, M)
        row['D_dot_v'] = float(abs(sum(D[i] * v[i] for i in range(NM))))
    rows[hs] = row
    print("  h=%7s qmin=% .6e R_v=% .6e  [P % .6e | C % .6e | A % .6e]%s"
          % (hs, row['qmin'], row['R_v'], row['R_v_pole'], row['R_v_comb'],
             row['R_v_arch'],
             ("  R_D=% .4e" % row['R_D']) if 'R_D' in row else ""), flush=True)
data['rows'] = rows


def dd(key, hs_lo, hs_hi, h):
    return (rows[hs_hi][key] - 2 * rows['0'][key] + rows[hs_lo][key]) / float(h)**2


for h, lo, hi in [(mp.mpf('0.01'), '-0.01', '0.01'),
                  (mp.mpf('0.005'), '-0.005', '0.005')]:
    tag = 'h%.3f' % float(h)
    data['curv_' + tag] = {
        'R_v': dd('R_v', lo, hi, h),
        'pole': dd('R_v_pole', lo, hi, h),
        'comb': dd('R_v_comb', lo, hi, h),
        'arch': dd('R_v_arch', lo, hi, h),
        'qmin': dd('qmin', lo, hi, h)}
    d = data['curv_' + tag]
    d['Q'] = d['R_v'] / 2
    d['Q_over_36'] = d['Q'] / 36
    d['pole_minus_abs_rest'] = d['pole'] - abs(d['arch'] - d['comb'])
    print("  [%s] R_v''=% .6e  P''=% .6e C''=% .6e A''=% .6e  "
          "Q=% .6e  Q/36=% .6e" % (tag, d['R_v'], d['pole'], d['comb'],
                                   d['arch'], d['Q'], d['Q_over_36']),
          flush=True)

# R_D curvature (D normalized per sigma; no value at 0 -- use 4-point even fit)
for h, lo, hi in [(mp.mpf('0.01'), '-0.01', '0.01'),
                  (mp.mpf('0.005'), '-0.005', '0.005')]:
    tag = 'h%.3f' % float(h)
    rd = (rows[hi]['R_D'] + rows[lo]['R_D']) / 2
    data['curv_' + tag]['R_D_mean'] = rd
    data['curv_' + tag]['R_D_mean_over_36'] = rd / 36

c1 = data['curv_h0.010']
checks["P-158a Q > 0 (certified-branch quadratic coefficient, h=0.01)"] = \
    bool(c1['Q'] > 0)
checks["P-158b pole'' > 0 and dominant over |arch''-comb''| (h=0.01)"] = \
    bool(c1['pole'] > 0 and c1['pole_minus_abs_rest'] > 0)
data['runtime_seconds'] = float(time.time() - T0)

print("=" * 78)
nfail = 0
for k, val in checks.items():
    print("  [%s] %s" % ("PASS" if val else "FAIL", k))
    nfail += 0 if val else 1
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "158_sigma_quadratic.json"), "w") as f:
    json.dump({"checks": {c: bool(val) for c, val in checks.items()},
               "data": data, "all_pass": bool(all(checks.values()))},
              f, indent=2, default=float)
    f.flush()
    os.fsync(f.fileno())
print("saved -> _out/158_sigma_quadratic.json")
