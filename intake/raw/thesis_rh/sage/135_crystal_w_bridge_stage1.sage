"""
135_crystal_w_bridge_stage1.sage
Stage 1 of the crystal->W bridge at x = 5. (A) Lambda(n), n <= 5,
recovered from Brandt row sums at 167 alone: a_n = row sums of B_n
(constant across rows), Dirichlet log-derivative recursion
c_n = log(n)a_n - sum_{d|n, d<n} c_d a_{n/d}, Lambda(n) = c_n/(n+1),
symbolic-exact comparison against {log2, log3, log2, log5}.
(B/C) full independent rebuild of the x = 5 even-sector window matrix
(6 even sine modes; pole + u-form archimedean + comb with crystal
Lambda; closed-form autocorrelations, no nested quadrature; mpmath
dps 40) and the bottom eigenvalue against the certified
4.805644784236e-13. Stage (D) (coefficient-pairing Gram) deferred to
its own design. Date 2026-07-03.
"""
from sage.all import BrandtModule, ZZ, divisors, log as slog, SR
import json, os, time
from mpmath import mp, mpf, quad, sin, cos, exp, log, pi, euler, eig, matrix

T0 = time.time()
try:
    BASE = os.path.dirname(os.path.abspath(__file__))
except NameError:
    BASE = os.getcwd()
OUTDIR = os.path.join(BASE, "_out")
checks = {}
data = {}

# ---------- (A) crystal Lambda ----------
B = BrandtModule(167)
a = {1: ZZ(1)}
rowsum_const = True
for n in range(2, 6):
    Bn = B.hecke_matrix(n)
    sums = set(sum(Bn[i, j] for j in range(15)) for i in range(15))
    if len(sums) != 1:
        rowsum_const = False
    a[n] = ZZ(list(sums)[0])
checks['row sums constant across classes, n=2..5'] = bool(rowsum_const)
data['sigma1_from_crystal'] = {str(n): int(a[n]) for n in range(2, 6)}

c = {1: SR(0)}
for n in range(2, 6):
    s = slog(SR(n)) * a[n]
    for d in divisors(n):
        if d < n and d > 1:
            s -= c[d] * a[n // d]
    c[n] = s.simplify_full()
lam = {n: (c[n] / (n + 1)).simplify_full() for n in range(2, 6)}
targets = {2: slog(SR(2)), 3: slog(SR(3)), 4: slog(SR(2)), 5: slog(SR(5))}
exact = {n: bool((lam[n] - targets[n]).simplify_full() == 0)
         for n in range(2, 6)}
checks['P-135a Lambda(2..5) exact from crystal row sums'] = bool(
    all(exact.values()))
data['lambda_symbolic'] = {str(n): str(lam[n]) for n in range(2, 6)}

# ---------- (B/C) the window rebuild ----------
mp.dps = 70
L = log(int(5))
ks = [int(v) for v in (1, 3, 5, 7, 9, 11)]
aa = [pi * k / L for k in ks]
norm = (2 / L) ** mpf('0.5')


def acorr(i, j, u):
    # int_0^{L-u} sin(a_i v) sin(a_j (v+u)) dv, times norm^2 ; 0 <= u < L
    ai, aj = aa[i], aa[j]
    T = L - u
    if i == j:
        val = (T * cos(ai * u) - (sin(ai * u - ai * T) + sin(ai * u)) /
               (2 * ai) * (-1) - sin(ai * (2 * T + 0) + 0) * 0)
        # ½∫[cos(ai u) − cos(2ai v + ai u)]dv over v∈[0,T]
        val = mpf('0.5') * (T * cos(ai * u) -
                            (sin(2 * ai * T + ai * u) - sin(ai * u)) /
                            (2 * ai))
    else:
        d = ai - aj
        s = ai + aj
        val = mpf('0.5') * ((sin(d * T - aj * u) + sin(aj * u)) / d -
                            (sin(s * T + aj * u) - sin(aj * u)) / s)
    return norm ** 2 * val


def asym(i, j, u):
    # polarized (symmetrized) autocorrelation -- the bilinear form's
    # entry convention (matches 90/100's A_sym; located by source read)
    return (acorr(i, j, u) + acorr(j, i, u)) / 2


def gmode(i, w):
    return norm * sin(aa[i] * (w + L / 2))


# pole leg
PTS_W = [-L / 2 + L * mpf(t) / 8 for t in range(int(9))]
m0 = [quad(lambda w, i=i: gmode(i, w) * exp(-w / 2), PTS_W, maxdegree=12)
      for i in range(int(6))]

lamf = {n: mpf(str(lam[n].n(50))) for n in range(2, 6)}
gamma_e = euler

M = matrix(int(6), int(6))
for i in range(int(6)):
    for j in range(i, int(6)):
        Aij0 = mpf(1) if i == j else mpf(0)
        # archimedean u-form (receipt 90)
        integ = quad(lambda u, i=i, j=j, A0=Aij0:
                     (exp(-2 * u) * A0 - exp(-u / 2) * asym(i, j, u)) /
                     (1 - exp(-2 * u)) if u > mpf('1e-35') else
                     (2 * A0 * 0),
                     [mpf('1e-30')] + [L * mpf(t) / 8 for t in range(1, int(9))],
                     maxdegree=12)
        arch = ((-gamma_e - log(pi)) * Aij0 + 2 * integ -
                Aij0 * log(1 - exp(-2 * L)))
        comb = 2 * sum(lamf[n] * mpf(int(n)) ** mpf('-0.5') *
                       asym(i, j, log(int(n))) for n in range(2, 6))
        pole = 2 * m0[i] * m0[j]
        M[i, j] = pole + arch - comb
        M[j, i] = M[i, j]

# entrywise localization against 100's certified entries
try:
    with open(os.path.join(OUTDIR, "100_qw5_even_ball_pd.json")) as f:
        cert_entries = json.load(f)['data']['entries_mid']
    maxdev = mpf(0)
    argdev = None
    devrows = []
    for i in range(int(6)):
        row = []
        for j in range(int(6)):
            dv = abs(M[i, j] - mpf(str(cert_entries[i][j])))
            row.append(mp.nstr(dv, 3))
            if dv > maxdev:
                maxdev, argdev = dv, (i, j)
        devrows.append(row)
    data['entry_dev_vs_100'] = devrows
    data['entry_dev_max'] = mp.nstr(maxdev, 5)
    data['entry_dev_argmax'] = list(argdev) if argdev else None
    print("  entry dev vs 100: max %s at %s" % (data['entry_dev_max'],
                                                data['entry_dev_argmax']))
except Exception as e:
    data['entry_dev_vs_100'] = 'unavailable: %s' % e

E, _ = eig(M)
evs = sorted([e.real for e in E])
qmin = evs[0]
CERT = mpf('4.805644784236e-13')
rel = abs(qmin - CERT) / CERT
checks['P-135b/c rebuild qmin matches certified < 1e-9 rel'] = bool(
    rel < mpf('1e-9'))
data['qmin_rebuilt'] = mp.nstr(qmin, 15)
data['qmin_certified'] = mp.nstr(CERT, 15)
data['rel_dev'] = mp.nstr(rel, 5)
data['eigs'] = [mp.nstr(e, 10) for e in evs]
data['stage_D'] = 'deferred to its own design entry'

data['runtime_seconds'] = float(time.time() - T0)
print("=" * 78)
nfail = 0
for k, v in checks.items():
    print("  [%s] %s" % ("PASS" if v else "FAIL", k))
    nfail += 0 if v else 1
print("  Lambda exact per n:", {n: exact[n] for n in exact})
print("  qmin rebuilt = %s vs certified %s (rel %s)"
      % (data['qmin_rebuilt'], data['qmin_certified'], data['rel_dev']))
print("  %d/%d checks  (%.0fs)" % (len(checks) - nfail, len(checks),
                                   data['runtime_seconds']))
with open(os.path.join(OUTDIR, "135_crystal_w_bridge_stage1.json"),
          "w") as f:
    json.dump({"checks": {c_: bool(v) for c_, v in checks.items()},
               "data": data, "params": {"x": 5, "dps": 70, "modes": ks}},
              f, indent=2, default=str)
print("saved -> _out/135_crystal_w_bridge_stage1.json")
