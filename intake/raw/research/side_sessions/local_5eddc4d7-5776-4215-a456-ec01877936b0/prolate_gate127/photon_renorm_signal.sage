# Hidden zeros on the RENORMALIZED photon tower.  Usage: sage photon_renorm_signal.sage p NCPU
# OpenAI's shifted signal of G = E/R_k computed on the line Re w = 3 (where it is defined):
#   S_T(x) = (1/2pi) int e^{(3+iy-5/6-iT)^2} x^{3+iy} G(3+iy) dy   (|S_T| = |x^{-iT} * Moebius form|)
# R_k = F_k - X^{2-2s} Gamma(2-s)/Gamma(s) L_*(2-s)  (eps = -1; the res terms cancel), F_k = sum S(n)/6 n^-s.
# Raw check: G = E/F_k (must match photon_tighten's eta0 numbers).
import sys, json, math, time
import numpy as np
import mpmath as mp
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 3
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
OUT = "photon_renorm_signal_%d" % p
c, Nn, divs = 6, 36, [2, 3]
Br = BrandtModule(p); L = Br.right_ideals(); H = len(L); orders = [I.left_order() for I in L]
@parallel(ncpus=NCPU)
def cm_count(i):
    O = orders[i]; b = O.basis()
    Q = QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda r, s: (b[r] * b[s].conjugate()).reduced_trace()))
    sv = Q.short_vector_list_up_to_length(Nn + 1)
    m = 0
    for v in sv[Nn]:
        x = sum(ZZ(v[k]) * b[k] for k in range(4))
        if x.reduced_trace() == -c and not any((x / d) in O for d in divs): m += 1
    return m, len(sv[1])
xs = []
for (args, kw), (m, u) in cm_count(list(range(H))):
    xs += [args[0]] * (m // max(1, u))
xs.sort()
Nwin = int(p // 108); NMAX = 160 * Nwin + 200
pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
@parallel(ncpus=NCPU)
def theta_pair(a, b):
    return list(L[a].multiply_by_conjugate(L[b]).theta_series_vector(NMAX + 1))
th = {}
for (args, kw), val in theta_pair(pairs): th[args] = val
S = np.zeros(NMAX + 1)
for n in range(1, NMAX + 1):
    S[n] = float(sum(th[(max(a, b), min(a, b))][n] for a in xs for b in xs)) / 6.0
log("CM %s, window N = %d, NMAX = %d" % (xs, Nwin, NMAX))
# L_* by its exact AFE (as in photon_renorm.sage)
forms = BinaryQF_reduced_representatives(-108, primitive_only=True)
NT = 400; rT = [0] * (NT + 1)
for Qf in forms:
    a, b, cc = Qf[0], Qf[1], Qf[2]
    for x in range(-40, 41):
        for y in range(-40, 41):
            v = a * x * x + b * x * y + cc * y * y
            if 1 <= v <= NT: rT[v] += 1
mp.mp.dps = 30
bT = [mp.mpf(r) / 2 for r in rT]; sq108 = mp.sqrt(108)
def Lstar(s):
    s = mp.mpc(s); tot = mp.mpc(0)
    for n in range(1, NT + 1):
        if bT[n] == 0: continue
        z = 2 * mp.pi * n / sq108
        tot += bT[n] * ((sq108 / (2 * mp.pi * n)) ** s * mp.gammainc(s, z) +
                        (sq108 / (2 * mp.pi * n)) ** (1 - s) * mp.gammainc(1 - s, z))
    Lam = tot + mp.mpf(3) / 2 / (s - 1) - mp.mpf(3) / 2 / s
    return Lam / ((sq108 / (2 * mp.pi)) ** s * mp.gamma(s))
X = mp.sqrt(p) / (2 * mp.pi)
dy = 0.05
ygrid = np.arange(-10.0, 40.0 + 1e-9, dy)
s_line = 3.0 + 1j * ygrid
# F on the line, vectorized in chunks
n = np.arange(1, NMAX + 1, dtype=float); logn = np.log(n); Sn = S[1:]
F = np.zeros(len(ygrid), dtype=complex)
for i0 in range(0, len(ygrid), 50):
    blk = s_line[i0:i0 + 50]
    F[i0:i0 + 50] = (np.exp(-np.outer(blk, logn)) * Sn[None, :]).sum(axis=1)
log("F on the line done; F(3) = %.12f" % F[np.argmin(abs(ygrid))].real)
@parallel(ncpus=NCPU)
def corr_at(y):
    s = mp.mpc(3, y)
    v = -X ** (2 - 2 * s) * mp.gamma(2 - s) / mp.gamma(s) * Lstar(2 - s)
    return complex(v)
corr = np.zeros(len(ygrid), dtype=complex)
idx = {float(y): i for i, y in enumerate(ygrid)}
for (args, kw), v in corr_at([float(y) for y in ygrid]):
    corr[idx[args[0]]] = v
log("correction on the line done; max |corr| = %.3e, max |corr/F| = %.3e" % (abs(corr).max(), abs(corr / F).max()))
T2 = 2.0 ** (-s_line); T3 = 3.0 ** (-s_line)
Ev = (1 + 2 * T2 ** 2) * (1 - T3 + 3 * T3 ** 2)
G = {"renorm": Ev / (F + corr), "raw": Ev / F}
mp.mp.dps = 20
zs = [float(mp.zetazero(k).imag) for k in range(1, 4)]
def Lchi(t): return mp.dirichlet(mp.mpc(0.5, t), [0, 1, -1])
grid = [0.02 * k for k in range(1, 1500)]; vals = [abs(Lchi(t)) for t in grid]
for k in range(1, len(grid) - 1):
    if vals[k] < vals[k - 1] and vals[k] < vals[k + 1] and vals[k] < 0.05: zs.append(grid[k])
zeros = sorted(zs)
xg = np.exp(np.linspace(math.log(2.0), math.log(float(Nwin)), 30))
XP = np.exp(np.outer(np.log(xg), s_line))          # x^{3+iy}
A = np.vstack([np.log(xg), np.ones_like(xg)]).T
res = {}
for name in ("raw", "renorm"):
    rows = []
    with open(OUT + "_%s.csv" % name, "w") as fh:
        fh.write("p,kind,T,exponent,dist_to_zero,maxR_0,maxR_0.1\n")
    for T in np.arange(0.0, 30.0 + 1e-9, 0.25):
        wgt = np.exp((3.0 - 5.0 / 6.0 + 1j * (ygrid - T)) ** 2) * G[name] * dy / (2 * math.pi)
        sig = np.abs(XP @ wgt)
        e = float(np.linalg.lstsq(A, np.log(sig), rcond=None)[0][0])
        R0 = float(np.max(sig / xg ** 0.5)); R1 = float(np.max(sig / xg ** 0.4))
        dz = min(abs(z - T) for z in zeros)
        rows.append((float(T), e, dz, R0, R1))
        with open(OUT + "_%s.csv" % name, "a") as fh:
            fh.write("%d,%s,%.2f,%.4f,%.3f,%.5e,%.5e\n" % (p, name, T, e, dz, R0, R1))
        print("p=%d %s T=%5.2f exponent=%+.3f dist_zero=%.2f R(1/2)=%.4f R(0.4)=%.4f" % (p, name, T, e, dz, R0, R1))
    near = [r for r in rows if r[0] >= 3 and r[2] < 0.5]
    betw = [r for r in rows if 3 <= r[0] <= 6.5]
    hi = [r for r in rows if r[0] >= 3]
    res[name] = dict(exp_T0=rows[0][1], near_mean=float(np.mean([r[1] for r in near])),
                     between_mean=float(np.mean([r[1] for r in betw])),
                     maxR_half=max(r[3] for r in hi), maxR_half_near=max(r[3] for r in near),
                     maxR_04=max(r[4] for r in hi))
    log("SUMMARY %s: T=0 exp %+.3f | near zeros mean exp %+.3f | T in [3,6.5] mean exp %+.3f | max R(1/2) T>=3 %.3f (near zeros %.3f) | max R(0.4) %.3f" % (
        name, res[name]["exp_T0"], res[name]["near_mean"], res[name]["between_mean"],
        res[name]["maxR_half"], res[name]["maxR_half_near"], res[name]["maxR_04"]))
json.dump(dict(p=int(p), window=int(Nwin), **res), open(OUT + ".json", "w"), indent=1)
log("done")
