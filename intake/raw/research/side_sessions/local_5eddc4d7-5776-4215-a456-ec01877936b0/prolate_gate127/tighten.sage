# Tighten the bound.  Usage: sage tighten.sage p D NCPU
# signal_T(x) = x^{iT} sum_n mu(n) n^{-iT} K(x/n) is the complex-time shifted signal (centre 5/6 + iT).
# For each T: the growth exponent e(T) = slope of log|signal_T(x)| vs log x on the level's window,
# and R_delta(x) = |signal_T(x)| / x^{1/2 - delta} for delta = 0, 0.1, 0.2.
# If the un-hidden zeros sit on the line, e(T) is about 1/2 for T among the zeros. Then R_0 stays
# bounded while R_0.1 and R_0.2 grow with the window: the tighter bound lights up.
import sys, json, math, time
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); D = int(sys.argv[2]); NCPU = int(sys.argv[3]) if len(sys.argv) > 3 else 3
t0 = time.time()
def log(*a): print("[p=%d D=%d %6.1fs]" % (p, D, time.time() - t0), *a)
OUT = "tighten_%d_%d" % (p, -D)
GEN = {-108: (6, 36, [2, 3]), -243: (9, 81, [3])}
c, Nn, divs = GEN[D]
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
Nwin = p // (-D); NMAX = 160 * Nwin + 200
pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
@parallel(ncpus=NCPU)
def theta_pair(a, b):
    return list(L[a].multiply_by_conjugate(L[b]).theta_series_vector(NMAX + 1))
th = {}
for (args, kw), val in theta_pair(pairs): th[args] = val
w3 = CyclotomicField(3).gen(); eta = [w3 ** k for k in range(3)]
S = [0.0] * (NMAX + 1)
for n in range(1, NMAX + 1):
    S[n] = float(QQ(sum(eta[ia] * eta[ib].conjugate() * th[(max(a, b), min(a, b))][n]
                        for ia, a in enumerate(xs) for ib, b in enumerate(xs)))) / 6.0
inv = [0.0] * (NMAX + 1); inv[1] = 1.0 / S[1]
for n in range(2, NMAX + 1):
    inv[n] = -sum(S[d] * inv[n // d] for d in divisors(n)[1:]) / S[1]
mu = np.array(inv)
log("CM %s, window N = %d, NMAX = %d" % (xs, Nwin, NMAX))
try:
    zeros = json.load(open("zeros_%d.json" % (-D)))
except Exception:
    zeros = []
n = np.arange(NMAX + 1, dtype=float); n[0] = 1.0; logn = np.log(n)
xg = np.exp(np.linspace(math.log(2.0), math.log(float(Nwin)), 30))
ly = np.log(xg)[:, None] - logn[None, :]
Kmat = np.exp((5.0 / 6.0) * ly - ly * ly / 4.0) / (2.0 * math.sqrt(math.pi)); Kmat[:, 0] = 0.0
KM = Kmat * mu[None, :]
A = np.vstack([np.log(xg), np.ones_like(xg)]).T
with open(OUT + ".csv", "w") as fh:
    fh.write("p,D,T,exponent,dist_to_zero,maxR_0,maxR_0.1,maxR_0.2\n")
rows = []
for T in np.arange(0.0, 30.0 + 1e-9, 0.25):
    sig = np.abs(KM @ np.exp(-1j * T * logn))
    e = float(np.linalg.lstsq(A, np.log(sig), rcond=None)[0][0])
    R = {d: float(np.max(sig / xg ** (0.5 - d))) for d in (0.0, 0.1, 0.2)}
    dz = min((abs(z - T) for z in zeros), default=float("nan"))
    rows.append((float(T), e, dz, R[0.0], R[0.1], R[0.2]))
    with open(OUT + ".csv", "a") as fh:
        fh.write("%d,%d,%.2f,%.4f,%.3f,%.5e,%.5e,%.5e\n" % (p, D, T, e, dz, R[0.0], R[0.1], R[0.2]))
    print("p=%d D=%d T=%5.2f exponent=%+.3f dist_zero=%.2f maxR(1/2)=%.4f maxR(0.4)=%.4f maxR(0.3)=%.4f" % (
        p, D, T, e, dz, R[0.0], R[0.1], R[0.2]))
hi = [r for r in rows if r[0] >= 3.0]
summ = dict(p=p, D=D, window=Nwin, exponent_T0=rows[0][1],
            mean_exponent_T_ge_3=float(np.mean([r[1] for r in hi])),
            median_exponent_T_ge_3=float(np.median([r[1] for r in hi])),
            maxR_half=max(r[3] for r in hi), maxR_0p4=max(r[4] for r in hi), maxR_0p3=max(r[5] for r in hi))
json.dump(summ, open(OUT + ".json", "w"), indent=1)
log("SUMMARY exponent(T=0) = %+.3f | T>=3: mean exponent = %+.3f, median = %+.3f | max R at 1/2 = %.4f, at 0.4 = %.4f, at 0.3 = %.4f" % (
    summ["exponent_T0"], summ["mean_exponent_T_ge_3"], summ["median_exponent_T_ge_3"],
    summ["maxR_half"], summ["maxR_0p4"], summ["maxR_0p3"]))
