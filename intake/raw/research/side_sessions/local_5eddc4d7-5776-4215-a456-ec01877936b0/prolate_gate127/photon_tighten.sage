# Complex time on the photon tower.  Usage: sage photon_tighten.sage p NCPU
# Same test as tighten.sage, with the trivial character on the CM(-108) orbit (the photon level: full
# coefficients, Eisenstein part included). The level's L-series is L_k = sum S(n)/6 n^-s; on the window it is
# L_* = L(eta0) E. OpenAI's target is 1/L(eta0) = E / L_*, so mu_eta0 = mu_k * e with
# E = (1 + 2*4^-s)(1 - 3^-s + 3*9^-s) = 1 - 3^-s + 2*4^-s + 3*9^-s - 2*12^-s + 6*36^-s.
# signal_T(x) = x^{iT} sum_n mu(n) n^{-iT} K(x/n), the Gaussian centred at 5/6 + iT.
import sys, json, math, time
import numpy as np
import mpmath as mp
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 4
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
OUT = "photon_tighten_%d" % p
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
Nwin = p // 108; NMAX = 160 * Nwin + 200
pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
@parallel(ncpus=NCPU)
def theta_pair(a, b):
    return list(L[a].multiply_by_conjugate(L[b]).theta_series_vector(NMAX + 1))
th = {}
for (args, kw), val in theta_pair(pairs): th[args] = val
S = [0.0] * (NMAX + 1)
for n in range(1, NMAX + 1):
    S[n] = float(sum(th[(max(a, b), min(a, b))][n] for a in xs for b in xs)) / 6.0
log("CM %s, window N = %d, NMAX = %d, S(1) = %.1f" % (xs, Nwin, NMAX, S[1]))
inv = [0.0] * (NMAX + 1); inv[1] = 1.0 / S[1]
for n in range(2, NMAX + 1):
    inv[n] = -sum(S[d] * inv[n // d] for d in divisors(n)[1:]) / S[1]
Ecoef = {1: 1, 3: -1, 4: 2, 9: 3, 12: -2, 36: 6}
mu_star = np.array(inv)
mu_eta0 = np.zeros(NMAX + 1)
for d, e in Ecoef.items():
    mu_eta0[d::d] += e * mu_star[1:NMAX // d + 1][:len(mu_eta0[d::d])]
# exact Moebius of zeta_K = zeta L(chi_-3) for the window check
def chi(n): return 0 if n % 3 == 0 else (1 if n % 3 == 1 else -1)
aK = [0] * (NMAX + 1)
for d in range(1, NMAX + 1):
    cd = chi(d)
    if cd:
        aK[d::d] = [v + cd for v in aK[d::d]]
invK = [0.0] * (NMAX + 1); invK[1] = 1.0
for n in range(2, NMAX + 1):
    invK[n] = -sum(aK[d] * invK[n // d] for d in divisors(n)[1:])
okwin = max(abs(mu_eta0[n] - invK[n]) for n in range(1, Nwin))
log("window check: max |mu_eta0(n) - mu_K(n)| over n < N = %.2e" % okwin)
# zeros of zeta_K below 30: zeta and L(chi_-3)
mp.mp.dps = 20
zs = [float(mp.zetazero(k).imag) for k in range(1, 4)]
def Lchi(t): return mp.dirichlet(mp.mpc(0.5, t), [0, 1, -1])
grid = [0.02 * k for k in range(1, 1500)]
vals = [abs(Lchi(t)) for t in grid]
for k in range(1, len(grid) - 1):
    if vals[k] < vals[k - 1] and vals[k] < vals[k + 1] and vals[k] < 0.05:
        zs.append(grid[k])
zeros = sorted(zs)
log("zeros of zeta_K below 30: %s" % ", ".join("%.2f" % z for z in zeros))
n = np.arange(NMAX + 1, dtype=float); n[0] = 1.0; logn = np.log(n)
xg = np.exp(np.linspace(math.log(2.0), math.log(float(Nwin)), 30))
ly = np.log(xg)[:, None] - logn[None, :]
Kmat = np.exp((5.0 / 6.0) * ly - ly * ly / 4.0) / (2.0 * math.sqrt(math.pi)); Kmat[:, 0] = 0.0
A = np.vstack([np.log(xg), np.ones_like(xg)]).T
res = {}
for name, mu in (("eta0", mu_eta0), ("star", mu_star)):
    KM = Kmat * mu[None, :]
    with open(OUT + "_%s.csv" % name, "w") as fh:
        fh.write("p,target,T,exponent,dist_to_zero,maxR_0,maxR_0.1,maxR_0.2\n")
    rows = []
    for T in np.arange(0.0, 30.0 + 1e-9, 0.25):
        sig = np.abs(KM @ np.exp(-1j * T * logn))
        e = float(np.linalg.lstsq(A, np.log(sig), rcond=None)[0][0])
        R = {d: float(np.max(sig / xg ** (0.5 - d))) for d in (0.0, 0.1, 0.2)}
        dz = min(abs(z - T) for z in zeros)
        rows.append((float(T), e, dz, R[0.0], R[0.1], R[0.2]))
        with open(OUT + "_%s.csv" % name, "a") as fh:
            fh.write("%d,%s,%.2f,%.4f,%.3f,%.5e,%.5e,%.5e\n" % (p, name, T, e, dz, R[0.0], R[0.1], R[0.2]))
        print("p=%d %s T=%5.2f exponent=%+.3f dist_zero=%.2f maxR(1/2)=%.4f maxR(0.4)=%.4f maxR(0.3)=%.4f" % (
            p, name, T, e, dz, R[0.0], R[0.1], R[0.2]))
    hi = [r for r in rows if r[0] >= 3.0]
    near = [r for r in hi if r[2] < 0.5]
    res[name] = dict(exponent_T0=rows[0][1], median_exponent_T_ge_3=float(np.median([r[1] for r in hi])),
                     median_exponent_near_zeros=float(np.median([r[1] for r in near])) if near else None,
                     maxR_half=max(r[3] for r in hi), maxR_0p4=max(r[4] for r in hi), maxR_0p3=max(r[5] for r in hi))
    log("SUMMARY %s: exponent(T=0) = %+.3f | T>=3 median = %+.3f | near zeros median = %s | max R at 1/2 = %.4f, 0.4 = %.4f, 0.3 = %.4f" % (
        name, res[name]["exponent_T0"], res[name]["median_exponent_T_ge_3"],
        "%+.3f" % res[name]["median_exponent_near_zeros"] if near else "n/a",
        res[name]["maxR_half"], res[name]["maxR_0p4"], res[name]["maxR_0p3"]))
json.dump(dict(p=int(p), window=int(Nwin), **res), open(OUT + ".json", "w"), indent=1)
log("done")
