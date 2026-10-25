# Un-hiding the zeros with complex time.  Usage: sage unhide.sage p D NCPU
# OpenAI's Gaussian e^{(s-5/6)^2} suppresses a zero at height gamma by e^{-gamma^2}. Shifting the centre
# to 5/6 + iT gives the signal of L(eta, s + iT):
#   signal_T(x) = x^{iT} sum_n mu(n) n^{-iT} K(x/n),   K(y) = y^{5/6} e^{-(log y)^2/4} / (2 sqrt pi).
# A zero rho = beta + i*gamma near T then contributes x^beta e^{(beta - 5/6)^2}, unsuppressed. So:
#   peaks of R_T(x) = |signal_T(x)|/sqrt(x) in T should sit at the zero heights;
#   the slope of log R_T(x) vs log x at a peak estimates beta - 1/2.
# mu: the tower's own coefficients at level p (the inverse of S(n)/6), and the limit (inverse of a_eta).
# True zeros of L(eta, s) = zeta_L/zeta from Dokchitser (conductor 108 or 243, Gamma_R(s)Gamma_R(s+1)).
import sys, json, math, time
import numpy as np
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); D = int(sys.argv[2]); NCPU = int(sys.argv[3]) if len(sys.argv) > 3 else 6
t0 = time.time()
def log(*a): print("[p=%d D=%d %6.1fs]" % (p, D, time.time() - t0), *a)
OUT = "unhide_%d_%d" % (p, -D)
GEN = {-108: (6, 36, [2, 3], 2, 108), -243: (9, 81, [3], 3, 243)}
c, Nn, divs, cube, cond = GEN[D]

# --- level data (as in window_bound.sage) ---
Br = BrandtModule(p); L = Br.right_ideals(); H = len(L); orders = [I.left_order() for I in L]
log("H = %d" % H)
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
log("CM classes %s, window N = %d" % (xs, Nwin))
pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
@parallel(ncpus=NCPU)
def theta_pair(a, b):
    return list(L[a].multiply_by_conjugate(L[b]).theta_series_vector(NMAX + 1))
th = {}
for (args, kw), val in theta_pair(pairs): th[args] = val
w3 = CyclotomicField(3).gen(); eta = [w3 ** k for k in range(3)]
S = [0] * (NMAX + 1)
for n in range(1, NMAX + 1):
    S[n] = QQ(sum(eta[ia] * eta[ib].conjugate() * th[(max(a, b), min(a, b))][n]
                  for ia, a in enumerate(xs) for ib, b in enumerate(xs)))
zl = NumberField(polygen(QQ) ** 3 - cube, 't').zeta_coefficients(NMAX)
aL = [0] * (NMAX + 1)
for d in range(1, NMAX + 1):
    if moebius(d) == 0: continue
    for m in range(1, NMAX // d + 1): aL[d * m] += moebius(d) * zl[m - 1]
def dir_inverse(a, N):
    inv = [0.0] * (N + 1); inv[1] = 1.0 / a[1]
    for n in range(2, N + 1):
        inv[n] = -sum(a[d] * inv[n // d] for d in divisors(n)[1:]) / a[1]
    return np.array(inv)
mu_t = dir_inverse([float(s) / 6.0 for s in S], NMAX)
mu_l = dir_inverse([float(a) for a in aL], NMAX)
log("coefficients and inverses ready (NMAX = %d)" % NMAX)

# --- true zeros of L(eta, s) ---
Ld = Dokchitser(conductor=cond, gammaV=[0, 1], weight=1, eps=1, prec=53)
Ld.init_coeffs([int(aL[n]) for n in range(1, Ld.num_coeffs() + 2)] if Ld.num_coeffs() + 1 <= NMAX else
               [int(a) for a in aL[1:]])
log("Dokchitser functional-equation check: %.2e (should be ~0)" % abs(Ld.check_functional_equation()))
Tmax = 30.0
ts = [k * 0.02 for k in range(int(Tmax / 0.02) + 1)]
vals = [abs(complex(Ld(0.5 + t * I))) for t in ts]
zeros = [ts[k] for k in range(1, len(ts) - 1) if vals[k] < vals[k - 1] and vals[k] < vals[k + 1] and vals[k] < 0.05]
log("zeros of L(eta, 1/2 + it), 0 < t < %.0f (|L| local minima < 0.05): %s" % (Tmax, ["%.3f" % z for z in zeros]))

# --- complex-time scan ---
n = np.arange(NMAX + 1, dtype=float); n[0] = 1.0
logn = np.log(n)
def Kvec(x):
    ly = math.log(x) - logn
    k = np.exp((5.0 / 6.0) * ly - ly * ly / 4.0) / (2.0 * math.sqrt(math.pi)); k[0] = 0.0
    return k
def R_T(mu, x, T):
    return abs(np.sum(mu * Kvec(x) * np.exp(-1j * T * logn))) / math.sqrt(x)
xN = float(Nwin)
Ts = np.arange(0.0, Tmax + 1e-9, 0.05)
Kx = Kvec(xN)
with open(OUT + "_scan.csv", "w") as fh:
    fh.write("T,R_tower,R_limit\n")
scan_t, scan_l = [], []
for T in Ts:
    ph = np.exp(-1j * T * logn)
    rt = abs(np.sum(mu_t * Kx * ph)) / math.sqrt(xN); rl = abs(np.sum(mu_l * Kx * ph)) / math.sqrt(xN)
    scan_t.append(rt); scan_l.append(rl)
    with open(OUT + "_scan.csv", "a") as fh: fh.write("%.3f,%.6e,%.6e\n" % (T, rt, rl))
peaks = [Ts[k] for k in range(1, len(Ts) - 1) if scan_t[k] > scan_t[k - 1] and scan_t[k] > scan_t[k + 1]
         and scan_t[k] > 3 * np.median(scan_t)]
log("peaks of R_T(N) in T (tower): %s" % ["%.2f" % t for t in peaks])
# slope at each peak: beta - 1/2
res = []
xg = np.exp(np.linspace(math.log(max(2.0, xN / 16)), math.log(xN), 25))
for T in peaks:
    Rs = [R_T(mu_t, x, T) for x in xg]
    A = np.vstack([np.log(xg), np.ones_like(xg)]).T
    slope = float(np.linalg.lstsq(A, np.log(np.array(Rs)), rcond=None)[0][0])
    near = min(zeros, key=lambda z: abs(z - T)) if zeros else None
    res.append(dict(T=float(T), slope=slope, nearest_zero=near))
    log("peak T = %6.2f  nearest zero gamma = %s  slope of log R_T vs log x (beta - 1/2) = %+.3f" % (
        T, "%.3f" % near if near is not None else "-", slope))
json.dump(dict(p=p, D=D, CM=xs, window=Nwin, zeros=zeros, peaks=[float(t) for t in peaks], slopes=res),
          open(OUT + ".json", "w"), indent=1, default=str)
log("done")
