# The finite-level window bound, measured.  Usage: sage window_bound.sage p NCPU
# At level p (= 2 mod 3), D in {-108, -243}:
#   CM cells: classes whose order holds an optimal embedding of Z[c*omega] (c = 6, 9).
#   S(n) = sum_{a,b} eta_a conj(eta_b) #Hom_n(E_a, E_b), from the theta series of the CM pairs only.
#   mu(n): the Dirichlet inverse of S(n)/6.
#   tower signal(x) = sum_n mu(n) K(x/n), with K(y) = y^(5/6) exp(-(log y)^2/4) / (2 sqrt(pi));
#     this is OpenAI's signal with c = 0 and 1/L replaced by the level's inverse.
#   limit signal(x): the same with a_eta(n) from zeta_L/zeta (L = Q(2^(1/3)), Q(3^(1/3))).
#   R(x) = |signal(x)| / sqrt(x). The window bound asks that R stay bounded on 1 <= x <= N = p/|D|,
#     uniformly in p.
# Streams every line to stdout and appends rows to window_bound_<p>.csv; JSON summary per (p, D).
import sys, json, math, time
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 6
assert p % 3 == 2 and is_prime(p)
OUT = "window_bound_%d.csv" % p
t0 = time.time()
def log(*a):
    print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)

Br = BrandtModule(p)
L = Br.right_ideals()
H = len(L)
log("Brandt module: H = %d classes" % H)
orders = [I.left_order() for I in L]

def norm_form(O):
    b = O.basis()
    return QuadraticForm(ZZ, matrix(ZZ, 4, 4, lambda i, j: (b[i] * b[j].conjugate()).reduced_trace())), b

GEN = {-3: (1, 1, []), -12: (2, 4, [2]), -27: (3, 9, [3]), -108: (6, 36, [2, 3]), -243: (9, 81, [3])}
@parallel(ncpus=NCPU)
def cm_counts(i):
    O = orders[i]
    Q, b = norm_form(O)
    sv = Q.short_vector_list_up_to_length(82)
    units = len(sv[1])
    out = {}
    for D, (c, N, divs) in GEN.items():
        m = 0
        for v in sv[N]:
            x = sum(ZZ(v[k]) * b[k] for k in range(4))
            if x.reduced_trace() != -c: continue
            if any((x / d) in O for d in divs): continue
            m += 1
        out[D] = m
    return units, out

cm = {}
for (args, kw), val in cm_counts(list(range(H))):
    cm[args[0]] = val
units = [cm[i][0] for i in range(H)]
log("unit counts: %s" % sorted(set(units)))
for D in GEN:
    hits = [(i, cm[i][1][D], units[i]) for i in range(H) if cm[i][1][D] > 0]
    log("D = %4d: optimal embeddings (class, m, #units) = %s" % (D, hits))

chi3 = lambda n: kronecker(-3, n)
def artin(cube, N):
    zl = NumberField(polygen(QQ) ** 3 - cube, 't').zeta_coefficients(N)
    a = [0] + [zl[n - 1] for n in range(1, N + 1)]
    mu = [0] + [moebius(n) for n in range(1, N + 1)]
    out = [0] * (N + 1)
    for d in range(1, N + 1):
        if mu[d] == 0: continue
        for m in range(1, N // d + 1):
            out[d * m] += mu[d] * a[m]
    return out

def dir_inverse(a, N):
    inv = [0.0] * (N + 1); inv[1] = 1.0 / a[1]
    for n in range(2, N + 1):
        s = 0.0
        d = 2
        for d in divisors(n)[1:]:
            s += a[d] * inv[n // d]
        inv[n] = -s / a[1]
    return inv

def K(y):
    ly = math.log(y)
    return math.exp((5.0 / 6.0) * ly - ly * ly / 4.0) / (2.0 * math.sqrt(math.pi))

def signal(mu, x, N):
    return sum(mu[n] * K(x / n) for n in range(1, N + 1) if mu[n] != 0)

w3 = CyclotomicField(3).gen()
summary = {}
with open(OUT, "a") as fh:
    fh.write("p,D,x,in_window,R_tower,R_limit,R_tower_halfN\n")
for D, cube in [(-108, 2), (-243, 3)]:
    c, Nn, _ = GEN[D]
    xs = []
    for i in range(H):
        mult = cm[i][1][D] // max(1, units[i])   # calibrated at p = 167
        xs += [i] * mult
    Nwin = p // (-D)
    if len(xs) != 3 or Nwin < 2:
        log("D = %d: CM points %s, window N = %d: skipped" % (D, xs, Nwin)); continue
    NMAX = 160 * Nwin + 200
    pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
    @parallel(ncpus=NCPU)
    def theta_pair(a, b):
        lat = L[a] if a == b else L[a]
        return list(L[a].multiply_by_conjugate(L[b]).theta_series_vector(NMAX + 1))
    th = {}
    for (args, kw), val in theta_pair(pairs):
        th[args] = val
    log("D = %d: CM classes %s, window N = %d, theta to %d" % (D, xs, Nwin, NMAX))
    eta = [w3 ** k for k in range(3)]
    S = [0] * (NMAX + 1)
    for n in range(1, NMAX + 1):
        tot = 0
        for ia, a in enumerate(xs):
            for ib, b in enumerate(xs):
                tot += eta[ia] * eta[ib].conjugate() * th[(max(a, b), min(a, b))][n]
        S[n] = QQ(tot)
    aL = artin(cube, NMAX)
    cut = next((n for n in range(1, NMAX + 1) if gcd(n, c) == 1 and S[n] != 6 * aL[n]), None)
    log("D = %d: S(1) = %s; S(n) = 6 a(n) holds for (n,%d)=1 below n = %s (p/|D| = %.1f)" % (D, S[1], c, cut, p / (-D)))
    mu_t = dir_inverse([float(s) / 6.0 for s in S], NMAX)
    mu_l = dir_inverse([float(a) for a in aL], NMAX)
    mu_t2 = dir_inverse([float(s) / 6.0 for s in S], NMAX // 2)
    grid = sorted(set([1.0 + k * (Nwin - 1.0) / 60 for k in range(61)] +
                      [Nwin * (1.0 + 0.25 * k) for k in range(1, 13)]))
    Rmax_in, Rmax_lim = 0.0, 0.0
    for x in grid:
        rt = abs(signal(mu_t, x, NMAX)) / math.sqrt(x)
        rl = abs(signal(mu_l, x, NMAX)) / math.sqrt(x)
        rt2 = abs(signal(mu_t2, x, NMAX // 2)) / math.sqrt(x)
        inw = x <= Nwin
        if inw: Rmax_in = max(Rmax_in, rt); Rmax_lim = max(Rmax_lim, rl)
        with open(OUT, "a") as fh:
            fh.write("%d,%d,%.4f,%d,%.6e,%.6e,%.6e\n" % (p, D, x, inw, rt, rl, rt2))
        print("p=%d D=%d x=%9.3f %s R_tower=%.4e R_limit=%.4e R_tower(N/2)=%.4e" % (
            p, D, x, "win" if inw else "out", rt, rl, rt2))
    summary[str(D)] = dict(p=int(p), D=int(D), CM=xs, window=Nwin, coeff_cutoff=cut, Rmax_tower_in_window=Rmax_in,
                      Rmax_limit_in_window=Rmax_lim)
    log("D = %d: max over window  R_tower = %.4e   R_limit = %.4e" % (D, Rmax_in, Rmax_lim))
    with open("window_bound_%d.json" % p, "w") as fh:
        json.dump(summary, fh, indent=1, default=str)
log("done")
