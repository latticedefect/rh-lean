# The photon tower by renormalization.  Usage: sage photon_renorm.sage p NCPU
# P_1 = all-ones vector on the CM(-108) orbit (trivial character). W fixes P_1, so D = S and
# Lambda_k(s) = 6[M(s) - eps M(2-s)] with M(s) = sum_n b(n) (X/n)^s Gamma(s, n/X), b = S/6, X = sqrt p/2 pi.
# The target is L_*(s) = (1/2) sum_c Z_c(s) (Epstein, the three forms of disc -108), with
#   theta_*(t) = res/t + c0 + O(e^{-c/t}),  res = 3 pi/sqrt 108,  c0 = -3/2.
# Expansion: M(s) = X^s Gamma(s) L(s) - res X/(s-1) - c0/s + tiny. Renormalized level:
#   R(s) = F(s) + res X^{1-s}/((s-1)G(s)) + c0 X^{-s}/(s G(s))
#          - eps [ X^{2-2s} G(2-s)/G(s) L(2-s) - res X^{1-s}/((1-s)G(s)) - c0 X^{-s}/((2-s)G(s)) ],
#   with F = Lambda/(6 X^s G(s)). Prediction: R -> L_* locally uniformly.
import sys, json, time, cmath, math
import mpmath as mp
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 6
mp.mp.dps = 60
t0 = time.time()
def log(*a): print("[p=%d %6.1fs]" % (p, time.time() - t0), *a)
c, Nn, divs = 6, 36, [2, 3]
Br = BrandtModule(p); Lid = Br.right_ideals(); H = len(Lid); orders = [I.left_order() for I in Lid]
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
Nwin = p // 108
NMAX = int(9 * math.sqrt(p)) + 200
pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
@parallel(ncpus=NCPU)
def theta_pair(a, b):
    return list(Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(NMAX + 1))
th = {}
for (args, kw), val in theta_pair(pairs): th[args] = val
M_ = lambda n, a, b: th[(max(a, b), min(a, b))][n]
S = [0] * (NMAX + 1)
for n in range(0, NMAX + 1):
    S[n] = int(sum(M_(n, a, b) for a in xs for b in xs))
S0 = S[0]   # photon constant term: the zero Hom, once per pair
log("H = %d, CM %s, window N = %d, NMAX = %d, photon constant S(0) = %d" % (H, xs, Nwin, NMAX, S[0]))
# target coefficients: (1/2) sum over the three reduced forms of disc -108 of r_Q(n)
forms = BinaryQF_reduced_representatives(-108, primitive_only=True)
NT = 400
rT = [0] * (NT + 1)
for Q in forms:
    a, b, cc = Q[0], Q[1], Q[2]
    B = 40
    for x in range(-B, B + 1):
        for y in range(-B, B + 1):
            v = a * x * x + b * x * y + cc * y * y
            if 1 <= v <= NT: rT[v] += 1
bT = [mp.mpf(r) / 2 for r in rT]
win_ok = all(S[n] == 3 * rT[n] for n in range(1, min(Nwin, NT + 1)))
log("window check S(n) = 6 b(n) = 3 sum_c R_c(n) for n < N: %s" % win_ok)
res = 3 * mp.pi / mp.sqrt(108); c0 = mp.mpf(-3) / 2
sq108 = mp.sqrt(108)
def Lstar(s):
    # exact: Lambda_*(s) = sum b(n)[G(s,n) + G(1-s,n)] + (3/2)/(s-1) - (3/2)/s, with conductor scale sqrt108/2pi
    s = mp.mpc(s); tot = mp.mpc(0)
    for n in range(1, NT + 1):
        if bT[n] == 0: continue
        z = 2 * mp.pi * n / sq108
        tot += bT[n] * ((sq108 / (2 * mp.pi * n)) ** s * mp.gammainc(s, z) +
                        (sq108 / (2 * mp.pi * n)) ** (1 - s) * mp.gammainc(1 - s, z))
    Lam = tot + mp.mpf(3) / 2 / (s - 1) - mp.mpf(3) / 2 / s
    return Lam / ((sq108 / (2 * mp.pi)) ** s * mp.gamma(s))
# sanity: L_* at s = 2 vs its Dirichlet series
d2 = sum(bT[n] / mp.mpf(n) ** 2 for n in range(1, NT + 1))
log("L_*(2): AFE %s  vs  Dirichlet sum (n<=%d) %s" % (mp.nstr(Lstar(2), 12), NT, mp.nstr(d2, 12)))
sq = mp.sqrt(p); X = sq / (2 * mp.pi)
# photon (Eisenstein) component: theta_P = S(0) E_p + cusp, E_p = 1 + (24/(p-1)) sum sigma^(p)(n) q^n,
# and E_p | W_p = -E_p (Fricke-odd). Remove it exactly: cusp coefficients S_c = S - kappa sigma^(p).
Sm = [mp.mpf(v) for v in S]   # full level, photon included (run 2)
def Mfun(s, A=1):
    s = mp.mpc(s); tot = mp.mpc(0)
    for n in range(1, NMAX + 1):
        if Sm[n] != 0:
            tot += (Sm[n] / 6) * (X / n) ** s * mp.gammainc(s, n * A / X)
    return tot
def Lam(s, eps, A=1):
    # A-split: Lambda = M_A(s) - eps * Mdual_{1/A}(2-s); the dual uses Gamma(2-s, n/(A X))
    s = mp.mpc(s); tot = mp.mpc(0)
    for n in range(1, NMAX + 1):
        if Sm[n] != 0:
            tot += (Sm[n] / 6) * ((X / n) ** s * mp.gammainc(s, n * A / X)
                                  - eps * (X / n) ** (2 - s) * mp.gammainc(2 - s, n / (A * X)))
    A = mp.mpf(A)
    polar = -eps * S0 * A ** (s - 2) / (s - 2) - S0 * A ** s / s     # photon constant term S(0)
    return 6 * tot + polar
best = None
for eps in (1, -1):
    st = mp.mpc(0.8, 3.0)
    e = abs(Lam(st, eps, 1) - Lam(st, eps, 1.3)) / abs(Lam(st, eps, 1))
    log("eps = %+d: A-independence rel. error %s" % (eps, mp.nstr(e, 3)))
    if best is None or e < best[0]: best = (e, eps)
eps = best[1]
log("chosen eps = %+d" % eps)
def F(s):
    s = mp.mpc(s); return Lam(s, eps) / (6 * X ** s * mp.gamma(s))
def R(s):
    # F = L(s) - res X^{1-s}/((s-1)G) - eps [X^{2-2s} G(2-s)/G L(2-s) + res X^{1-s}/((s-1)G)]  (constants cancel)
    s = mp.mpc(s); G = mp.gamma(s)
    corr = res * X ** (1 - s) / ((s - 1) * G)
    corr += eps * (X ** (2 - 2 * s) * mp.gamma(2 - s) / G * Lstar(2 - s) + res * X ** (1 - s) / ((s - 1) * G))
    return F(s) + corr
# Per-level certificate: zeros of the symmetrized level Xi_p(s) = (Lambda_R(s) + Lambda_R(1-s))/2,
# Lambda_R = (sqrt108/2pi)^s Gamma(s) R(s). Xi_p is real on Re s = 1/2 and Xi_p(-1/2+it) = conj Xi_p(3/2+it).
# N_line: sign changes of Xi_p(1/2+it), t in [0.3, H].  N_box: argument principle on [-1/2, 3/2] x [0.3, H].
H = float(sys.argv[3]) if len(sys.argv) > 3 else 20.0
def LamR(s):
    s = mp.mpc(s); return (sq108 / (2 * mp.pi)) ** s * mp.gamma(s) * R(s)
@parallel(ncpus=NCPU)
def lamR_at(re, im): return complex(LamR(complex(re, im)))
def Xi_from(a, b): return 0.5 * (a + b)
nl = 400
tl = [0.3 + (H - 0.3) * k / nl for k in range(nl + 1)]
vals = {}
for (args, kw), v in lamR_at([(0.5, t) for t in tl]): vals[args[1]] = v
line = [vals[t].real for t in tl]            # Xi(1/2+it) = Re Lambda_R(1/2+it)
sc = [k for k in range(nl) if (line[k] > 0) != (line[k + 1] > 0)]
log("N_line (sign changes of Xi on the line, t in [0.3, %.0f]) = %d at t ~ %s" % (H, len(sc),
    ", ".join("%.2f" % tl[k] for k in sc)))
# box edges: right sigma = 3/2 (needs Lambda_R(3/2+it) and Lambda_R(-1/2-it)), top/bottom t = H, 0.3
ne, nh = 400, 60
tr = [0.3 + (H - 0.3) * k / ne for k in range(ne + 1)]
sh = [-0.5 + 2.0 * k / nh for k in range(nh + 1)]
pts = set()
for t in tr: pts.add((1.5, t)); pts.add((-0.5, -t))
for x in sh:
    for t in (0.3, H): pts.add((x, t)); pts.add((1 - x, -t))
L = {}
for (args, kw), v in lamR_at(sorted(pts)): L[(args[0], args[1])] = v
def Xi(x, t): return 0.5 * (L[(x, t)] + L[(1 - x, -t)])
path = ([(x, 0.3) for x in sh] + [(1.5, t) for t in tr] + [(x, H) for x in reversed(sh)])
seq = [Xi(x, t) for (x, t) in path]
seq += [Xi(1.5, t).conjugate() for t in reversed(tr)]   # left edge sigma = -1/2: conj of the right edge
seq += [seq[0]]
steps = [cmath.phase(seq[k + 1] / seq[k]) for k in range(len(seq) - 1)]
wnd = sum(steps) / (2 * math.pi)
log("N_box (argument principle on [-1/2, 3/2] x [0.3, %.0f]) = %.3f  (max phase step %.2f)" % (H, wnd, max(abs(s) for s in steps)))
log("CERTIFICATE p=%d: N_line = %d, N_box = %.3f -> %s" % (p, len(sc), wnd,
    "ALL ZEROS ON THE LINE up to height %.0f" % H if abs(wnd - len(sc)) < 0.1 else "MISMATCH (off-line zeros or resolution)"))
log("done")
