# Test the strip connection.  Usage: sage afe_test.sage p NCPU
# Level p (= 2 mod 3), D = -108 (cubic ring class eta of conductor 6). The level's completed function:
#   Lambda(s; A) = sum_n S(n) (sqrt p/2 pi n)^s Gamma(s, 2 pi n A/sqrt p)
#                - eps * sum_n D(n) (sqrt p/2 pi n)^(2-s) Gamma(2-s, 2 pi n/(A sqrt p)),
#   S(n) = <P_eta, M(n) P_eta>, D(n) = <P_eta, M(n) W P_eta>; W permutes the CM points by Frobenius
#   (eta-pattern -> phase * eta-bar pattern). The phase and sign eps are fixed by A-independence.
# F(s) = Lambda/((sqrt p/2 pi)^s Gamma(s))/6 is compared with L(eta, s) (Dokchitser) on the strip,
# and the zeros of F in [0.55, 1.5] x [0.5, 30] are counted by the argument principle.
import sys, json, time, cmath, math
import mpmath as mp
sys.stdout.reconfigure(line_buffering=True)
p = int(sys.argv[1]); NCPU = int(sys.argv[2]) if len(sys.argv) > 2 else 12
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
sq = mp.sqrt(p)
NMAX = int(9 * math.sqrt(p)) + 200
pairs = sorted(set((max(a, b), min(a, b)) for a in xs for b in xs))
@parallel(ncpus=NCPU)
def theta_pair(a, b):
    return list(Lid[a].multiply_by_conjugate(Lid[b]).theta_series_vector(NMAX + 1))
th = {}
for (args, kw), val in theta_pair(pairs): th[args] = val
M = lambda n, a, b: th[(max(a, b), min(a, b))][n]
w = cmath.exp(2j * math.pi / 3)
eta = [w ** k for k in range(3)]
S = [0j] * (NMAX + 1)
Dvars = {}
for n in range(1, NMAX + 1):
    S[n] = sum(eta[ia].conjugate() * eta[ib] * M(n, a, b) for ia, a in enumerate(xs) for ib, b in enumerate(xs))
# W P_eta: Frobenius fixes one CM point and swaps the other two; any choice gives phase * P_etabar
for fix in range(3):
    others = [i for i in range(3) if i != fix]
    perm = {fix: fix, others[0]: others[1], others[1]: others[0]}
    WP = [eta[perm[i]] for i in range(3)]  # coefficient of e_{x_i} in W P_eta
    Dvars[fix] = [0j] + [sum(eta[ia].conjugate() * WP[ib] * M(n, a, b) for ia, a in enumerate(xs)
                             for ib, b in enumerate(xs)) for n in range(1, NMAX + 1)]
# exact coefficients: S(n) is a real element of Z[omega], so an integer; D(n) = x + y*omega in Z[omega]
Sx = [0] * (NMAX + 1)
for n in range(1, NMAX + 1):
    assert abs(S[n].imag) < 1e-6 and abs(S[n].real - round(S[n].real)) < 1e-6
    Sx[n] = int(round(S[n].real))
wmp = mp.mpc(-0.5, mp.sqrt(3) / 2)
def to_zw(z):
    y = round(z.imag / (math.sqrt(3) / 2)); x = round(z.real + y / 2.0)
    assert abs((x - y / 2.0) - z.real) < 1e-6 and abs(y * math.sqrt(3) / 2 - z.imag) < 1e-6
    return int(x), int(y)
Dexact = {f: [mp.mpc(0)] + [mp.mpc(a) + b * wmp for (a, b) in (to_zw(Dv[n]) for n in range(1, NMAX + 1))]
          for f, Dv in Dvars.items()}
S = [mp.mpc(v) for v in Sx]
Dvars = Dexact
log("H = %d, CM %s, window N = %d, NMAX = %d (coefficients exact in Z[omega])" % (H, xs, Nwin, NMAX))
log("D(n) = 0 on the window (max |D(n)| for n < N): %s" % (
    ["%.2e" % float(max(abs(Dv[n]) for n in range(1, Nwin))) for Dv in Dvars.values()]))

def Lam(s, A, Dv, eps):
    s = mp.mpc(s); tot = mp.mpc(0)
    for n in range(1, NMAX + 1):
        if S[n] != 0:
            tot += S[n] * (sq / (2 * mp.pi * n)) ** s * mp.gammainc(s, 2 * mp.pi * n * A / sq)
        if Dv[n] != 0:
            tot -= eps * Dv[n] * (sq / (2 * mp.pi * n)) ** (2 - s) * mp.gammainc(2 - s, 2 * mp.pi * n / (A * sq))
    return tot
# fix the dual phase and sign by A-independence at two test points
best = None
for fix, Dv in Dvars.items():
    for eps in (1, -1):
        err = 0.0
        for st in (mp.mpc(0.8, 3.0), mp.mpc(1.3, 7.0)):
            a1 = Lam(st, 1.0, Dv, eps); a2 = Lam(st, 1.3, Dv, eps)
            err = max(err, float(abs(a1 - a2) / max(abs(a1), mp.mpf(1e-30))))
        log("dual choice fix=%d eps=%+d: A-independence rel. error %.2e" % (fix, eps, err))
        if best is None or err < best[0]: best = (err, fix, eps)
err, fix, eps = best
Dv = Dvars[fix]
log("chosen: fix=%d eps=%+d (A-error %.2e)" % (fix, eps, err))

def F(s):
    s = mp.mpc(s)
    return Lam(s, 1.0, Dv, eps) / ((sq / (2 * mp.pi)) ** s * mp.gamma(s)) / 6

# L(eta, s) from Dokchitser (conductor 108, Gamma_R(s) Gamma_R(s+1), eps = 1)
zl = NumberField(polygen(QQ) ** 3 - 2, 't').zeta_coefficients(3000)
aL = [0] * 3001
for d in range(1, 3001):
    if moebius(d) == 0: continue
    for m in range(1, 3000 // d + 1): aL[d * m] += moebius(d) * zl[m - 1]
Ld = Dokchitser(conductor=108, gammaV=[0, 1], weight=1, eps=1, prec=53)
Ld.init_coeffs([int(a) for a in aL[1:]])

@parallel(ncpus=NCPU)
def Fpar(sig, t):
    return complex(F(complex(sig, t)))
grid = [(sig, t) for sig in (0.55, 0.7, 0.85, 1.0) for t in [2.0 * k for k in range(16)]]
Lvals = {g: complex(Ld(CC(g[0], g[1]))) for g in grid}   # PARI/Dokchitser in the main process only
cmp = {}
for (args, kw), fv in Fpar(grid):
    lv = Lvals[args]
    cmp[args] = (fv, lv)
    print("p=%d s=%.2f+%.1fi  F=%.6f%+.6fi  L=%.6f%+.6fi  |F-L|=%.2e" % (
        p, args[0], args[1], fv.real, fv.imag, lv.real, lv.imag, abs(fv - lv)))
for sig in (0.55, 0.7, 0.85, 1.0):
    errs = [abs(cmp[(sig, t)][0] - cmp[(sig, t)][1]) for (s2, t) in grid if s2 == sig]
    scale = max(abs(cmp[(sig, t)][1]) for (s2, t) in grid if s2 == sig)
    log("strip Re s = %.2f: max |F - L| = %.2e  (max |L| = %.2f)" % (sig, max(errs), scale))

# argument principle on [0.55, 1.5] x [0.5, 30]
x0, x1, y0, y1 = 0.55, 1.5, 0.5, 30.0
def edge(a, b, m): return [a + (b - a) * k / m for k in range(m)]
path = ([complex(x, y0) for x in edge(x0, x1, 60)] + [complex(x1, y) for y in edge(y0, y1, 600)] +
        [complex(x, y1) for x in edge(x1, x0, 60)] + [complex(x0, y) for y in edge(y1, y0, 600)])
@parallel(ncpus=NCPU)
def Fval(re, im):
    return complex(F(complex(re, im)))
vals = {}
for (args, kw), v in Fval([(z.real, z.imag) for z in path]):
    vals[complex(args[0], args[1])] = v
seq = [vals[z] for z in path] + [vals[path[0]]]
wind = sum(cmath.phase(seq[k + 1] / seq[k]) for k in range(len(seq) - 1)) / (2 * math.pi)
log("zeros of F in [%.2f, %.2f] x [%.1f, %.1f] (argument principle): %.3f" % (x0, x1, y0, y1, wind))
json.dump(dict(p=p, CM=xs, window=Nwin, dual_fix=fix, eps=eps, A_error=err, zeros_in_rect=wind,
               strip=[(sig, t, abs(cmp[(sig, t)][0] - cmp[(sig, t)][1]), abs(cmp[(sig, t)][1])) for (sig, t) in grid]),
          open("afe_%d.json" % p, "w"), indent=1)
log("done")
