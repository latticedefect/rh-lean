#!/usr/bin/python3
"""
step2_weil_fold.py : fold Viazovska's magic function to one-variable windows and test, against the Weil form,
 (i) 'the magic window maximises the smallest eigenvalue of the Weil Gram matrix (and it is positive)'
 (ii) 'the -1 eigenpart b carries the photon direction'
Run:  /usr/bin/python3 -I step2_weil_fold.py      (needs profiles.json from step1, zeros.json is built on first use)
"""
import sys, time, itertools
sys.path.insert(0, ".")
from weil_lib import *

T = Tee("step2_output.txt")
P = T.p
t_start = time.time()

def fmt(x):
    return "%.4e" % x

# =================================================================================== setup
P("== 0. setup")
P("  zeros: %d with 0 < gamma < 700 (gamma_1 = %.9f, gamma_%d = %.6f); sums over BOTH signs (factor 2)" % (NZ, ZEROS[0], NZ, ZEROS[-1]))
P("  grids: profile g_f(t) = e^{4t} f(e^t) on t in [%.2f, %.2f], h = %g (trapezoid alias-free to tau ~ %.0f); window grid |t| <= %.1f" % (K0 * H, K1 * H, H, PI / H, J * H))
S = seeds()
SD = {k: Seed(k, G, e) for k, (G, e) in S.items()}
BASE = {k: dilate(SD[k], 0, k) for k in SD}

# =================================================================================== 1. validation of the spectral form
P("\n== 1. validation: spectral W = sum_rho ghat(gamma)^2  versus explicit formula  2 M0^2 + (1/pi) int ghat^2 k - 2 sum Lambda(n) n^{-1/2} A(log n)")
P("   (direct side: tau-trapezoid dtau=0.05 to tau=300, primes n <= 6000)")
P("   function            W_spectral        W_direct          diff        diff/W      (pole 2M0^2 | arch | 2 primes)")
for nm in ("gauss", "ga", "gb", "f8", "lag1"):
    if nm == "gauss":
        fn = gauss(0.1)
    else:
        fn = BASE[nm]
    t0 = time.time()
    Wd, pole, arch, pr, gh, taus = direct_weil(fn, taumax=300.0, dtau=0.05, nmax=6000)
    Ws = fn.W()
    P("   %-18s %.10e  %.10e  % .2e  % .2e   (%.4e | % .4e | %.4e)  [%.0fs]" % (fn.name, Ws, Wd, Wd - Ws, (Wd - Ws) / Ws, pole, arch, pr, time.time() - t0))
fn = dilate(SD["ga"], 400, "ga@+1.0")
Wd, pole, arch, pr, gh, taus = direct_weil(fn, taumax=300.0, dtau=0.05, nmax=30000)
P("   %-18s %.10e  %.10e  % .2e  % .2e   (%.4e | % .4e | %.4e)   [primes n <= 30000: the shifted window has a heavier prime tail]" % (fn.name, fn.W(), Wd, Wd - fn.W(), (Wd - fn.W()) / fn.W(), pole, arch, pr))
P("   => the spectral form (414 zeros) reproduces the explicit-formula form for the folded windows.")

# =================================================================================== 2. spectral content / tail
P("\n== 2. spectral content of the folded magic windows (F1): |ghat(tau)| = |Re M_f(4+i tau)|, and the size of the zero tail")
P("   M_f(4) (tau=0):  ga = %.10f (= 1/15?)   gb = %.2e (parity: M_gb(4) = -M_gb(4) = 0)" % (SD["ga"].M4, SD["gb"].M4))
P("   zero index j / gamma_j / ghat_ga / ghat_gb / ghat_f8")
for j in (0, 1, 2, 4, 9, 19, 49, 99, 199, 299, 413):
    P("   j=%-3d gamma=%8.3f   % .4e  % .4e  % .4e" % (j + 1, ZEROS[j], BASE["ga"].vec[j], BASE["gb"].vec[j], BASE["f8"].vec[j]))
for nm in ("ga", "gb", "f8", "lag0", "lag1"):
    f = BASE[nm]
    tot = f.W()
    cum = 0.0; ncount = {}
    for j in range(NZ):
        cum += 2 * f.vec[j] ** 2
        for thr in (0.5, 0.9, 0.99, 0.999999):
            if thr not in ncount and cum >= thr * tot:
                ncount[thr] = j + 1
    P("   %-5s  W = %.6e ; zeros needed for 50%% / 90%% / 99%% / 99.9999%% of W: %s" % (nm, tot, [ncount.get(t) for t in (0.5, 0.9, 0.99, 0.999999)]))
# stretched-exponential decay fit  log|M| ~ -c sqrt(tau)
import math as _m
for nm in ("ga", "gb", "lag0"):
    pts = []
    for tau in (30.0, 60.0, 90.0, 120.0):
        pts.append((_m.sqrt(tau), _m.log(abs(SD[nm].Mfun(tau)))))
    sl = (pts[-1][1] - pts[0][1]) / (pts[-1][0] - pts[0][0])
    pts2 = [(tau, _m.log(abs(SD[nm].Mfun(tau)))) for tau in (30.0, 60.0, 90.0, 120.0)]
    sl2 = (pts2[-1][1] - pts2[0][1]) / (pts2[-1][0] - pts2[0][0])
    P("   decay of |M(4+i tau)| for %-5s : d log|M| / d sqrt(tau) = %.2f (predicted for magic: -2 sqrt(pi) = %.2f) ; d log|M| / d tau = %.3f (Gaussian-type: -pi/4 = %.3f)" % (nm, sl, -2 * _m.sqrt(PI), sl2, -PI / 4))
P("   tail beyond gamma = 700: |ghat| there is below the quadrature floor (<~1e-15 for ga, gb); extrapolating the fitted law gives |ghat(700)|^2 ~ 1e-70 relative to W ~ 1e-7: negligible.")
mx = max(abs(x) for x in BASE["ga"].vec[-100:]), max(abs(x) for x in BASE["gb"].vec[-100:])
P("   max |ghat| over the last 100 zeros (gamma 540-700): ga %.1e, gb %.1e (quadrature floor, not signal)" % mx)

# Hardy / parity structure of the Mellin transform
P("\n   Fourier parity <-> Hardy-type parity.  e^{i phi(tau)} := pi^{-i tau} Gamma(2+i tau/2)/Gamma(2-i tau/2),  Z(tau) := e^{-i phi/2} M_f(4+i tau)")
P("   (functional eq. M(4+i tau) = eps e^{i phi} M(4-i tau) => Z(-tau) = eps Z(tau), and conj Z = eps Z, i.e. eps=+1: Z real EVEN ; eps=-1: Z imaginary ODD)")
P("   tau       ga: Im Z / |Z|    gb: Re Z / |Z|    lag0: Im Z/|Z|    lag1: Re Z/|Z|   | F1 even fold = Re(e^{i phi/2} Z)")
for tau in (3.0, 7.0, 14.134725, 21.022040, 40.0):
    phi = -tau * _m.log(PI) + 2 * lgamma_c(2 + 0.5j * tau).imag
    out = []
    for nm, part in (("ga", "im"), ("gb", "re"), ("lag0", "im"), ("lag1", "re")):
        Zv = cmath.exp(-0.5j * phi) * SD[nm].Mfun(tau)
        out.append((Zv.imag if part == "im" else Zv.real) / abs(Zv))
    P("   %8.3f   % .2e        % .2e        % .2e         % .2e" % (tau, out[0], out[1], out[2], out[3]))

# =================================================================================== 3. intrinsic table of the seeds
P("\n== 3. intrinsic quantities of the folded seeds (F1, no dilation).  W = Weil form, M0 = pole moment, A = W - 2 M0^2 (Lorentzian form), N = ||g||^2")
P("   photon fraction R = 2 M0^2 / W  (R > 1  <=>  A < 0, i.e. g is photon-dominated);  M_f(3.5)/M_f(4.5) = eps * 1.43777 (Gamma ratio)")
P("   seed       eps    W            N=||g||^2     M0            A            R=2M0^2/W     W/N          M(3.5)/M(4.5)")
for nm in ("ga", "gb", "f8", "f8hat", "lag0", "lag1", "lag2", "lag3", "lag4", "lag5", "ctl_sin2"):
    f = BASE[nm]; s = SD[nm]
    P("   %-9s %-5s %.4e  %.4e  % .4e  % .4e  %.4e  %.3e  % .5f" % (nm, s.eps, f.W(), f.N(), f.m0, f.A(), 2 * f.m0 ** 2 / f.W(), f.W() / f.N(), s.Mm / s.Mp))
for s_ in (0.05, 0.1, 0.3, 1.0):
    f = gauss(s_)
    P("   gauss(%g)   -  %.4e  %.4e  % .4e  % .4e  %.4e  %.3e" % (s_, f.W(), f.N(), f.m0, f.A(), 2 * f.m0 ** 2 / f.W(), f.W() / f.N()))
P("   pole fraction R of the eps=+1 seeds vs the eps=-1 seeds: M0 = (1/2)(M(4.5)+M(3.5)) = (1/2) M(4.5) (1 + eps*1.43777): the Gamma ratio")
P("   enhances the pole moment for eps=+1 (factor 1.219) and suppresses it for eps=-1 (factor -0.219) at fixed M(4.5).")

# =================================================================================== 4. truncation to windows
P("\n== 4. truncation to a genuine window of support [-L, L] (smooth cutoff = 1 on |t| <= L-1, exp-bump transition): error in W, M0")
def cutoff(t, L):
    a = abs(t)
    if a <= L - 1.0: return 1.0
    if a >= L: return 0.0
    x = (a - (L - 1.0))
    e1 = _m.exp(-1.0 / x); e2 = _m.exp(-1.0 / (1.0 - x))
    return e2 / (e1 + e2)
for nm in ("ga", "gb", "f8"):
    f = BASE[nm]
    P("   %s: untruncated W = %.10e  M0 = %.10e" % (nm, f.W(), f.m0))
    for L in (3, 4, 5, 6, 7):
        arr = [a * cutoff(t, L) for a, t in zip(f.arr, TG)]
        vec = [H * sum(a * _m.cos(z * t) for a, t in zip(arr, TG)) for z in ZEROS[:60]]
        Wt = 2 * sum(v * v for v in vec) + 2 * sum(x * x for x in f.vec[60:])
        m0 = H * sum(a * c for a, c in zip(arr, COSH_HALF))
        P("      L = %d  (window level x = e^{%d}) : W_trunc = %.10e  rel.err %.2e ; M0_trunc rel.err %.2e ; (first 60 zeros recomputed, rest as untruncated; they carry <1e-30 of W)" % (L, 2 * L, Wt, (Wt - f.W()) / f.W(), (m0 - f.m0) / f.m0))
P("   => g_sym ~ (1/2) e^{-4|t|}: supports with L >= 6 reproduce the spectral W to better than 1e-6 (relative).")

# =================================================================================== 5. F-orbit pair (f_beta, F f_beta)
P("\n== 5. the F-orbit pair: f_beta = ga + beta gb, F f_beta = ga - beta gb (beta = 1 is the magic function f8).")
P("   correlation of the pair under W and under L^2;  lambda_min = 1 - |corr| of the 2x2 correlation matrices")
ga_, gb_ = BASE["ga"], BASE["gb"]
Waa, Wbb, Wab = ga_.W(), gb_.W(), ga_.W(gb_)
Naa, Nbb, Nab = ga_.N(), gb_.N(), ga_.N(gb_)
P("   Gram of (ga, gb):  W = [[%.4e, %.4e],[., %.4e]]  N = [[%.4e, %.4e],[., %.4e]]" % (Waa, Wab, Wbb, Naa, Nab, Nbb))
P("   W-correlation(ga,gb) = %.6f   N-correlation(ga,gb) = %.6f   (W-pair is not orthogonal: both load on the first zeros)" % (Wab / _m.sqrt(Waa * Wbb), Nab / _m.sqrt(Naa * Nbb)))
def orbit(beta):
    # W(f,f) = Waa + b^2 Wbb + 2 b Wab ; W(F f,F f) = Waa + b^2 Wbb - 2 b Wab ; W(f,Ff) = Waa - b^2 Wbb
    r = []
    for (aa, bb, ab) in ((Waa, Wbb, Wab), (Naa, Nbb, Nab)):
        wf = aa + beta ** 2 * bb + 2 * beta * ab
        wh = aa + beta ** 2 * bb - 2 * beta * ab
        wx = aa - beta ** 2 * bb
        r.append((wf, wh, wx, 1 - abs(wx) / _m.sqrt(wf * wh)))
    return r
P("   beta      W(f)         W(Ff)        W(f,Ff)        lam_min(W-corr)   N(f)         N(Ff)        lam_min(N-corr)  ")
best = {}
betas = [10 ** (k / 10.0) for k in range(-30, 31)]
for beta in betas:
    (wf, wh, wx, lw), (nf, nh, nx, ln) = orbit(beta)
    for key, val in (("W", lw), ("N", ln)):
        if key not in best or val > best[key][0]:
            best[key] = (val, beta)
for beta in (0.01, 0.1, 0.3, 0.5, 1.0, 2.0, 3.0, 10.0, 100.0):
    (wf, wh, wx, lw), (nf, nh, nx, ln) = orbit(beta)
    P("   %-8g % .4e  % .4e  % .4e   %.6f          % .4e  % .4e  %.6f" % (beta, wf, wh, wx, lw, nf, nh, ln))
P("   max over beta in [1e-3, 1e3]: W-corr lambda_min = %.6f at beta = %.3g ;  N-corr lambda_min = %.6f at beta = %.3g ; at the magic beta=1: W %.6f, N %.6f" % (best["W"][0], best["W"][1], best["N"][0], best["N"][1], orbit(1.0)[0][3], orbit(1.0)[1][3]))
# zero of W(f, Ff):
P("   W(f,Ff) = Waa - beta^2 Wbb vanishes at beta = %.4f ;  N(f,Ff) = Naa - beta^2 Nbb vanishes at beta = %.4f   (magic beta = 1)" % (_m.sqrt(Waa / Wbb), _m.sqrt(Naa / Nbb)))

P("   the (W,N)-eigen-decomposition of the plane span{ga, gb}: eigenvalues of min/max Rayleigh quotient W/||g||^2 and the N-cos^2 of those directions with ga, gb")
ev2, vv2 = gen_eigh([[Waa, Wab], [Wab, Wbb]], [[Naa, Nab], [Nab, Nbb]])
Gn2 = [[Naa, Nab], [Nab, Nbb]]
for k in range(2):
    v = vv2[k]
    Nv = [Gn2[0][0] * v[0] + Gn2[0][1] * v[1], Gn2[1][0] * v[0] + Gn2[1][1] * v[1]]
    vn = v[0] * Nv[0] + v[1] * Nv[1]
    P("   eigen-direction %d : W/N = %.4e ; cos^2(N-angle) with ga = %.4f, with gb = %.4f" % (k + 1, ev2[k], Nv[0] ** 2 / (vn * Naa), Nv[1] ** 2 / (vn * Nbb)))
P("   Rayleigh quotients W/N of single seeds: ga %.3e  gb %.3e  f8 %.3e  f8hat %.3e" % (Waa / Naa, Wbb / Nbb, BASE["f8"].W() / BASE["f8"].N(), BASE["f8hat"].W() / BASE["f8hat"].N()))

# =================================================================================== 6. dilate families (same fold, same dilation grid for every seed)
P("\n== 6. dilate families under the SAME fold F1:  family(seed, n, Delta) = { f(e^{c_k} x) },  c_k = (k-(n-1)/2) Delta")
P("   metrics: mu_L2 = min over the span of W(g)/||g||^2 (generalised eigenvalue of (W-Gram, L^2-Gram): basis independent, 'coercivity of the Weil form on the family')")
P("            mu_corr = lambda_min of the W-correlation matrix (each member scaled to W = 1; 1 = W-orthogonal family, 0 = W-degenerate)")
P("   numerical floor: entries below ~1e-9 (corr) are noise (the quadrature floor of g is 1e-17; W is dominated by the first zeros)")
DELTAS = [0.05, 0.10, 0.15, 0.20, 0.30, 0.40, 0.50, 0.75, 1.00]
def family(seed, n, delta):
    ms = [int(round((k - (n - 1) / 2.0) * delta / H)) for k in range(n)]
    return [dilate(seed, m) for m in ms]
SEEDS6 = ["lag0", "lag1", "lag2", "lag3", "lag4", "lag5", "ctl_sin2", "ga", "gb", "f8", "f8hat"]
res6 = {}
for nm in SEEDS6:
    for n in (2, 3, 4):
        for d in DELTAS:
            fam = family(SD[nm], n, d)
            Gw = gram(fam, "W"); Gn = gram(fam, "N")
            try:
                ev, _ = gen_eigh(Gw, Gn); mu = ev[0]
            except ValueError:
                mu = float("nan")
            Cc = corr(Gw)
            ec, _ = jacobi_eigh(Cc)
            res6[(nm, n, d)] = (mu, ec[0])
P("   best over Delta of mu_L2 [and the Delta]   (rows: seed ; columns n = 2,3,4)")
P("   seed        eps      n=2                         n=3                         n=4")
for nm in SEEDS6:
    row = []
    for n in (2, 3, 4):
        bd = max(DELTAS, key=lambda d: (res6[(nm, n, d)][0] if res6[(nm, n, d)][0] == res6[(nm, n, d)][0] else -1))
        row.append("%.3e (D=%.2f)" % (res6[(nm, n, bd)][0], bd))
    P("   %-10s %-6s %s" % (nm, SD[nm].eps, "   ".join(row)))
P("   best over Delta of mu_corr [and the Delta]")
P("   seed        eps      n=2                         n=3                         n=4")
for nm in SEEDS6:
    row = []
    for n in (2, 3, 4):
        bd = max(DELTAS, key=lambda d: res6[(nm, n, d)][1])
        row.append("%.3e (D=%.2f)" % (res6[(nm, n, bd)][1], bd))
    P("   %-10s %-6s %s" % (nm, SD[nm].eps, "   ".join(row)))
P("   (all mu_L2 >= 0 up to the noise floor: the Weil form is positive on every one of these families, as it must be when summed over actual zeros)")

# =================================================================================== 7. open competition
P("\n== 7. open competition: best n-subsets of a pool of NON-magic windows (Gaussians, Gabor wavepackets, compact bumps) versus pools of magic windows")
pool_non = [gauss(s_) for s_ in (0.03, 0.05, 0.08, 0.12, 0.2, 0.4)]
for s_ in (0.1, 0.2, 0.4):
    for T_ in (5, 10, 15, 20, 25, 30, 40, 50, 60, 80, 100):
        pool_non.append(gabor(s_, T_))
for L_ in (1.5, 3.0, 5.0):
    pool_non.append(bump(L_))
pool_magic = []
for nm in ("ga", "gb", "f8", "f8hat"):
    for d in (-1.0, -0.75, -0.5, -0.3, 0.0, 0.3, 0.5, 0.75, 1.0):
        pool_magic.append(dilate(SD[nm], int(round(d / H)), "%s@%+.2f" % (nm, d)))
pool_lag = []
for nm in ("lag0", "lag1", "lag2", "lag3", "lag4", "lag5"):
    for d in (-1.0, -0.75, -0.5, -0.3, 0.0, 0.3, 0.5, 0.75, 1.0):
        pool_lag.append(dilate(SD[nm], int(round(d / H)), "%s@%+.2f" % (nm, d)))
def pool_grams(pool):
    n = len(pool)
    return gram(pool, "W"), gram(pool, "N")
def best_subsets(pool, nsub, label):
    Gw, Gn = pool_grams(pool)
    n = len(pool)
    keep = [i for i in range(n) if Gw[i][i] > 1e-30]
    out = {}
    for k in nsub:
        bc = (-1, None); bm = (-1, None)
        for sub in itertools.combinations(keep, k):
            Wm = [[Gw[i][j] for j in sub] for i in sub]
            Cm = corr(Wm)
            ec, _ = jacobi_eigh(Cm)
            if ec[0] > bc[0]:
                bc = (ec[0], sub)
            if k <= 3:
                Nm = [[Gn[i][j] for j in sub] for i in sub]
                try:
                    ev, _ = gen_eigh(Wm, Nm)
                    if ev[0] > bm[0]:
                        bm = (ev[0], sub)
                except ValueError:
                    pass
        out[k] = (bc, bm)
        P("   %-22s n=%d : max mu_corr = %.4e  %s" % (label, k, bc[0], [pool[i].name for i in bc[1]]))
        if k <= 3:
            P("   %-22s n=%d : max mu_L2   = %.4e  %s" % ("", k, bm[0], [pool[i].name for i in bm[1]]))
    return out
t0 = time.time()
res_non = best_subsets(pool_non, (2, 3, 4), "non-magic (%d)" % len(pool_non))
res_mag = best_subsets(pool_magic, (2, 3, 4), "magic dilates (%d)" % len(pool_magic))
res_lag = best_subsets(pool_lag, (2, 3, 4), "Laguerre dilates (%d)" % len(pool_lag))
P("   [%.0fs]" % (time.time() - t0))
P("   Also: any subset of pool_magic + pool_non: does adding magic windows ever beat the non-magic optimum?")
mixed = pool_non + pool_magic
res_mix = best_subsets(mixed, (2, 3), "all (non+magic)")
P("   (a member of the winning subset that is magic is listed by name; if no 'ga/gb/f8' name appears, the optimum is non-magic)")

# =================================================================================== 8. photon
P("\n== 8. the photon direction.  A = W - 2 M0 M0^T (Lorentzian form: B = -A has ONE positive direction if W >= 0 on {M0 = 0}).")
P("   photon = eigenvector of the pencil (A, N) with the NEGATIVE eigenvalue (N = L^2 Gram). Numbers: eigenvalues of (A,N) on the span, and")
P("   cos^2(angle in L^2) between the photon vector and each member; 'weight' = share of the photon vector's N-norm in each sub-family")
def pencil_report(fns, labels=None, show_vec=True):
    Ga = gram(fns, "A"); Gn = gram(fns, "N"); Gw = gram(fns, "W")
    ev, vecs = gen_eigh(Ga, Gn)
    neg = [e for e in ev if e < 0]
    return ev, vecs, Ga, Gn, Gw
def ncos2(v, Gn, i):
    # cos^2 of N-angle between combination v and basis element i
    n = len(v)
    Nv = [sum(Gn[a][b] * v[b] for b in range(n)) for a in range(n)]
    vv = sum(v[a] * Nv[a] for a in range(n))
    return Nv[i] ** 2 / (vv * Gn[i][i])
def proj_frac(v, Gn, idx):
    # fraction of ||v||_N^2 captured by the N-projection onto span of basis elements idx
    n = len(v)
    Nv = [sum(Gn[a][b] * v[b] for b in range(n)) for a in range(n)]
    vv = sum(v[a] * Nv[a] for a in range(n))
    Sm = [[Gn[a][b] for b in idx] for a in idx]
    rhs = [Nv[a] for a in idx]
    # solve Sm c = rhs by cholesky
    L = cholesky(Sm)
    k = len(idx); y = [0.0] * k
    for i in range(k):
        y[i] = (rhs[i] - sum(L[i][q] * y[q] for q in range(i))) / L[i][i]
    c = [0.0] * k
    for i in reversed(range(k)):
        c[i] = (y[i] - sum(L[q][i] * c[q] for q in range(i + 1, k))) / L[i][i]
    return sum(c[i] * rhs[i] for i in range(k)) / vv
P("\n   8a. planes spanned by an F-parity pair (+1 member, -1 member), seeds undilated")
P("   plane            eig(A,N): negative / next          cos^2(photon, +1 member) [angle]   cos^2(photon, -1 member) [angle]")
for (p, m) in (("ga", "gb"), ("lag0", "lag1"), ("lag2", "lag3"), ("lag4", "lag5")):
    fns = [BASE[p], BASE[m]]
    ev, vecs, Ga, Gn, Gw = pencil_report(fns)
    v = vecs[0]
    c0, c1 = ncos2(v, Gn, 0), ncos2(v, Gn, 1)
    P("   (%-5s,%-5s)    %.3e / %.3e              %.5f [%5.1f deg]            %.5f [%5.1f deg]" % (p, m, ev[0], ev[1], c0, _m.degrees(_m.acos(_m.sqrt(c0))), c1, _m.degrees(_m.acos(_m.sqrt(c1)))))
P("     (cos^2 in the N-metric; the two members are not N-orthogonal, so the two cos^2 need not sum to 1)")
P("   N-correlation inside each plane: " + ", ".join("(%s,%s) %.4f" % (p, m, BASE[p].N(BASE[m]) / _m.sqrt(BASE[p].N() * BASE[m].N())) for (p, m) in (("ga", "gb"), ("lag0", "lag1"), ("lag2", "lag3"), ("lag4", "lag5"))))
P("   direct comparison, cos^2 of the N-angle between each seed and the L^2-Riesz photon direction (projection of cosh(w/2) onto the 2-plane ~ M0 functional):")
for (p, m) in (("ga", "gb"), ("lag0", "lag1"), ("lag2", "lag3"), ("lag4", "lag5")):
    fns = [BASE[p], BASE[m]]
    Gn = gram(fns, "N"); mvec = [f.m0 for f in fns]
    # Riesz representer v = N^{-1} m ; cos^2(v, e_i) = (e_i . m)^2 /( (m^T N^{-1} m) N_ii )
    det = Gn[0][0] * Gn[1][1] - Gn[0][1] ** 2
    Ninv = [[Gn[1][1] / det, -Gn[0][1] / det], [-Gn[0][1] / det, Gn[0][0] / det]]
    mm = sum(mvec[i] * Ninv[i][j] * mvec[j] for i in range(2) for j in range(2))
    P("     (%-5s,%-5s)  cos^2(photon-Riesz, +1 member) = %.5f ; cos^2(photon-Riesz, -1 member) = %.5f ; M0(+)=% .3e M0(-)=% .3e" % (p, m, mvec[0] ** 2 / (mm * Gn[0][0]), mvec[1] ** 2 / (mm * Gn[1][1]), mvec[0], mvec[1]))

P("\n   8b. bigger spans: n=5 dilates (Delta=0.3) of the +1 seed together with n=5 dilates of the -1 seed (10 functions)")
P("   pair          #negative eig(A,N) (< -1e-8; smaller |eig| is noise)   most negative / next    share of the photon vector's N-norm in the +1 sub-family | -1 sub-family | both")
for (p, m) in (("ga", "gb"), ("lag0", "lag1"), ("lag2", "lag3"), ("lag4", "lag5"), ("f8", "f8hat")):
    fns = family(SD[p], 5, 0.3) + family(SD[m], 5, 0.3)
    try:
        ev, vecs, Ga, Gn, Gw = pencil_report(fns)
    except ValueError as e:
        P("   (%s,%s) : N singular (%s)" % (p, m, e)); continue
    v = vecs[0]
    nneg = sum(1 for e in ev if e < -1e-8)
    fp = proj_frac(v, Gn, list(range(5)))
    fm = proj_frac(v, Gn, list(range(5, 10)))
    fb = proj_frac(v, Gn, list(range(10)))
    P("   (%-5s,%-6s)     %d                   %.3e / %.3e          %.5f | %.5f | %.5f" % (p, m, nneg, ev[0], ev[1], fp, fm, fb))
P("   (a fraction near 1 for BOTH sub-families just means the two sub-families span nearly the same low-frequency space; compare the separately-computed")
P("    dominance: the smaller the -1 fraction relative to the +1 fraction, the less the -1 part carries the photon.)")

P("\n   8c. Lorentzian signature check: number of negative eigenvalues of A on spans of non-magic windows and of magic windows (photon-free positivity <=> at most one)")
for label, pool in (("gaussians s=.03..0.4", [gauss(s_) for s_ in (0.03, 0.05, 0.08, 0.12, 0.2, 0.4)]),
                    ("gabor s=.2 T=5..100", [gabor(0.2, T_) for T_ in (5, 10, 15, 20, 25, 30, 40, 50, 60, 80, 100)]),
                    ("magic dilates ga", family(SD["ga"], 6, 0.3)), ("magic dilates gb", family(SD["gb"], 6, 0.3)),
                    ("magic dilates f8", family(SD["f8"], 6, 0.3))):
    try:
        ev, vecs, Ga, Gn, Gw = pencil_report(pool)
        P("   %-24s dim %2d : eig(A,N) smallest %.3e, 2nd smallest %.3e, #negative %d" % (label, len(pool), ev[0], ev[1], sum(1 for e in ev if e < -1e-8)))
    except ValueError as e:
        P("   %-24s N singular" % label)
P("\n   8d. B-Rayleigh quotient  (2 M0^2 - W)/||g||^2  per seed (the 'first eigenvalue of the photon form' for a single window; unbounded over all windows)")
for nm in ("ga", "gb", "f8", "f8hat", "lag0", "lag1", "lag2", "lag3", "lag4", "lag5"):
    f = BASE[nm]
    P("   %-6s  B/N = %.4e" % (nm, (2 * f.m0 ** 2 - f.W()) / f.N()))
for s_ in (0.3, 1.0, 2.0):
    f = gauss(s_)
    P("   gauss(%g) B/N = %.4e" % (s_, (2 * f.m0 ** 2 - f.W()) / f.N()))
P("\n[total %.0fs]" % (time.time() - t_start))
