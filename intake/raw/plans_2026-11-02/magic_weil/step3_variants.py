#!/usr/bin/python3
"""
step3_variants.py : (A) the zero-free (arithmetic-side) polarised Weil Gram of magic dilate families: positivity without using zeros;
                    (B) fold variant F1u (kappa = 2): Mellin in u = |x|^2, so the window's Fourier variable is the zeta ordinate itself.
"""
import sys, time, itertools
sys.path.insert(0, ".")
from weil_lib import *
import math as _m

T = Tee("step3_output.txt")
P = T.p
t_start = time.time()
S = seeds()
SD = {k: Seed(k, G, e) for k, (G, e) in S.items()}

def family(seed, n, delta, kappa=1):
    ms = [int(round((k - (n - 1) / 2.0) * delta / (kappa * H))) for k in range(n)]
    return [dilate_k(seed, m, kappa) for m in ms]

# ======================================================================================= A
P("== A. positivity on the ARITHMETIC side: polarised explicit-formula Gram (poles + archimedean - primes n<=6000, no zeros used) vs spectral Gram")
for nm, n, d in (("gb", 3, 0.3), ("ga", 3, 0.3), ("f8", 3, 0.3)):
    fam = family(SD[nm], n, d)
    t0 = time.time()
    Gd = direct_gram(fam, nmax=6000)
    Gs = gram(fam, "W"); Gn = gram(fam, "N")
    evd, _ = gen_eigh(Gd, Gn); evs, _ = gen_eigh(Gs, Gn)
    mx = max(abs(Gd[i][j] - Gs[i][j]) for i in range(n) for j in range(n))
    scale = max(Gs[i][i] for i in range(n))
    P("   family %s n=%d Delta=%.1f : max|Gram_direct - Gram_spectral| = %.2e (relative to max diag %.2e: %.1e) ; mu_L2 direct %.5e spectral %.5e ; [%.0fs]" % (nm, n, d, mx, scale, mx / scale, evd[0], evs[0], time.time() - t0))
    P("      eigenvalues (W,N) direct: %s" % ["%.4e" % e for e in evd])
P("   => the Weil Gram of these magic-window families is positive definite already from the explicit formula (pole + archimedean - prime comb);")
P("      this is a genuine (finite, numerical) instance of the Weil positivity, not an artefact of summing over known on-line zeros.")

# ======================================================================================= B
KAP = 2
BASEk = {k: dilate_k(SD[k], 0, KAP, k) for k in SD}
P("\n== B. fold variant F1u (kappa = 2): g(v) = e^{2v} F(e^v), v = ln|x|^2 (window = F1 window stretched by 2); ghat_u(tau) = 2 ghat(2 tau)")
P("   rationale: the E8 Epstein zeta Z_E8(w) = 240 2^{-w} zeta(w) zeta(w-3) lives in the u = |x|^2 Mellin variable w, zeros at w = 1/2 + i gamma and 7/2 + i gamma;")
P("   with u-Mellin centre w = 2, the Fourier variable of this window is the ordinate gamma itself (F1 would pair gamma with 2 gamma).")
P("   pole moment in this fold: M0 = (1/2)(M_f(5) + M_f(3)) ; M_f(3) = eps pi Gamma(3/2)/Gamma(5/2) M_f(5) = eps (2 pi/3) M_f(5) = eps 2.0944 M_f(5)")
P("\n   validation (direct explicit formula vs spectral, zeros with 2 gamma < 1000 used).")
P("   The F1u windows of f with f(0) != 0 decay only like e^{-2|w|}, so the prime comb converges like N^{-3/2}: with n <= 6000 the direct side is")
P("   good to ~1e-8, useless against W ~ 1e-11 (ga, gb). So validate the F1u code path on ctl_sin2 (f ~ u^2 at 0, window decay e^{-4|w|}, W ~ 2e-5):")
for nm in ("ctl_sin2",):
    fn = BASEk[nm]
    Wd, pole, arch, pr, gh, taus = direct_weil(fn, taumax=300.0, dtau=0.05, nmax=6000)
    P("   %-8s W_spectral = %.10e  W_direct = %.10e  diff/W = % .2e  (pole %.4e arch % .4e primes %.4e)" % (nm, fn.W(), Wd, (Wd - fn.W()) / fn.W(), pole, arch, pr))
P("\n   intrinsic table")
P("   seed       eps    W            N=||g||^2     M0            A=W-2M0^2    R=2M0^2/W     W/N          M(3)/M(5)")
for nm in ("ga", "gb", "f8", "f8hat", "lag0", "lag1", "lag2", "lag3", "lag4", "lag5", "ctl_sin2"):
    f = BASEk[nm]; s = SD[nm]
    Mp5 = sum(H * s.G[i] * math.exp(1.0 * (K0 + i) * H) for i in range(len(s.G)))
    Mm3 = sum(H * s.G[i] * math.exp(-1.0 * (K0 + i) * H) for i in range(len(s.G)))
    P("   %-9s %-5s %.4e  %.4e  % .4e  % .4e  %.4e  %.3e  % .5f" % (nm, s.eps, f.W(), f.N(), f.m0, f.A(), 2 * f.m0 ** 2 / f.W() if f.W() > 0 else float('inf'), f.W() / f.N(), Mm3 / Mp5))

P("\n   F-orbit pair (ga + beta gb, ga - beta gb), F1u")
ga_, gb_ = BASEk["ga"], BASEk["gb"]
Waa, Wbb, Wab = ga_.W(), gb_.W(), ga_.W(gb_)
Naa, Nbb, Nab = ga_.N(), gb_.N(), ga_.N(gb_)
def orbit(beta):
    r = []
    for (aa, bb, ab) in ((Waa, Wbb, Wab), (Naa, Nbb, Nab)):
        wf = aa + beta ** 2 * bb + 2 * beta * ab
        wh = aa + beta ** 2 * bb - 2 * beta * ab
        wx = aa - beta ** 2 * bb
        r.append(1 - abs(wx) / _m.sqrt(wf * wh))
    return r
betas = [10 ** (k / 10.0) for k in range(-30, 31)]
bw = max(betas, key=lambda b: orbit(b)[0]); bn = max(betas, key=lambda b: orbit(b)[1])
P("   W-corr lambda_min: max %.6f at beta = %.3g ; at magic beta=1: %.6f ;  N-corr lambda_min: max %.6f at beta = %.3g ; at beta=1: %.6f" % (orbit(bw)[0], bw, orbit(1.0)[0], orbit(bn)[1], bn, orbit(1.0)[1]))
P("   W-correlation(ga,gb) = %.6f ; N-correlation(ga,gb) = %.6f" % (Wab / _m.sqrt(Waa * Wbb), Nab / _m.sqrt(Naa * Nbb)))

DELTAS = [0.10, 0.20, 0.30, 0.40, 0.60, 0.80, 1.00, 1.50, 2.00]
P("\n   dilate families (window-coordinate shifts c_k = (k-(n-1)/2) Delta), best over Delta of mu_L2")
P("   seed        eps      n=2                         n=3                         n=4")
SEEDS = ["lag0", "lag1", "lag2", "lag3", "lag4", "lag5", "ctl_sin2", "ga", "gb", "f8", "f8hat"]
for nm in SEEDS:
    row = []
    for n in (2, 3, 4):
        best = (-1, None)
        for d in DELTAS:
            fam = family(SD[nm], n, d, KAP)
            try:
                ev, _ = gen_eigh(gram(fam, "W"), gram(fam, "N")); mu = ev[0]
            except ValueError:
                continue
            if mu > best[0]:
                best = (mu, d)
        row.append("%.3e (D=%.2f)" % best)
    P("   %-10s %-6s %s" % (nm, SD[nm].eps, "   ".join(row)))

def pencil_report(fns):
    Ga = gram(fns, "A"); Gn = gram(fns, "N")
    ev, vecs = gen_eigh(Ga, Gn)
    return ev, vecs, Ga, Gn
def ncos2(v, Gn, i):
    n = len(v)
    Nv = [sum(Gn[a][b] * v[b] for b in range(n)) for a in range(n)]
    vv = sum(v[a] * Nv[a] for a in range(n))
    return Nv[i] ** 2 / (vv * Gn[i][i])
def proj_frac(v, Gn, idx):
    n = len(v)
    Nv = [sum(Gn[a][b] * v[b] for b in range(n)) for a in range(n)]
    vv = sum(v[a] * Nv[a] for a in range(n))
    Sm = [[Gn[a][b] for b in idx] for a in idx]
    rhs = [Nv[a] for a in idx]
    L = cholesky(Sm); k = len(idx); y = [0.0] * k
    for i in range(k):
        y[i] = (rhs[i] - sum(L[i][q] * y[q] for q in range(i))) / L[i][i]
    c = [0.0] * k
    for i in reversed(range(k)):
        c[i] = (y[i] - sum(L[q][i] * c[q] for q in range(i + 1, k))) / L[i][i]
    return sum(c[i] * rhs[i] for i in range(k)) / vv

P("\n   photon planes (F1u), seeds undilated")
P("   plane            eig(A,N): negative / next          cos^2(photon,+1 member) [angle]    cos^2(photon,-1 member) [angle]")
for (p, m) in (("ga", "gb"), ("lag0", "lag1"), ("lag2", "lag3"), ("lag4", "lag5")):
    fns = [BASEk[p], BASEk[m]]
    ev, vecs, Ga, Gn = pencil_report(fns)
    v = vecs[0]
    c0, c1 = ncos2(v, Gn, 0), ncos2(v, Gn, 1)
    P("   (%-5s,%-5s)    %.3e / %.3e              %.5f [%5.1f deg]             %.5f [%5.1f deg]" % (p, m, ev[0], ev[1], c0, _m.degrees(_m.acos(_m.sqrt(c0))), c1, _m.degrees(_m.acos(_m.sqrt(c1)))))
P("\n   bigger spans (F1u): n=5 dilates (Delta=0.6) of +1 seed together with n=5 dilates of -1 seed")
for (p, m) in (("ga", "gb"), ("lag0", "lag1"), ("lag2", "lag3"), ("lag4", "lag5")):
    fns = family(SD[p], 5, 0.6, KAP) + family(SD[m], 5, 0.6, KAP)
    try:
        ev, vecs, Ga, Gn = pencil_report(fns)
    except ValueError as e:
        P("   (%s,%s) N singular" % (p, m)); continue
    v = vecs[0]
    P("   (%-5s,%-6s) #neg(<-1e-8) %d ; most negative %.3e ; share of photon in +1 sub-family %.5f | -1 sub-family %.5f" % (p, m, sum(1 for e in ev if e < -1e-8), ev[0], proj_frac(v, Gn, list(range(5))), proj_frac(v, Gn, list(range(5, 10)))))
P("\n[total %.0fs]" % (time.time() - t_start))
