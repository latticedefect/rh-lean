# dr_forms_lv.py (exp_positive: dr_forms_i5.py for any level with rows_<p>.npz built here; N1 = first nonzero D; dr_forms_frac.py of exp_link5 + env P_I5=1 keeps only the I5 dual terms) -- the eta level's own window form Q_level and R_level = Q_level - Q_eta (proposal.md).
# Run: sage -python dr_forms.py p MFINE_LOG2 [PREC] [MLEVELS]   -> forms_<p>_<MF>.json (matrices as decimal strings)
# All arithmetic: MPFR/arb (PREC bits) for samples, kernels, log series; exact integers (FLINT fmpz_poly) for the
# correlations A_kl(t_j) = Delta sum_i g_k(w_i) g_l(w_i + t_j) and the dot products.
import sys, os, json, time, math
from sage.all import (RealField, ComplexBallField, PolynomialRing, ZZ, QQ, vector, Integer, ComplexField)
import numpy as np

T0 = time.time()
def log(*a):
    print("[%7.1fs]" % (time.time() - T0), *a, flush=True)

p = int(sys.argv[1]); MF2 = int(sys.argv[2]); PREC = int(sys.argv[3]) if len(sys.argv) > 3 else 320
MLEVELS = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else [MF2 - 2, MF2 - 1, MF2]
RF = RealField(PREC); CF = ComplexField(PREC); CB = ComplexBallField(PREC)
NPROWS = "/Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_%d.npz" % p
INTAKE = "/Users/tomblackburn/Developer/rh-lean/intake/raw/research/sage_2026-10-24"
FIXCELL = {5003: 0, 20021: 2, 50021: 2}
if p in FIXCELL:
    Z = np.load(NPROWS)
    N = int(Z["window"]); NMAX = int(Z["NMAX"])
    Sarr = Z["G"][1][1].real.copy(); Darr = Z["D_f%d_r1" % FIXCELL[p]].real.copy()
else:   # exp_positive: rows built by pB_rows.sage (CM Hom-lattice thetas, gated)
    Z = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), "rows_%d.npz" % p))
    N = p // 108; NMAX = int(Z["NMAX"]); Sarr = Z["S"].copy(); Darr = Z["D"].copy()
Sarr[0] = 0; Darr[0] = 0
I5ONLY = os.environ.get('P_I5', '0') == '1'   # exp_positive patch: keep only the I5 terms D(n), 108 n < 2 p (ideal counts)
if I5ONLY:
    kill = np.array([108 * n >= 2 * p for n in range(len(Darr))]); Darr[kill] = 0
N0 = int(np.nonzero(Darr)[0][0])
N0_first_nonzero = N0
FRAC = RF(os.environ.get('L5FRAC', '1'))
L = RF(N).log() * FRAC; L2 = L / 2; DELTA = min(L / 4, RF(1) / 4); PI = RF.pi()   # exp_link5 patch: window 2a = FRAC*log N
MF = 2 ** MF2; DX = L / MF
log("p=%d N=%d N0=%d NMAX=%d L=%s MF=2^%d Delta=%.3e PREC=%d" % (p, N, N0, NMAX, str(L)[:12], MF2, float(DX), PREC))

# ---------------------------------------------------------------- bases
def Sx(x):
    if x <= 0: return RF(0)
    if x >= 1: return RF(1)
    a = (-1 / x).exp(); b = (-1 / (1 - x)).exp()
    return a / (a + b)

def beta(w):
    return Sx((L2 - abs(w)) / DELTA)

OM = 2 * PI / L; TC = RF(0.9) * PI / L
SIGS = [L / 4, L / 8, L / 16]
NAMES = ['cos%d' % k for k in range(16)] + ['R=cosh(w/2)b', 'Q=cos(tc w)b', 'S=w sinh(w/2)b', 'Gauss L/4', 'Gauss L/8', 'Gauss L/16']
NB = len(NAMES)  # 22: 0..15 cosine span, 16..21 thesis span
SPANS = {'cosine': list(range(16)), 'thesis': list(range(16, 22))}

def gvals(w):
    """all 22 basis functions at w (RF)."""
    b = beta(w)
    if b == 0: return [RF(0)] * NB
    c1 = (OM * w).cos(); cs = [RF(1), c1]
    for k in range(2, 16): cs.append(2 * c1 * cs[-1] - cs[-2])
    e = (w / 2).exp(); ei = 1 / e
    out = [c * b for c in cs]
    out += [(e + ei) / 2 * b, (TC * w).cos() * b, w * (e - ei) / 2 * b]
    out += [(-(w * w) / (2 * s * s)).exp() * b for s in SIGS]
    return out

def sample(M):
    """G[k][i] = g_k(w_i), w_i = -L/2 + i L/M, i = 0..M (even functions: mirror)."""
    dx = L / M
    G = [[None] * (M + 1) for _ in range(NB)]
    for i in range(M // 2 + 1):
        v = gvals(-L2 + i * dx)
        for k in range(NB):
            G[k][i] = v[k]; G[k][M - i] = v[k]
    return G

BG = int(sys.argv[5]) if len(sys.argv) > 5 else 170  # fixed-point bits for samples
def to_int(x, B):
    return (x * RF(2) ** B).round()

# ---------------------------------------------------------------- Lambda_eta (exact, Euler product; mp_window 'eta')
def lam_eta(nmax):
    sieve = [True] * (nmax + 1); sieve[0] = sieve[1] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, nmax + 1, i): sieve[j] = False
    le = {}
    for q in range(2, nmax + 1):
        if not sieve[q]: continue
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= nmax:
            if q in (2, 3): te = 0
            elif q % 3 == 2: te = 2 if k % 2 == 0 else 0
            elif cube: te = 2
            else: te = 2 if k % 3 == 0 else -1
            if te: le[n] = (te, q)
            k += 1; n *= q
    return le

# float check against the level's own c_S = (S log) * S^-1 (le_common.logderiv_coeffs)
def logderiv_coeffs(a, M):
    c = np.zeros(M + 1); acc = np.zeros(M + 1); lg = np.log(np.maximum(np.arange(M + 1), 1))
    for n in range(1, M + 1):
        c[n] = (a[n] * lg[n] - acc[n]) / a[1]
        if c[n] != 0.0 and 2 * n <= M:
            k = M // n; acc[2 * n::n][:k - 1] += c[n] * a[2:k + 1]
    return c
LE = lam_eta(N - 1)
cS = logderiv_coeffs(Sarr, N - 1)
dev = max(abs(cS[n] - (LE[n][0] * math.log(LE[n][1]) if n in LE else 0.0)) for n in range(1, N))
log("Lambda_eta (Euler product) vs c_S of the level on n < N: max |diff| = %.2e; %d nonzero terms" % (dev, len(LE)))

out = dict(p=p, N=N, N0=N0, L=str(L), MF2=MF2, PREC=PREC, names=NAMES, spans=SPANS, mlevels=MLEVELS)

# ---------------------------------------------------------------- (ii) the dual log-derivative coefficients
nz = [int(n) for n in np.nonzero(Darr)[0] if n > N0]   # n = N0 is the constant term 1 (set below); BUGFIX 2026-10-25: was n >= N0 (constant term 2)
DN0 = QQ(int(round(Darr[N0] * 2))) / 2
rn = {n: (QQ(int(round(Darr[n] * 2))) / 2) / DN0 for n in nz}
assert N0 not in rn
assert all(abs(float(rn[n]) - Darr[n] / Darr[N0]) == 0 for n in nz[:1000])
lnN0 = RF(N0).log()
lam_n = {n: RF(n).log() - lnN0 for n in nz}
nmiss = sum(1 for n in range(NMAX + 1, N0 * N))
log("dual: %d nonzero D(n), n in [N0, NMAX]; frequencies < L need n < N0*N = %d (NMAX = %d; %d n beyond NMAX, all with L - lambda < %.4f)"
    % (len(nz), N0 * N, NMAX, nmiss, float(L - (RF(NMAX).log() - lnN0)) if nmiss else 0.0))

def ctilde_level(m):
    """CIC-binned R on lambda_j = j L/2^m, j < 2^m; log series in arb; returns c_j = j Dl ell_j e^{-3 j Dl/2} (RF list)."""
    M = 2 ** m; dl = L / M
    r = [RF(0)] * M; r[0] = RF(1)
    for n in nz:
        x = lam_n[n] / dl
        if x >= M: continue
        j = int(x.floor()); th = x - j
        r[j] += RF(rn[n]) * (1 - th)
        if j + 1 < M: r[j + 1] += RF(rn[n]) * th
    P = PolynomialRing(CB, 'z')
    t = time.time()
    f = P([CB(v) for v in r])
    ell = f._log_series(M)
    tl = time.time() - t
    c = []; maxrel = RF(0); maxabs = RF(0)
    for j in range(M):
        e = ell[j].real()
        mid = e.mid(); rad = RF(e.rad())
        if mid != 0: maxrel = max(maxrel, rad / abs(mid))
        maxabs = max(maxabs, abs(mid) * (RF(j) * dl * RF(1.5)).exp() ** 0 )
        c.append(RF(j) * dl * mid * (-RF(1.5) * j * dl).exp())
    # first-order check: ctilde(lambda) = lambda r_n for lambda < 2 log((N0+1)/N0) (unbinned value; binned reproduces it
    # as a split between two bins: compare the binned first moment)
    return c, dict(m=m, time_log=tl, max_rel_radius=float(maxrel),
                   max_abs_ell=float(max(abs(ell[j].real().mid()) for j in range(M))),
                   growth=[(float(j * dl), float(abs(ell[j].real().mid()))) for j in range(0, M, M // 32)])

CT = {}
for m in MLEVELS:
    c, info = ctilde_level(m)
    CT[m] = c
    log("log series 2^%d: %.1fs, max rel ball radius %.2e, max|ell| %.3e" % (m, info['time_log'], info['max_rel_radius'], info['max_abs_ell']))
    log("   |ell_j| at lambda = " + " ".join("%.2f:%.2e" % g for g in info['growth'][::4]))
    out.setdefault('ctilde_info', []).append(info)

if len(sys.argv) > 6 and sys.argv[6] == 'probe':
    log('probe only: stop'); sys.exit(0)
# ---------------------------------------------------------------- fine grid samples and kernels
G = sample(MF)
log("sampled 22 functions on 2^%d + 1 points" % MF2)
GI = [[to_int(x, BG) for x in G[k]] for k in range(NB)]
Rz = PolynomialRing(ZZ, 'z')
PG = [Rz(GI[k]) for k in range(NB)]
PGrev = [Rz(GI[k][::-1]) for k in range(NB)]

BK = BG + 30
kern = {}   # name -> (vector over j = 0..MF of integer kernel, scale)
# comb_D^rem levels
for m in MLEVELS:
    s = MF // 2 ** m; v = [Integer(0)] * (MF + 1)
    for j in range(1, 2 ** m): v[j * s] = to_int(CT[m][j], BK)
    kern['combD_%d' % m] = vector(ZZ, v)
# Romberg strides for Gamma_corr and arch_108 (trapezoid on [0, L] at spacing s*DX)
STRIDES = [2 ** e for e in range(MF2 - 11, MF2 - 17, -1) if e >= 0]   # coarsest 2^11 points ... finest 2^16
STRIDES = sorted(set(STRIDES), reverse=True)
tj = [i * DX for i in range(MF + 1)]
for s in STRIDES:
    vg = [Integer(0)] * (MF + 1); va = [Integer(0)] * (MF + 1)
    for j in range(0, MF + 1, s):
        wgt = RF(1) / 2 if (j == 0 or j == MF) else RF(1)
        vg[j] = to_int(wgt * (-tj[j] / 2).exp(), BK)
        if 0 < j < MF:
            K = (-tj[j] / 2).exp() / (1 - (-tj[j]).exp())
            va[j] = to_int(K, BK)
    kern['gam_%d' % s] = vector(ZZ, vg); kern['archK_%d' % s] = vector(ZZ, va)
archsc = {}
for s in STRIDES:
    h = s * DX; tot = RF(0)
    for j in range(s, MF, s): tot += (-tj[j] / 2).exp() / (1 - (-tj[j]).exp())
    tot += (-L / 2).exp() / (1 - (-L).exp()) / 2
    archsc[s] = h * tot
log("kernels built: %s" % sorted(kern))

# ---------------------------------------------------------------- per pair: A_kl(t_j), dots
pairs = [(k, l) for sp in SPANS.values() for a, k in enumerate(sp) for l in sp[a:]]
SC = RF(2) ** (2 * BG); SCK = RF(2) ** BK
res = {}
for (k, l) in pairs:
    pr = PG[k] * PGrev[l]
    co = pr.list()
    co = co + [Integer(0)] * (2 * MF + 1 - len(co))
    Aint = vector(ZZ, co[MF::-1])          # Aint[j] = sum_i G_k(i) G_l(i+j), j = 0..MF
    A0 = RF(Aint[0]) * DX / SC
    d = {'A0': A0}
    for nm, v in kern.items():
        d[nm] = RF(Aint.dot_product(v)) * DX / (SC * SCK)
    # Romberg
    gam = []; arch = []
    for s in STRIDES:
        h = s * DX
        gam.append(h * d['gam_%d' % s])
        arch.append(A0 * archsc[s] - h * d['archK_%d' % s])
    def romberg(T):
        Rt = [T[:]]
        for kk in range(1, len(T)):
            prev = Rt[-1]; Rt.append([prev[i + 1] + (prev[i + 1] - prev[i]) / (4 ** kk - 1) for i in range(len(prev) - 1)])
        return Rt[-1][0], abs(Rt[-1][0] - Rt[-2][-1])
    d['Gamma'], d['Gamma_err'] = romberg(gam)
    d['I108'], d['I108_err'] = romberg(arch)
    res[(k, l)] = d
log("pair correlations done (%d pairs)" % len(pairs))

# ---------------------------------------------------------------- M0, comb_eta (off-grid), zero side (coarse grid)
def coarse(MC):
    Gc = sample(MC); dx = L / MC
    wc = [-L2 + i * dx for i in range(MC + 1)]
    M0 = [dx * sum(Gc[k][i] * (wc[i] / 2).cosh() for i in range(MC + 1)) for k in range(NB)]
    comb = {kl: RF(0) for kl in pairs}
    for n, (te, q) in sorted(LE.items()):
        t = RF(n).log()
        wt = te * RF(q).log() / RF(n).sqrt()
        Gs = [None] * (MC + 1)
        for i in range(MC + 1):
            Gs[i] = gvals(wc[i] + t) if wc[i] + t < L2 else None
        for (k, l) in pairs:
            acc = RF(0)
            for i in range(MC + 1):
                if Gs[i] is None: break
                acc += Gc[k][i] * Gs[i][l]
            comb[(k, l)] += wt * dx * acc
    return Gc, wc, M0, comb

def ghat(Gc, wc, gam):
    """ghat_k(gamma) = int g_k(w) e^{i gamma w} dw, trapezoid on the coarse grid (CF)."""
    dx = wc[1] - wc[0]
    e0 = (CF(0, 1) * gam * wc[0]).exp(); st = (CF(0, 1) * gam * dx).exp()
    acc = [CF(0)] * NB; e = e0
    for i in range(len(wc)):
        for k in range(NB):
            if Gc[k][i] != 0: acc[k] += Gc[k][i] * e
        e *= st
    return [dx * a for a in acc]

MCS = [12, 13] if MF2 >= 14 else [MF2 - 2, MF2 - 1]
coarse_res = {}
for mc in MCS:
    coarse_res[mc] = coarse(2 ** mc)
    log("coarse grid 2^%d: M0 and comb_eta done" % mc)
Gc, wc, M0, comb = coarse_res[MCS[-1]]
_, _, M0b, combb = coarse_res[MCS[0]]
out['comb_eta_grid_dev'] = float(max(abs(comb[kl] - combb[kl]) for kl in pairs))
out['M0_grid_dev'] = float(max(abs(M0[k] - M0b[k]) for k in range(NB)))
log("grid check 2^%d vs 2^%d: comb_eta max dev %.2e, M0 max dev %.2e" % (MCS[0], MCS[1], out['comb_eta_grid_dev'], out['M0_grid_dev']))

def zeros_level():
    if p not in FIXCELL: return [], []
    Zs = json.load(open(os.path.join(INTAKE, "forward_zeros", "zeros_%d.json" % p)))
    strip = [(z["re"], z["im"], z["mult"]) for z in Zs["eta"]["zeros"]]
    far = [(z["s_re"], abs(z["s_im"]), z["mult"]) for z in json.load(open(os.path.join(INTAKE, "level_explicit", "dual_%d.json" % p)))["far_zeros"] if z["src"] == "dirichlet"]
    return strip, far
strip, far = zeros_level()
Leta = json.load(open(os.path.join(INTAKE, "joint_weil", "lfun_zeros.json")))["zeros"]["L_eta"]

def zero_matrix(zs):
    """sum over zeros (upper half plane, with conjugates) of 2 Re ghat_k ghat_l (gamma), gamma = -i(rho - 1/2)."""
    Mx = {kl: RF(0) for kl in pairs}; vs = []
    for (b, g, mult) in zs:
        rho = CF(b, g); gam = -CF(0, 1) * (rho - RF(1) / 2)
        v = ghat(Gc, wc, gam); vs.append((b, g, v))
        for (k, l) in pairs: Mx[(k, l)] += 2 * mult * (v[k] * v[l]).real()
    return Mx, vs
Zstrip, vstrip = zero_matrix(strip)
Zfar, vfar = zero_matrix(far)
Zeta, _ = zero_matrix([(0.5, g, 1) for g in Leta])
log("zero sides: %d strip zeros, %d far zeros, %d L(eta) zeros" % (len(strip), len(far), len(Leta)))

# truncation profile: max over each span of |ghat(T + i y)|^2 / ||g||^2 is computed in the analysis from ghat vectors
prof = []
for y in (0.0, 0.5, 2.0, 4.0, 6.0, 8.0, 9.0, 10.0):
    for T in (20, 40, 60, 80, 100, 150, 200, 300, 400, 600, 800, 1000, 1500, 2000, 3000):
        prof.append((T, y, ghat(Gc, wc, CF(T, y))))
log("truncation profile done")

# ---------------------------------------------------------------- write
def S_(x): return str(x)
c108 = (RF(108) / (4 * PI ** 2)).log() + 2 * RF(0.5).psi() if hasattr(RF(0.5), 'psi') else None
import mpmath as mpm
mpm.mp.dps = int(PREC * 0.3)
c108 = RF(str(mpm.log(mpm.mpf(108) / (4 * mpm.pi ** 2)) + 2 * mpm.digamma(mpm.mpf(1) / 2)))
tail108 = RF(str(mpm.nsum(lambda kk: mpm.exp(-(mpm.mpf(1) / 2 + kk) * mpm.mpf(str(L))) / (mpm.mpf(1) / 2 + kk), [0, mpm.inf])))
mats = {}
for (k, l), d in res.items():
    A0 = d['A0']
    arch108 = A0 * (c108 + 2 * tail108) + 2 * d['I108']
    e = dict(A0=S_(A0), Gamma=S_(d['Gamma']), Gamma_err=S_(d['Gamma_err']), I108_err=S_(d['I108_err']),
             arch108=S_(arch108), comb_eta1=S_(comb[(k, l)]), Zstrip=S_(Zstrip[(k, l)]), Zfar=S_(Zfar[(k, l)]), Zeta=S_(Zeta[(k, l)]))
    for m in MLEVELS: e['combD_%d' % m] = S_(d['combD_%d' % m])
    mats["%d,%d" % (k, l)] = e
out['mats'] = mats
out['M0'] = [S_(x) for x in M0]
out['log_p_108N0'] = S_((RF(p) / (108 * N0)).log())
out['strip'] = strip; out['far'] = far
out['vfar'] = [[b, g, [[S_(x.real()), S_(x.imag())] for x in v]] for (b, g, v) in vfar]
out['vstrip'] = [[b, g, [[S_(x.real()), S_(x.imag())] for x in v]] for (b, g, v) in vstrip]
out['profile'] = [[T, y, [[S_(x.real()), S_(x.imag())] for x in v]] for (T, y, v) in prof]
out['strides'] = STRIDES
out['runtime_s'] = time.time() - T0
fn = os.path.join(os.path.dirname(os.path.abspath(__file__)), "forms%s_%d_%d_frac%s.json" % ("_i5" if I5ONLY else "", p, MF2, os.environ.get('L5FRAC', '1')))
json.dump(out, open(fn, "w"))
log("wrote %s" % fn)
