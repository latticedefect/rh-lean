"""fp_analyze.py -- exp_fricke_parity analysis for one level.  Usage: sage -python fp_analyze.py p  -> fpa_<p>.json, fpa_<p>.log
Parts: 0 sector algebra; (i)c window comb coefficients per sector; (ii) module and orbit inertias, window inertias;
(iii) rank test, free-coefficient floor, fixed-map recipes (R_l, R_lin, R_lit, R_bil) per Fricke sector x test-function parity,
with controls; (iv) trivial row.  Vectors in M-coordinates y = M(n)P = B(n)P~ ; Eichler <x,y> = x* U^-1 y ; Pen_q = 4q<.,.> - <B_q.,B_q.>."""
import sys, os, json, math, time
import numpy as np
import mpmath as mp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import fp_win
p = int(sys.argv[1])
T0 = time.time()
LOG = open(os.path.join(HERE, 'fpa_%d.log' % p), 'w')
def log(*a):
    s = ' '.join(str(x) for x in a); print(s, flush=True); LOG.write(s + '\n'); LOG.flush()
OM = complex(-0.5, math.sqrt(3) / 2)
Z = np.load(os.path.join(HERE, 'fpb_%d.npz' % p))
H = int(Z['H']); N = int(Z['N']); N0 = int(Z['N0']); K = int(Z['K']); u = Z['u']; CM = [int(x) for x in Z['CM']]
colset = [int(x) for x in Z['colset']]; Wmap = {int(a): int(b) for a, b in Z['Wmap']}
cols = [tuple(c) for c in Z['cols']]; colidx = {c: i for i, c in enumerate(cols)}
B2, B3 = Z['B2'], Z['B3']
SM = {b: Z['SM_%d' % b] for b in colset}; Y = {b: Z['Y_%d' % b] for b in colset}
R = {}
for a in colset:
    for b in colset: R[(a, b)] = Z['R_%d_%d' % (a, b)]
K4 = len(R[(colset[0], colset[0])]) - 1
Ui = 1 / u
out = {'p': p, 'H': H, 'N': N, 'N0': N0, 'K': K}
log('p = %d  H = %d  N = %d  N0 = %d  K = %d  K4 = %d  columns %s  W on columns %s' % (p, H, N, N0, K, K4, colset, Wmap))

# ---------------------------------------------------------------- rows (class-supported vectors on colset)
def vec(coef):     # dict class -> coefficient
    return coef
def Wv(coef):
    return {Wmap[b]: c for b, c in coef.items()}
def add(c1, c2, s=1):
    d = dict(c1)
    for b, c in c2.items(): d[b] = d.get(b, 0) + s * c
    return d
def scale(c1, s): return {b: s * c for b, c in c1.items()}
def row(c1, c2):    # n -> P1* M(n) P2, n = 0..K4
    r = np.zeros(K4 + 1, complex)
    for a, x in c1.items():
        for b, y in c2.items():
            if x != 0 and y != 0: r += np.conj(x) * y * R[(a, b)]
    return r
def ycols(coef, j):     # M(n)P with weight column j (projection) -> H-vector
    v = np.zeros(H, complex)
    for b, c in coef.items():
        if c != 0: v += c * Y[b][:, j]
    return v
def ysmall(coef, n):
    v = np.zeros(H, complex)
    for b, c in coef.items():
        if c != 0: v += c * SM[b][:, n]
    return v
P_eta = {CM[k]: OM ** k for k in range(3)}
P_0 = {CM[k]: 1.0 for k in range(3)}
ctl = [b for b in colset if b not in CM]
a_fix = [b for b in ctl if Wmap[b] == b][0]; bb = [b for b in ctl if Wmap[b] != b]; bb = sorted(bb)[0]
P_R = {a_fix: 1.0, bb: OM, Wmap[bb]: OM ** 2}
rowsets = {}
for name, P in (('eta', P_eta), ('R', P_R), ('0', P_0)):
    WP = Wv(P)
    Pp = scale(add(P, WP), 0.5); Pm = scale(add(P, WP, -1), 0.5)
    rowsets[name] = {'all': P, '+': Pp, '-': Pm, 'W': WP}

# ---------------------------------------------------------------- Part 0: sector algebra
S = row(P_eta, P_eta); D = row(P_eta, Wv(P_eta))
sp = row(rowsets['eta']['+'], rowsets['eta']['+']); sm = row(rowsets['eta']['-'], rowsets['eta']['-'])
# a_eta from eta(6z)eta(18z)
M_ = K4 + 1
ser = np.zeros(M_ + 1); ser[0] = 1
def mulfac(ser, k):
    out = ser.copy(); out[k:] -= ser[:-k] if k > 0 else 0; return out
for k in range(6, M_ + 1, 6): ser = mulfac(ser, k)
for k in range(18, M_ + 1, 18): ser = mulfac(ser, k)
a_eta = np.zeros(M_ + 1); a_eta[1:] = ser[:-1]
diffs = np.abs(sp - sm)
firstdiff = int(np.argmax(diffs > 1e-9 * np.max(np.abs(S[:N0 + 50])))) if np.any(diffs > 1e-9) else None
P0 = {
 'S(1), D(1), s+(1), s-(1)': [S[1].real, D[1].real, sp[1].real, sm[1].real],
 'max |Im S|, |Im D| (n<=K4)': [float(np.max(np.abs(S.imag))), float(np.max(np.abs(D.imag)))],
 'max_{n<N} |S(n) - 6 a_eta(n)|': float(np.max(np.abs(S[1:N] - 6 * a_eta[1:N]))),
 'first n with S(n) != 6 a_eta(n)': int(1 + np.argmax(np.abs(S[1:] - 6 * a_eta[1:K4 + 1]) > 1e-9)),
 'max_{n<=K4} |S - (s+ + s-)|, |D - (s+ - s-)|': [float(np.max(np.abs(S - sp - sm))), float(np.max(np.abs(D - (sp - sm))))],
 'max_{n<N0} |s+(n) - s-(n)|': float(np.max(diffs[:N0])), 'first n with s+ != s-': firstdiff,
 'first n with D != 0': int(np.argmax(np.abs(D) > 1e-9)),
 'D(N0..N0+9)/D(N0)': [float((D[n] / D[N0]).real) for n in range(N0, N0 + 10)] if abs(D[N0]) > 0 else None,
}
# W P0 = P0, and sector orthogonality on vectors
wp0 = Wv(P_0); P0['W P0 == P0'] = all(abs(wp0.get(b, 0) - P_0.get(b, 0)) < 1e-15 for b in set(wp0) | set(P_0))
yp = ysmall(rowsets['eta']['+'], min(5, N)); ym = ysmall(rowsets['eta']['-'], min(7, N))
P0['<S(5)e+, S(7)e->_E / norms'] = float(abs(np.vdot(yp, Ui * ym)) / math.sqrt(abs(np.vdot(yp, Ui * yp)) * abs(np.vdot(ym, Ui * ym)) + 1e-300))
out['part0'] = P0
for k, v in P0.items(): log('[0]', k, ':', v)
out['rows'] = {'S': S.real[:min(K4 + 1, 20000)].tolist(), 'D': D.real[:min(K4 + 1, 20000)].tolist()}

# ---------------------------------------------------------------- (i)c: comb (log-derivative) coefficients per sector
def logderiv_coeffs(a, nmax):
    """c with -F'/F = sum c(n) n^-s for F = sum a(n) n^-s, a(1) != 0:  c * a = a log  (Dirichlet convolution)."""
    a = np.asarray(a[:nmax + 1], float); c = np.zeros(nmax + 1)
    alog = a * np.log(np.maximum(np.arange(nmax + 1), 1))
    for n in range(2, nmax + 1):
        s = alog[n]
        d = 1
        divs = []
        for d in range(1, int(math.isqrt(n)) + 1):
            if n % d == 0:
                divs.append(d)
                if d != n // d: divs.append(n // d)
        for d in divs:
            if d < n: s -= c[d] * a[n // d]
        c[n] = s / a[1]
    return c
nmx = min(K4, 4 * N0 + 20)
cS = logderiv_coeffs(S.real, nmx); cp = logderiv_coeffs(sp.real, nmx); cm = logderiv_coeffs(sm.real, nmx)
# Lambda_eta from a_eta
ce = logderiv_coeffs(a_eta, nmx)
Pi = {'max_{n<N0} |c_+ - c_-|': float(np.max(np.abs(cp[:N0] - cm[:N0]))),
      'max_{n<N0} |c_+ - Lambda_eta|': float(np.max(np.abs(cp[:N0] - ce[:N0]))),
      'max_{n<N0} |c_S - Lambda_eta|': float(np.max(np.abs(cS[:N0] - ce[:N0]))),
      'first n with c_+ != c_-': int(np.argmax(np.abs(cp - cm) > 1e-8)),
      'c_+(N0), c_-(N0), Lambda_eta(N0), c_S(N0)': [float(cp[N0]), float(cm[N0]), float(ce[N0]), float(cS[N0])]}
out['part_i_comb'] = Pi
for k, v in Pi.items(): log('[i]', k, ':', v)

# ---------------------------------------------------------------- (ii) inertias
def inertia(ev, tol):
    return [int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol))]
Pii = {}
Wp = Z['Wperm'] if 'Wperm' in Z else None
if Wp is not None:
    Wp = [int(x) for x in Wp]
    Dh = np.sqrt(u)
    for q, B in ((2, B2), (3, B3)):
        Sq = (B * Dh[None, :]) / Dh[:, None]       # U^-1/2 M U^-1/2 with B = M U^-1
        Sq = (Sq + Sq.T) / 2
        G = 4 * q * np.eye(H) - Sq @ Sq
        for sgn, nm in ((1, 'W=+1'), (-1, 'W=-1')):
            basis = []
            seen = set()
            for i in range(H):
                if i in seen: continue
                j = Wp[i]; seen |= {i, j}
                v = np.zeros(H)
                if j == i:
                    if sgn == 1: v[i] = 1; basis.append(v)
                else:
                    v[i] = 1; v[j] = sgn; basis.append(v / math.sqrt(2))
            Bm = np.array(basis).T
            ev = np.linalg.eigvalsh(Bm.T @ G @ Bm)
            Pii['pencil q=%d on %s (dim %d)' % (q, nm, Bm.shape[1])] = inertia(ev, 1e-9 * np.max(np.abs(ev)))
            Pii['pencil q=%d on %s min |ev|' % (q, nm)] = float(np.min(np.abs(ev)))
def orbit_gram(coef, nmax, metric):
    V = np.array([ysmall(coef, n) for n in range(1, nmax)]).T     # H x (nmax-1)
    if metric == 'E': G = V.conj().T @ (Ui[:, None] * V)
    else:
        q, B = metric
        BV = B @ V
        G = 4 * q * V.conj().T @ (Ui[:, None] * V) - BV.conj().T @ (Ui[:, None] * BV)
    G = (G + G.conj().T) / 2
    return G
if N >= 3:
    for name in ('eta', 'R', '0'):
        for s in ('all', '+', '-'):
            coef = rowsets[name][s]
            if all(abs(c) < 1e-15 for c in coef.values()) or np.linalg.norm(ysmall(coef, 1)) < 1e-12:
                Pii['orbit %s %s' % (name, s)] = 'zero vector'; continue
            for met, tag in (('E', 'E'), ((2, B2), 'Pen2'), ((3, B3), 'Pen3')):
                G = orbit_gram(coef, N, met)
                ev = np.linalg.eigvalsh(G)
                Pii['orbit %s %s {S(n)e : n<N} %s' % (name, s, tag)] = inertia(ev, 1e-9 * np.max(np.abs(ev)))
out['part_ii'] = Pii
for k, v in Pii.items(): log('[ii]', k, ':', v)

# ---------------------------------------------------------------- window data (mp json) and comparisons
fw = os.path.join(HERE, 'fpw_%d.json' % N)
if N < 2 or not os.path.exists(fw):
    log('no window data for N = %d; stopping after (ii)' % N)
    json.dump(out, open(os.path.join(HERE, 'fpa_%d.json' % p), 'w'), indent=1); sys.exit(0)
W = json.load(open(fw))
F = lambda X: np.array([[float(mp.mpf(x)) for x in r] for r in X])
tgt = {}
for par in ('even', 'odd'):
    d = W[par]
    A0 = F(d['A0']); K108 = F(d['K108']); Kz = F(d['Kz']); ce_ = F(d['comb']['eta']); c0 = F(d['comb']['Z0']); cz = F(d['comb']['zeta'])
    Mv = np.array([float(mp.mpf(x)) for x in d['M']])
    tgt[par] = {'A0': A0, 'Q_eta': K108 - ce_, 'arch108': K108, '-comb_eta': -ce_, 'Q_Z0': K108 - c0, 'Q_zeta': Kz - cz,
                '-comb_Z0': -c0, 'M': Mv, 'forms': d['forms']}
win = fp_win.Window(N)
# gate: float comb from the spline vs mp comb
lamm = {}
sys.path.insert(0, HERE)
import fp_window_mp as fwm   # only for lambdas (pure function)
lam = fwm.lambdas(N - 1)
gate = {}
for par in ('even', 'odd'):
    Cm = np.zeros_like(tgt[par]['A0'])
    for n, v in lam['eta'].items():
        Cm += 2 * float(v) / math.sqrt(n) * win.A(par, [math.log(n)])[0]
    gate[par] = float(np.linalg.norm(Cm + tgt[par]['-comb_eta']) / np.linalg.norm(tgt[par]['-comb_eta']))
    A0f = win.A(par, [0.0])[0]
    gate[par + ' A0'] = float(np.linalg.norm(A0f - tgt[par]['A0']) / np.linalg.norm(tgt[par]['A0']))
out['gate float A vs mp (relative)'] = gate
log('[gate] float A(t) vs mp:', gate)

def tilde(X, A0):
    Lc = np.linalg.cholesky(A0); Li = np.linalg.inv(Lc)
    Xt = Li @ X @ Li.T
    return (Xt + Xt.T) / 2
def dist(Q, X, A0, pos=True):
    Qt, Xt = tilde(Q, A0), tilde(X, A0)
    nx = np.sum(Xt * Xt)
    if nx == 0: return 1.0, 0.0
    c = np.sum(Qt * Xt) / nx
    if pos and c < 0: c = 0.0
    return float(np.linalg.norm(Qt - c * Xt) / np.linalg.norm(Qt)), float(c)
def ginertia(X, A0):
    ev = np.linalg.eigvalsh(tilde(X, A0))
    return inertia(ev, 1e-9 * np.max(np.abs(ev)) if np.max(np.abs(ev)) > 0 else 1e-300)
def mirror_cos(X, A0, Mv):
    Xt = tilde(X, A0); ev, V = np.linalg.eigh(Xt)
    Lc = np.linalg.cholesky(A0); mt = np.linalg.solve(Lc, Mv)
    f = V[:, 0]
    return float(abs(f @ mt) / (np.linalg.norm(f) * np.linalg.norm(mt)))

# (iii) R0 rank test and free-coefficient floor
Pr = {}
Mmax = {l: int(math.floor(math.log(N - 1) / math.log(l))) + 1 for l in (2, 3)}
for par in ('even', 'odd'):
    fm = tgt[par]['forms']['eta']
    inert = fm['inertia (+,0,-) at 10x level dev']
    ev = np.array([float(mp.mpf(x)) for x in fm['eig_fine']])
    lam_sorted = np.sort(np.abs(ev))[::-1]
    floor = {M: float(math.sqrt(np.sum(lam_sorted[M:] ** 2) / np.sum(lam_sorted ** 2))) for M in (2, 4, 5, 6, 8)}
    Pr[par] = {'Q_eta inertia (+,0,-), resolved at 10x quadrature dev': inert, 'max level dev': fm['max_level_dev'],
               'smallest eigenvalue': fm['eig_fine'][0], '7th / 9th largest eigenvalue': [float(lam_sorted[6]), float(lam_sorted[8])],
               'M_max(l=2), M_max(l=3)': [Mmax[2], Mmax[3]],
               'rank > M_max for l = 2 and 3 (FrickeParityGram impossible for every coef map)': bool(inert[0] > Mmax[2] and inert[0] > Mmax[3]),
               'free-coef floor d(M) = rank-M truncation': floor}
out['part_iii_rank'] = Pr
for k, v in Pr.items(): log('[iii R0]', k, ':', v)

# (iii) fixed-map recipes
def metric_gram(V1, V2, met):
    if met == 'E': return (V1.conj().T @ (Ui[:, None] * V2))
    q, B = met
    return 4 * q * (V1.conj().T @ (Ui[:, None] * V2)) - (B @ V1).conj().T @ (Ui[:, None] * (B @ V2))
def recipe_vectors(kind, par, coef, tag):
    nb = 16 if par == 'even' else 15
    return np.array([ycols(coef, colidx[(kind, par, tag, str(i))]) for i in range(nb)]).T    # H x nb
def best_sigma(Gdd, Gdy, Gyy, Q, A0):
    """d(sigma) for G = Gdd + sigma Gdy + sigma^2 Gyy (or linear if Gyy is None); returns d(+1), d(-1), best (d, sigma)."""
    def G(s): return Gdd + s * Gdy + (s * s * Gyy if Gyy is not None else 0)
    d1 = dist(Q, G(1.0), A0)[0]; dm = dist(Q, G(-1.0), A0)[0]
    grid = np.concatenate([-np.logspace(-6, 3, 400)[::-1], [0.0], np.logspace(-6, 3, 400)])
    ds = [dist(Q, G(s), A0)[0] for s in grid]
    i = int(np.argmin(ds)); sb = grid[i]
    # refine
    lo = grid[max(i - 1, 0)]; hi = grid[min(i + 1, len(grid) - 1)]
    for _ in range(60):
        m1 = lo + (hi - lo) / 3; m2 = hi - (hi - lo) / 3
        if dist(Q, G(m1), A0)[0] < dist(Q, G(m2), A0)[0]: hi = m2
        else: lo = m1
    sb = (lo + hi) / 2
    return d1, dm, dist(Q, G(sb), A0)[0], float(sb), G(sb)
results = []
mets = (('E', 'E'), ((2, B2), 'Pen2'))
for name in ('eta', 'R'):
    for s in ('all', '+', '-'):
        coef = rowsets[name][s]; coefW = Wv(coef)
        for par in ('even', 'odd'):
            A0 = tgt[par]['A0']; Q = tgt[par]['Q_eta']
            for kind in ('lit', 'lin'):
                Vd = recipe_vectors(kind, par, coef, 'dir')
                for ftag in ('dualN0', 'dualN'):
                    Vy = recipe_vectors(kind, par, coefW, ftag)
                    for met, mtag in mets:
                        Gdd = metric_gram(Vd, Vd, met).real; Gyy = metric_gram(Vy, Vy, met).real
                        Gdy = (metric_gram(Vd, Vy, met) + metric_gram(Vy, Vd, met)).real
                        Gdd, Gyy, Gdy = (Gdd + Gdd.T) / 2, (Gyy + Gyy.T) / 2, (Gdy + Gdy.T) / 2
                        if np.linalg.norm(Gdd) + np.linalg.norm(Gyy) == 0:
                            results.append(dict(row=name, sector=s, parity=par, recipe=kind, freq=ftag, metric=mtag, note='zero')); continue
                        d1, dm, db, sb, Gb = best_sigma(Gdd, Gdy, Gyy, Q, A0)
                        d_dir = dist(Q, Gdd, A0)[0] if np.linalg.norm(Gdd) > 0 else 1.0
                        ratio = float(np.linalg.norm(tilde(Gyy, A0)) / max(np.linalg.norm(tilde(Gdd, A0)), 1e-300))
                        results.append(dict(row=name, sector=s, parity=par, recipe=kind, freq=ftag, metric=mtag,
                            d_sig_p1=d1, d_sig_m1=dm, d_best=db, sigma_best=sb, d_dual_off=d_dir, dual_over_dir=ratio,
                            inertia_best=ginertia(Gb, A0), inertia_sig_p1=ginertia(Gdd + Gdy + Gyy, A0),
                            d_arch108_best=min(dist(tgt[par]['arch108'], Gdd + x * Gdy + x * x * Gyy, A0)[0] for x in (sb, 1.0, -1.0)),
                            d_mcomb_best=min(dist(tgt[par]['-comb_eta'], Gdd + x * Gdy + x * x * Gyy, A0)[0] for x in (sb, 1.0, -1.0))))
            # bil
            for ftag, base in (('dualN0', N0), ('dualN', N)):
                cs = row(coef, coef); cw = row(coef, coefW)
                for met, mtag in mets:
                    def pen_row(c):
                        if met == 'E': return c
                        q = met[0]
                        out_ = np.zeros_like(c)
                        nmax_ = (len(c) - 1) // (q * q)
                        for n in range(1, nmax_ + 1):
                            acc = 0
                            for dd in (1, q, q * q):
                                if n % dd == 0 and (q * q) % dd == 0 and (dd == 1 or n % dd == 0):
                                    acc += dd * c[(q * q * n) // (dd * dd)]
                            out_[n] = 3 * q * c[n] - acc
                        return out_[:nmax_ + 1]
                    cpr = pen_row(cs); cwr = pen_row(cw)
                    nmaxr = len(cpr) - 1
                    Xd = np.zeros_like(A0); Xy = np.zeros_like(A0)
                    ns = np.arange(2, N); Ad = win.A(par, np.log(ns))
                    Xd = np.einsum('m,mij->ij', cpr[ns].real * ns ** -0.5, Ad)
                    ms_ = np.arange(base, min(base * N, nmaxr + 1)); fm_ = np.log(ms_ / base)
                    keep = fm_ < win.L; ms_ = ms_[keep]; fm_ = fm_[keep]
                    if len(ms_):
                        Ay = win.A(par, fm_)
                        Xy = np.einsum('m,mij->ij', cwr[ms_].real * (ms_ / base) ** -0.5, Ay)
                    if np.linalg.norm(Xd) + np.linalg.norm(Xy) == 0:
                        results.append(dict(row=name, sector=s, parity=par, recipe='bil', freq=ftag, metric=mtag, note='zero')); continue
                    d1, dm, db, sb, Gb = best_sigma(Xd, Xy, None, Q, A0)
                    results.append(dict(row=name, sector=s, parity=par, recipe='bil', freq=ftag, metric=mtag, d_sig_p1=d1, d_sig_m1=dm,
                        d_best=db, sigma_best=sb, d_dual_off=dist(Q, Xd, A0)[0] if np.linalg.norm(Xd) > 0 else 1.0,
                        dual_over_dir=float(np.linalg.norm(tilde(Xy, A0)) / max(np.linalg.norm(tilde(Xd, A0)), 1e-300)),
                        inertia_best=ginertia(Gb, A0), inertia_sig_p1=ginertia(Xd + Xy, A0),
                        dual_m_range=[int(ms_[0]), int(ms_[-1])] if len(ms_) else None))
# R_l (Lean-literal orbit recipe) on the Fricke-odd row, odd and even spans, pen_l metric
for name in ('eta', 'R'):
    for s in ('-', '+'):
        coef = rowsets[name][s]
        for l, Bl in ((2, B2), (3, B3)):
            js = [j for j in range(0, 20) if l ** j < N]
            Vorb = np.array([ysmall(coef, l ** j) for j in js]).T
            for par in ('odd', 'even'):
                A0 = tgt[par]['A0']; Q = tgt[par]['Q_eta']
                gv = win.g(par, np.array([j * math.log(l) for j in js]))      # (nb, M)
                Cmap = (gv * np.array([l ** (-j / 2) for j in js])[None, :]).T  # M x nb
                Vg = Vorb @ Cmap
                G = metric_gram(Vg, Vg, (l, Bl)).real; G = (G + G.T) / 2
                Gorb = metric_gram(Vorb, Vorb, (l, Bl)); evo = np.linalg.eigvalsh((Gorb + Gorb.conj().T) / 2)
                dd, cc = dist(Q, G, A0) if np.linalg.norm(G) > 0 else (1.0, 0.0)
                results.append(dict(row=name, sector=s, parity=par, recipe='R_l', freq='l=%d' % l, metric='Pen%d' % l, d_best=dd, c=cc,
                    rank_G=int(np.linalg.matrix_rank(G, tol=1e-9 * max(np.max(np.abs(G)), 1e-300))), M=len(js),
                    orbit_pen_inertia=inertia(evo, 1e-9 * np.max(np.abs(evo)))))
out['recipes'] = results
for r in results:
    if r.get('recipe') in ('lit', 'lin', 'bil', 'R_l'):
        log('[iii]', {k: (round(v, 4) if isinstance(v, float) else v) for k, v in r.items()})

# (iv) trivial row
Piv = {}
for par in ('even', 'odd'):
    fm = tgt[par]['forms']
    Piv[par] = {k: fm[k]['inertia (+,0,-) at 10x level dev'] for k in ('Z0', 'zeta', 'eta', 'W_Z0 (pole in)', 'W_zeta (pole in)')}
    Piv[par]['lowest three Q_Z0'] = fm['Z0']['eig_fine'][:3]
    Piv[par]['lowest three Q_zeta'] = fm['zeta']['eig_fine'][:3]
    A0 = tgt[par]['A0']
    if par == 'even':
        Piv[par]['mirror cos of lowest eigvec, Q_Z0 / Q_zeta'] = [mirror_cos(tgt[par]['Q_Z0'], A0, tgt[par]['M']), mirror_cos(tgt[par]['Q_zeta'], A0, tgt[par]['M'])]
    # P0 recipes vs Q_Z0
    coef = rowsets['0']['all']; coefW = Wv(coef)
    for kind in ('lit',):
        Vd = recipe_vectors(kind, par, coef, 'dir'); Vy = recipe_vectors(kind, par, coefW, 'dualN0')
        for met, mtag in mets:
            Gdd = metric_gram(Vd, Vd, met).real; Gyy = metric_gram(Vy, Vy, met).real
            Gdy = (metric_gram(Vd, Vy, met) + metric_gram(Vy, Vd, met)).real
            d1, dm, db, sb, Gb = best_sigma((Gdd + Gdd.T) / 2, (Gdy + Gdy.T) / 2, (Gyy + Gyy.T) / 2, tgt[par]['Q_Z0'], A0)
            ent = dict(d_sig_p1=d1, d_sig_m1=dm, d_best=db, sigma_best=sb, inertia_best=ginertia(Gb, A0), d_dual_off=dist(tgt[par]['Q_Z0'], Gdd, A0)[0])
            if par == 'even': ent['mirror cos best'] = mirror_cos(Gb, A0, tgt[par]['M'])
            Piv[par]['P0 lit %s vs Q_Z0' % mtag] = ent
    Piv['P0 W-odd part'] = float(sum(abs(c) for c in rowsets['0']['-'].values()))
out['part_iv'] = Piv
for k, v in Piv.items(): log('[iv]', k, ':', v)
out['seconds'] = time.time() - T0
json.dump(out, open(os.path.join(HERE, 'fpa_%d.json' % p), 'w'), indent=1, default=float)
log('done %.1fs' % (time.time() - T0))
