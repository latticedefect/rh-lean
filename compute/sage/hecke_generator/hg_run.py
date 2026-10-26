"""hg_run.py p -- exp_hecke_generator parts A-F at level p (see proposal.md). Writes hg_<p>.json, log to stdout."""
import sys, json, math, time
import numpy as np
import mpmath as mp
from hg_common import *

p = int(sys.argv[1])
GAUGE_ITERS = int(sys.argv[2]) if len(sys.argv) > 2 else 1500
T0 = time.time()
def log(*a): print("[p=%d %7.1fs]" % (p, time.time() - T0), *a, flush=True)
rng = np.random.default_rng(20261026)
R = {}

lev = dict(np.load(os.path.join(HERE, "level_%d.npz" % p)))
H = len(lev['u']); N = p // 108
NSPAN = 40 if N < 41 else N - 1                    # orbit span n <= 40 (167, 1013) or n < N (5003)
L = math.log(N) if N > 1 else math.log(41)
if p == 1013: L = math.log(N)
R['p'] = p; R['H'] = H; R['N'] = N; R['L'] = L; R['eps'] = EPS
log("H = %d, N = %d, window L = %.4f%s" % (H, N, L, "" if N > 1 else " (N = 1: no window identity; L = log 41 used)"))

# ---------------------------------------------------------------- Hecke data
nmax = max(NSPAN, 40, N - 1)
S, Sq = build_S(lev, nmax)
F, lamq, off, dmin = eigenbasis(Sq)
lam = lam_all(lamq, nmax, H)
# consistency: lam_all vs direct S(n) diagonal for a few composite n
dev = max(np.max(np.abs(np.einsum('ij,ik,kj->j', F, S[n], F) - lam[n])) for n in (4, 6, 8, 9, 12, 25, 27, 36) if n <= nmax)
R['eig'] = dict(offdiag=float(off), min_pair_dist_of_eigensystems=float(dmin), lam_all_vs_S_dev=float(dev))
log("eigenbasis: max off-diagonal %.2e, min distance between eigen-systems %.3e, Hecke recursion dev %.1e" % (off, dmin, dev))
ph = int(np.argmin(np.abs(lamq[2] - 3)))
R['photon_lam2'] = float(lamq[2][ph])
Wm = np.zeros((H, H)); Wp = lev['Wperm']
for a in range(H): Wm[Wp[a], a] = 1
Ws = Wm                                             # u o W = u, so W is the same matrix in Eichler-orthonormal coordinates
epsW = np.einsum('ij,ik,kj->j', F, Ws, F)
R['W_eigs_pm1_dev'] = float(np.max(np.abs(np.abs(epsW) - 1)))

# rows
e_eta = row_vector(lev, 1); e_0 = row_vector(lev, 0)
G_eta1 = np.vdot(e_eta, e_eta).real
e_eta = e_eta / np.linalg.norm(e_eta); e_0n = e_0 / np.linalg.norm(e_0)
zj = json.load(open(os.path.join(HERE, "zeros.json")))
an = [int(x) for x in zj['eta_first_coeffs'].strip('[]').split(',')]
chkG = []
for n in range(1, 31):
    G = 6 * np.vdot(e_eta, S[n] @ e_eta).real
    chkG.append((n, round(G, 9), 6 * an[n - 1]))
firstfail = next((n for n, g, a in chkG if abs(g - a) > 1e-8), None)
R['G_eta(1)'] = float(G_eta1); R['G_eta = 6 a_eta first failure (n <= 30)'] = firstfail
log("<P_eta~,P_eta~> = %.6f; G_eta(n) = 6 a_eta(n) first failure at n = %s (window N = %d)" % (G_eta1, firstfail, N))
We = Ws @ e_eta
R['W e_eta vs conj(e_eta)'] = float(abs(abs(np.vdot(np.conj(e_eta), We)) - 1))

# Gross weights
c_eta = F.T @ e_eta; w_eta = np.abs(c_eta) ** 2
c_0 = F.T @ e_0n; w_0 = np.abs(c_0) ** 2
Zi = np.where(w_eta > 1e-14)[0]; J = len(Zi)
R['J (dim Z, eta)'] = int(J); R['photon weight of eta'] = float(w_eta[ph]); R['photon weight of trivial row'] = float(w_0[ph])
R['W sign counts on Z'] = dict(plus=int(np.sum(epsW[Zi] > 0)), minus=int(np.sum(epsW[Zi] < 0)),
                              mass_plus=float(np.sum(w_eta[Zi][epsW[Zi] > 0])), mass_minus=float(np.sum(w_eta[Zi][epsW[Zi] < 0])))
L4 = np.array([lamq[q][Zi] for q in (2, 3, 5, 7)]).T
sep4 = min(np.min(np.linalg.norm(L4[i] - L4[i + 1:], axis=1)) for i in range(J - 1)) if J > 1 else None
R['Z: min distance of (lam2,lam3,lam5,lam7) systems'] = float(sep4)
log("Z(eta): (T2,T3,T5,T7) separate the eigen-systems on Z: min distance %.3e" % sep4)
log("Z(eta): J = %d of H-1 = %d cusp forms; W signs on Z: %s" % (J, H - 1, R['W sign counts on Z']))

# ---------------------------------------------------------------- the target kernel and its gate
t, Wt = lag_grid(L)
g_eta = np.array([float(x) for x in zj['eta']])
K_zero = zero_sum_kernel(g_eta, t)
lamb = lambdas(3000)
K_ef = arch_kernel(t, 108) - comb_kernel(t, lamb['eta'])
gate = float(np.max(np.abs(K_zero - K_ef)) / K_zero[0])
R['gate_eta'] = dict(K0_zero=float(K_zero[0]), K0_explicit=float(K_ef[0]), max_rel_diff=gate)
log("K_eta gate: zero sum K(0) = %.10f, arch - comb K(0) = %.10f, max |diff|/K(0) on the window = %.2e" % (K_zero[0], K_ef[0], gate))
K = K_zero / K_zero[0]
R['K_eta_normalised'] = K.tolist(); R['t'] = t.tolist()
tgt_alpha = np.concatenate([g_eta, -g_eta]); tgt_p = np.concatenate([np.exp(-EPS ** 2 * g_eta ** 2)] * 2) / K_zero[0]

# ---------------------------------------------------------------- A. ham_l coefficients
def best_scalar(f, Kt=K, Wtt=Wt):
    s = np.sum(Wtt * np.conj(f) * Kt) / np.sum(Wtt * np.abs(f) ** 2)
    return s, misfit(s * f, Kt, Wtt)
wZ = w_eta[Zi]
Aout = {}
cgrid = np.exp(np.linspace(math.log(0.01), math.log(30), 1200))
for half in (False, True):
    kk = slice(0, (MGRID + 1) // 2) if half else slice(None)
    tt, WW, KK = t[kk], Wt[kk], K[kk]
    for ell in (2, 3, 5):
        for centred in (False, True):
            al = (ell + 1) - lamq[ell][Zi]
            if centred: al = al - np.sum(wZ * al)
            ds = []
            for cc in cgrid:
                f = np.exp(1j * cc * np.outer(tt, al)) @ wZ
                ds.append(best_scalar(f, KK, WW)[1])
            i = int(np.argmin(ds))
            Aout["l=%d centred=%s half=%s" % (ell, centred, half)] = dict(best_c=float(cgrid[i]), d=float(ds[i]), d_at_c1=float(ds[int(np.argmin(np.abs(cgrid - 1)))]))
    # H_c
    Lc = np.array([math.log(l) * ((l + 1) - lamq[l][Zi]) for l in (2, 3, 5)]).T
    def fH(c):
        f = np.exp(1j * np.outer(tt, Lc @ c)) @ wZ
        return best_scalar(f, KK, WW)[1]
    best = (9, None)
    rr = np.random.default_rng(5)
    for s in range(60):
        c0 = rr.choice([-1, 1], 3) * np.exp(rr.uniform(math.log(0.03), math.log(10), 3))
        res = optimize.minimize(fH, c0, method='Nelder-Mead', options=dict(maxiter=3000, xatol=1e-8, fatol=1e-12))
        if res.fun < best[0]: best = (res.fun, res.x)
    Aout["H_c half=%s" % half] = dict(d=float(best[0]), c=best[1].tolist())
R['A'] = Aout
for k, v in Aout.items(): log("A %-32s d = %.4f  %s" % (k, v['d'], {kk: vv for kk, vv in v.items() if kk != 'd'}))

# ---------------------------------------------------------------- B. spans and the fit
def span_basis(nlist, cvec):
    """Orthonormal basis (J-dim eigen coordinates of Z) of span{lambda(n) * cvec : n in nlist}, first vector = cvec."""
    vecs = [lam[n][Zi] * cvec for n in nlist if n > 1]
    return orthobasis(vecs, first=cvec)
cZ = c_eta[Zi] / np.linalg.norm(c_eta[Zi])
spans = {}
if N > 2: spans['V_N (n<%d)' % N] = list(range(1, N))
if N < 41: spans['V_40 (n<=40)'] = list(range(1, 41))
spans['Z (cyclic, J=%d)' % J] = None
Bout = {}
for sname, nl in spans.items():
    t1 = time.time()
    proj_ns = list(range(2, N)) if (sname.startswith('V_N') or (nl is None and N > 9)) else list(range(2, 41))
    if nl is None:
        Q = unitary_with_first(cZ, np.random.default_rng(7))       # basis of Z with e_0 first
    else:
        Q = span_basis(nl, cZ)
    m = Q.shape[1]
    TV = {n: Q.conj().T @ (lam[n][Zi][:, None] * Q) for n in sorted(set([2, 3, 5, 7] + proj_ns))}
    e0 = np.zeros(m, complex); e0[0] = 1
    # Hecke invariance of the span: || (1 - QQ*) T(n) Q ||
    inv = max(np.linalg.norm((lam[n][Zi][:, None] * Q) - Q @ (Q.conj().T @ (lam[n][Zi][:, None] * Q))) / np.linalg.norm(lam[n][Zi][:, None] * Q) for n in (2, 3, 5, 7))
    # KL initialisation
    nz = min(len(g_eta), m // 2)
    a0 = np.concatenate([g_eta[:nz], -g_eta[:nz], np.zeros(m - 2 * nz)])
    p0 = np.concatenate([np.exp(-EPS ** 2 * g_eta[:nz] ** 2)] * 2 + [np.zeros(m - 2 * nz)]) / K_zero[0]
    d_init = misfit(coeff(a0, p0, t), K, Wt)
    afit, pfit, d_free = fit_measure(a0, p0, t, K, Wt, free_mass=True)
    scal = float(pfit.sum()); ph_ = pfit / pfit.sum()
    # A_fit with a random gauge
    U = unitary_with_first(np.sqrt(ph_).astype(complex), np.random.default_rng(11)).T
    Afit = U @ np.diag(afit) @ U.conj().T
    chkcoef = misfit(scal * np.array([e0.conj() @ (linalg.expm(1j * tt * Afit) @ e0) for tt in t]), K, Wt)
    Arand = (lambda Uh: Uh @ np.diag(afit) @ Uh.conj().T)(haar_unitary(m, np.random.default_rng(13)))
    ham2 = 3 * np.eye(m) - TV[2]
    V0 = unitary_with_first(e0, np.random.default_rng(17))
    ham2g = V0 @ ham2 @ V0.conj().T
    afake = np.random.default_rng(19).uniform(-np.max(np.abs(afit)), np.max(np.abs(afit)), m)
    Afake = U @ np.diag(afake) @ U.conj().T
    Qb = span_projector([TV[n] for n in proj_ns])
    ops = {'A_fit': Afit, 'A_rand (same spectrum, Haar)': Arand, 'ham_2|_V (thesis H=3I-B2 at 167)': ham2,
           'ham_2 in random gauge V0': ham2g, 'A_fake (random spectrum, same gauge)': Afake}
    meas = {}
    for on, X in ops.items():
        r = {('r_%d' % n): float(comm_ratio(X, TV[n])) for n in (2, 3, 5, 7)}
        r['proj_resid_span'] = float(proj_residual(X, Qb))
        if nl is None:
            Xf = Q @ X @ Q.conj().T                        # f-coordinates: Hecke algebra = diagonal
            r['proj_resid_HeckeAlg(diag)'] = float(np.linalg.norm(Xf - np.diag(np.diag(Xf))) / np.linalg.norm(tl(X)))
            Wz = Q.conj().T @ (epsW[Zi][:, None] * Q)
        else:
            if m <= 60:
                r['commutant_dist(2,3,5,7)'], ncomm = commutant_distance(X, [TV[n] for n in (2, 3, 5, 7)])
                r['commutant_dim'] = int(ncomm)
            Wz = Q.conj().T @ (epsW[Zi][:, None] * Q)
        # D: W
        nX = np.linalg.norm(X)
        r['W_comm_rel'] = float(np.linalg.norm(X @ Wz - Wz @ X) / (2 * nX))
        r['W_anticomm_rel'] = float(np.linalg.norm(X @ Wz + Wz @ X) / (2 * nX))
        meas[on] = r
    # commutant of compressions: dimension (reported once)
    # gauge minimisation (iii)
    gm = {}
    its = GAUGE_ITERS if m <= 60 else max(150, GAUGE_ITERS // 6)
    Ts4 = [TV[n] for n in (2, 3, 5, 7)]
    Om = np.random.default_rng(43).normal(size=(m, m)) + 1j * np.random.default_rng(44).normal(size=(m, m))
    Om = 0.05 * (Om - Om.conj().T) / 2; Om[0, :] = 0; Om[:, 0] = 0
    ops['ham_2 in a near-true gauge exp(0.05 Omega)'] = linalg.expm(Om) @ ham2 @ linalg.expm(-Om)
    for on in ('A_fit', 'A_rand (same spectrum, Haar)', 'ham_2 in random gauge V0', 'ham_2 in a near-true gauge exp(0.05 Omega)', 'A_fake (random spectrum, same gauge)'):
        X = ops[on]
        if m > 120:
            gm[on] = 'skipped (m = %d > 120: expm cost; the gauge minimisation is non-discriminating at 167 and 1013, see RESULTS)' % m
            continue
        _, vc, hc = gauge_minimise(X, Ts4, Qb, 'comm', iters=its)
        _, vp, hp = gauge_minimise(X, Ts4, Qb, 'proj', iters=its)
        gm[on] = dict(comm_start=float(math.sqrt(hc[0])), comm_min=float(vc), comm_iters=len(hc),
                      proj_start=float(math.sqrt(hp[0])), proj_min=float(vp), proj_iters=len(hp))
    Bout[sname] = dict(m=int(m), span_hecke_noninvariance=float(inv), n_zero_pairs_init=int(nz), d_init=float(d_init), d_free=float(d_free),
                       scalar_sum_masses=scal, check_coef_from_matrix=float(chkcoef), proj_span=('I, T(n), n=%d..%d' % (proj_ns[0], proj_ns[-1])),
                       measurements=meas, gauge_min=gm, alpha_fit=afit.tolist(), p_fit=pfit.tolist(), seconds=time.time() - t1)
    log("B %s: m = %d, Hecke non-invariance %.3f, KL init d = %.2e, fitted d_free = %.2e (matrix check %.2e)" % (sname, m, inv, d_init, d_free, chkcoef))
    for on, r in meas.items(): log("   %-40s %s" % (on, {k: round(v, 4) if isinstance(v, float) else v for k, v in r.items()}))
    for on, r in gm.items():
        if isinstance(r, str): log("   gauge-min %s: %s" % (on, r)); continue
        log("   gauge-min %-30s comm %.4f -> %.4f (%d it), proj %.4f -> %.4f (%d it)" % (on, r['comm_start'], r['comm_min'], r['comm_iters'], r['proj_start'], r['proj_min'], r['proj_iters']))
    if nl is None:
        Bout[sname]['A_fit_f_coords'] = None
        AfitZ = Afit; QZ = Q
R['B'] = Bout

# ---------------------------------------------------------------- B(iii) exact criterion on Z: Gross masses, random masses, window-Hecke span
crit = {}
def gross_fit(masses, seeds=30, hops=30, extra_inits=()):
    """min over positions of the window misfit with fixed masses: quantile inits (random atom orders), uniform random inits,
    extra inits (e.g. the window-span optimum), then basin hopping (re-randomise 20% of the atoms of the incumbent)."""
    best = (9, None)
    rr = np.random.default_rng(23)
    amax = np.max(np.abs(tgt_alpha[tgt_p > 1e-6 * tgt_p.max()]))
    inits = list(extra_inits)
    for s in range(seeds):
        if s % 2 == 0:
            perm = rr.permutation(len(masses))
            a0 = np.empty(len(masses)); a0[perm] = quantile_positions(masses[perm], tgt_alpha, tgt_p)
            a0 += rr.normal(scale=0.05, size=len(a0))
        else:
            a0 = rr.uniform(-amax, amax, len(masses))
        inits.append(a0)
    for a0 in inits:
        a, _, d = fit_measure(a0, masses, t, K, Wt, free_mass=False)
        if d < best[0]: best = (d, a)
    for h in range(hops):
        a0 = best[1].copy(); sel = rr.random(len(a0)) < 0.2
        a0[sel] = rr.uniform(-amax, amax, sel.sum())
        a, _, d = fit_measure(a0, masses, t, K, Wt, free_mass=False)
        if d < best[0]: best = (d, a)
    return best
# window Hecke span first (its optimum is a legitimate Gross-mass configuration and seeds the Gross fit)
nwin = list(range(1, N)) if N > 2 else list(range(1, 41))
Lmat = np.array([lam[n][Zi] for n in nwin]).T
def win_fit(Lm, masses, seeds=6):
    best = (9, None)
    rr = np.random.default_rng(29)
    a_t = quantile_positions(masses, tgt_alpha, tgt_p)
    c_ls = np.linalg.lstsq(Lm, a_t, rcond=None)[0]
    starts = [c_ls, np.zeros(Lm.shape[1])] + [c_ls + rr.normal(scale=0.3 * np.std(c_ls) + 1e-3, size=Lm.shape[1]) for _ in range(seeds)]
    for c0 in starts:
        c, d = fit_hecke_span(Lm, masses, t, K, Wt, c0)
        if d < best[0]: best = (d, c)
    return best
d_w, c_w = win_fit(Lmat, wZ)
crit['window_span'] = 'n = %d..%d (%d coefficients; rank of [lambda_j(n)] on Z = %d of J = %d)' % (nwin[0], nwin[-1], len(nwin), np.linalg.matrix_rank(Lmat, tol=1e-8 * np.linalg.norm(Lmat)), J)
crit['d_win (Hecke eigenvalues, Gross masses)'] = float(d_w)
d_g, a_g = gross_fit(wZ, extra_inits=[Lmat @ c_w])
crit['d_Gross'] = float(d_g)
rnd = []
for s in range(5):
    z = np.random.default_rng(100 + s).normal(size=(J, 2)); pm = (z ** 2).sum(1); pm /= pm.sum()
    rnd.append(float(gross_fit(pm)[0]))
crit['d_random_masses (5 seeds, same search effort)'] = rnd
# free-mass fit with exactly J atoms (the unconstrained realisation on a J-dim space), for reference
a0 = np.concatenate([g_eta[:J // 2], -g_eta[:J // 2], np.zeros(J - 2 * (J // 2))])[:J]
p0 = np.concatenate([np.exp(-EPS ** 2 * g_eta[:J // 2] ** 2)] * 2 + [np.zeros(J - 2 * (J // 2))])[:J] / K_zero[0]
crit['d_free with J atoms'] = float(fit_measure(a0, p0, t, K, Wt, free_mass=True)[2])
crit['Gross weight stats'] = dict(max=float(wZ.max()), n_eff=float(1 / np.sum(wZ ** 2)), J=int(J))
# fake eigenvalues: Sato-Tate angles per prime, Hecke-multiplicative
def fake_lams(seed):
    rr = np.random.default_rng(seed)
    lq = {}
    for q in lamq:
        th = np.empty(J)
        # sample Sato-Tate (2/pi) sin^2 by rejection
        k = 0
        while k < J:
            x = rr.uniform(0, math.pi, 4 * J); y = rr.uniform(0, 1, 4 * J)
            acc = x[y < np.sin(x) ** 2]
            take = min(len(acc), J - k); th[k:k + take] = acc[:take]; k += take
        lq[q] = 2 * math.sqrt(q) * np.cos(th)
    la = lam_all(lq, max(nwin), J)
    return np.array([la[n] for n in nwin]).T
crit['d_win fake eigenvalues (5 seeds)'] = [float(win_fit(fake_lams(200 + s), wZ)[0]) for s in range(5)]
# least squares against the KL-fitted positions: how far is the quantile assignment from a Hecke-span element
R['B_crit_Z'] = crit
log("B(iii) exact criterion on Z: d_free(J atoms) = %.2e; d_Gross = %.4f; random masses %s; d_win = %.4f (%s); fake eigenvalues %s" % (
    crit['d_free with J atoms'], d_g, [round(x, 4) for x in rnd], d_w, crit['window_span'], [round(x, 4) for x in crit['d_win fake eigenvalues (5 seeds)']]))

# ---------------------------------------------------------------- C. Pi_1: trivial row, pencil metric
Cout = {}
gz = np.array([float(x) for x in zj['zeta']]); gc = np.array([float(x) for x in zj['chi-3']])
gP = np.array([math.pi * (2 * k + 1) / math.log(4) for k in range(0, 60) if math.pi * (2 * k + 1) / math.log(4) < 60])
th = math.acos(1 / (2 * math.sqrt(3)))
gR = sorted([x for k in range(0, 60) for x in ((2 * math.pi * k + th) / math.log(3), (2 * math.pi * k - th) / math.log(3)) if 0 < x < 60])
gZ0 = np.sort(np.concatenate([gz, gc, gP, np.array(gR)]))
pole = 2 * math.exp(EPS ** 2 / 4) * np.cosh(t / 2)
KZ_zero = zero_sum_kernel(gZ0, t) - pole
KZ_ef = arch_kernel(t, 108) - comb_kernel(t, lamb['Z0'])
gateZ = float(np.max(np.abs(KZ_zero - KZ_ef)) / abs(KZ_zero[0]))
Cout['gate_Z0'] = dict(K0_zero=float(KZ_zero[0]), K0_explicit=float(KZ_ef[0]), max_rel_diff=gateZ, n_zeros=int(len(gZ0)))
log("K_Z0 gate: K(0) zero side %.8f, explicit %.8f, max rel diff %.2e" % (KZ_zero[0], KZ_ef[0], gateZ))
KZ = KZ_zero / KZ_zero[0]; KZ0 = KZ_zero[0]
Zi0 = np.where(w_0 > 1e-14)[0]
for q in (2, 3):
    g = 4 * q - lamq[q] ** 2
    pen_norm = float(np.sum(w_0 * g))
    mass = w_0[Zi0] * g[Zi0] / pen_norm                 # pencil-weighted Gross masses, sum = 1; photon negative
    iph = int(np.where(Zi0 == ph)[0][0]) if ph in Zi0 else None
    cq = {}
    cq['pen_norm_of_e0 (Eichler-unit e0)'] = pen_norm
    cq['photon pencil mass'] = float(mass[iph]) if iph is not None else None
    cq['J0'] = int(len(Zi0))
    # (a) free Pi_1 fit, ghost = non-real pair (-2 c cosh(beta t)), positive atoms
    nzp = min(len(gZ0), 22)
    def f_pair(x, npos):
        a, s, c, b = x[:npos], x[npos:2 * npos], x[2 * npos], x[2 * npos + 1]
        return np.exp(1j * np.outer(t, a)) @ (s ** 2) - 2 * c ** 2 * np.cosh(b * t)
    def fit_pair(npos, a0, p0, c0, b0):
        x0 = np.concatenate([a0, np.sqrt(p0), [math.sqrt(c0), b0]])
        res = optimize.minimize(lambda x: misfit(f_pair(x, npos), KZ, Wt) ** 2, x0, method='L-BFGS-B', options=dict(maxiter=20000, maxfun=200000))
        return res.x, math.sqrt(res.fun)
    a0 = np.concatenate([gZ0[:nzp], -gZ0[:nzp]]); p0 = np.concatenate([np.exp(-EPS ** 2 * gZ0[:nzp] ** 2)] * 2) / KZ0
    xp, d_pair_init = None, misfit(f_pair(np.concatenate([a0, np.sqrt(p0), [math.sqrt(math.exp(EPS ** 2 / 4) / KZ0), 0.5]]), 2 * nzp), KZ, Wt)
    xp, d_pair = fit_pair(2 * nzp, a0, p0, math.exp(EPS ** 2 / 4) / KZ0, 0.5)
    cq['KL Pi_1 init (zeros + pole pair) d'] = float(d_pair_init); cq['free Pi_1 fit, ghost = pair +-i beta: d'] = float(d_pair)
    cq['fitted beta, c'] = [float(xp[-1]), float(xp[-2] ** 2 * KZ0)]
    # (b) free fit with a real negative atom at 0 as the ghost (what a pen-self-adjoint real-spectrum operator can do)
    def f_real(x, npos):
        a, s, c = x[:npos], x[npos:2 * npos], x[2 * npos]
        return np.exp(1j * np.outer(t, a)) @ (s ** 2) - c ** 2
    x0 = np.concatenate([a0, np.sqrt(p0), [math.sqrt(2 * math.exp(EPS ** 2 / 4) / KZ0)]])
    res = optimize.minimize(lambda x: misfit(f_real(x, 2 * nzp), KZ, Wt) ** 2, x0, method='L-BFGS-B', options=dict(maxiter=20000, maxfun=200000))
    cq['free Pi_1 fit, ghost = real negative atom at 0: d'] = float(math.sqrt(res.fun)); cq['real-ghost mass'] = float(res.x[-1] ** 2)
    # (c) Hecke membership: pencil-Gross masses (photon negative), positions free real
    best = (9, None); rr = np.random.default_rng(31)
    pos_t = np.concatenate([gZ0, -gZ0]); pos_p = np.concatenate([np.exp(-EPS ** 2 * gZ0 ** 2)] * 2)
    for s in range(4):
        a_init = np.empty(len(mass)); posm = mass > 0
        a_init[posm] = quantile_positions(mass[posm], pos_t, pos_p) + rr.normal(scale=0.05, size=posm.sum())
        a_init[~posm] = rr.normal(scale=0.5, size=(~posm).sum())
        a, _, d = fit_measure(a_init, mass.astype(float), t, KZ, Wt, free_mass=False)
        if d < best[0]: best = (d, a)
    cq['d_Gross Pi_1 (Hecke member: real atoms, photon mass fixed)'] = float(best[0])
    rndc = []
    for s in range(3):
        z = np.random.default_rng(300 + s).normal(size=(len(mass), 2)); pm = (z ** 2).sum(1)
        pm = pm / pm[posm].sum() * mass[posm].sum(); pm[~posm] = mass[~posm]
        bb = (9, None)
        for s2 in range(2):
            a_init = np.empty(len(pm)); a_init[posm] = quantile_positions(pm[posm], pos_t, pos_p) + rr.normal(scale=0.05, size=posm.sum())
            a_init[~posm] = 0.0
            a, _, d = fit_measure(a_init, pm, t, KZ, Wt, free_mass=False)
            bb = min(bb, (d, 0))
        rndc.append(float(bb[0]))
    cq['d random cusp masses, same photon mass (3 seeds)'] = rndc
    # realise the pair-ghost A on V_N(e_0) (Witt map) and test commutators with the compressions
    cZ0 = c_0[Zi0] / np.linalg.norm(c_0[Zi0])
    nl0 = list(range(1, N)) if N > 2 else list(range(1, 41))
    Q0 = orthobasis([lamq_n * cZ0 for lamq_n in [lam[n][Zi0] for n in nl0 if n > 1]], first=cZ0)
    m0 = Q0.shape[1]
    Gv = Q0.conj().T @ (g[Zi0][:, None] * Q0) / pen_norm   # pencil Gram on V (e_0 has [e0,e0] = 1)
    ev = np.linalg.eigvalsh(Gv)
    cq['V_N(e_0) dim, pencil inertia (+,-)'] = [int(m0), int(np.sum(ev > 1e-12)), int(np.sum(ev < -1e-12))]
    npos = min(2 * nzp, m0 - 2)
    xa = xp[:2 * nzp]; xs = xp[2 * nzp:4 * nzp] ** 2
    order = np.argsort(-xs)[:npos]
    alpha_pos = xa[order]; p_pos = xs[order]; cgh = xp[-2] ** 2; beta = xp[-1]
    # model: basis [n, p0, p1..p_{m0-2}], J = diag(-1, 1, ...); x = (n+p0)/sqrt2, y = (-n+p0)/sqrt2
    Jm = np.diag([-1.0] + [1.0] * (m0 - 1)).astype(complex)
    xv = np.zeros(m0, complex); yv = np.zeros(m0, complex)
    xv[0] = 1 / math.sqrt(2); xv[1] = 1 / math.sqrt(2); yv[0] = -1 / math.sqrt(2); yv[1] = 1 / math.sqrt(2)
    Pv = np.eye(m0, dtype=complex)[:, 2:]
    Em = np.column_stack([xv, yv, Pv])                  # eigenvectors of A_model
    evals = np.concatenate([[1j * beta, -1j * beta], alpha_pos, np.zeros(m0 - 2 - npos)])
    Am = Em @ np.diag(evals) @ np.linalg.inv(Em)
    e0m = 1.0 * xv - cgh * yv + Pv[:, :npos] @ np.sqrt(p_pos)
    nrm = (e0m.conj() @ Jm @ e0m).real
    def frame(Gm, e):
        """G-orthonormal basis [e/sqrt([e,e]), neg..., pos...] of the space with form Gm."""
        e = e / math.sqrt((e.conj() @ Gm @ e).real)
        # complement: v with e* G v = 0
        a = Gm @ e
        Bc = linalg.null_space(a.conj()[None, :])
        Gc = Bc.conj().T @ Gm @ Bc
        w, Vc = np.linalg.eigh((Gc + Gc.conj().T) / 2)
        cols = [Bc @ Vc[:, i] / math.sqrt(abs(w[i])) for i in np.argsort(w)]
        return np.column_stack([e] + cols), np.sort(w)
    if nrm > 0 and np.sum(ev < -1e-12) == 1:
        Fm, wm = frame(Jm, e0m); e0v = np.zeros(m0, complex); e0v[0] = 1
        Fv, wv = frame(Gv, e0v)
        Phi = Fv @ np.linalg.inv(Fm)
        Av = Phi @ Am @ np.linalg.inv(Phi)
        e0V = Phi @ (e0m / math.sqrt(nrm))
        fchk = np.array([(e0V.conj() @ Gv @ linalg.expm(1j * tt * Av) @ e0V) for tt in t]) * nrm
        cq['Witt realisation check d'] = float(misfit(fchk, KZ, Wt))
        cq['realised A: pen-self-adjoint dev'] = float(np.linalg.norm(Gv @ Av - Av.conj().T @ Gv) / np.linalg.norm(Gv @ Av))
        TV0 = {n: Q0.conj().T @ (lam[n][Zi0][:, None] * Q0) for n in (2, 3, 5, 7)}
        cq['realised A: r_n (2,3,5,7)'] = [float(comm_ratio(Av, TV0[n])) for n in (2, 3, 5, 7)]
        # control: same model, e_0 replaced by a random positive vector of V (eigenvectors random w.r.t. e_0 and the Hecke basis)
        rv = np.random.default_rng(37).normal(size=m0) + 1j * np.random.default_rng(38).normal(size=m0)
        if (rv.conj() @ Gv @ rv).real < 0: rv = rv + 3 * e0v
        Fr, _ = frame(Gv, rv)
        Ar = (Fr @ np.linalg.inv(Fm)) @ Am @ np.linalg.inv(Fr @ np.linalg.inv(Fm))
        cq['control A (random frame): r_n'] = [float(comm_ratio(Ar, TV0[n])) for n in (2, 3, 5, 7)]
        h2 = 3 * np.eye(m0) - TV0[2]
        cq['control ham_2|_V(e_0): r_n'] = [float(comm_ratio(h2, TV0[n])) for n in (2, 3, 5, 7)]
        cq['realised A: eigenvalues (ghost)'] = [str(np.round(1j * beta, 4)), str(np.round(-1j * beta, 4))]
    else:
        cq['Witt realisation'] = 'not realised: model J-norm %.3e, V pencil inertia %s (a Pi_1 model needs exactly one negative direction in V)' % (nrm, cq['V_N(e_0) dim, pencil inertia (+,-)'])
    Cout['q=%d' % q] = cq
    log("C q=%d: %s" % (q, {k: (round(v, 4) if isinstance(v, float) else v) for k, v in cq.items()}))
R['C'] = Cout

# ---------------------------------------------------------------- E. moments and Toeplitz minors
mp.mp.dps = 60
def moments(alpha, pm, kmax=30):
    al = [mp.mpf(float(a)) for a in alpha]; pp = [mp.mpf(float(x)) for x in pm]
    s = mp.fsum(pp)
    return [mp.fsum(x * a ** (2 * k) for x, a in zip(pp, al)) / s for k in range(kmax + 1)]
def norm_minor(M):
    k = M.rows; B = M.copy()
    for i in range(k):
        r = mp.sqrt(mp.fsum(M[i, j] ** 2 for j in range(k)))
        if r == 0: return mp.mpf(0)
        for j in range(k): B[i, j] = M[i, j] / r
    return mp.det(B)
def aswe(m2k, label):
    MM = len(m2k) - 1
    a = [m2k[k] / mp.factorial(2 * k) for k in range(MM + 1)]
    rr = np.random.default_rng(41)
    out = {}
    for k in range(2, 7):
        vals = []
        for n in range(0, MM - k + 2):
            M = mp.matrix(k, k)
            for i in range(k):
                for j in range(k):
                    mm = n + i - j; M[i, j] = a[mm] if 0 <= mm <= MM else 0
            vals.append(norm_minor(M))
        for _ in range(1500):
            rows = sorted(rr.choice(MM + 1, k, replace=False)); cols = sorted(rr.choice(MM + 1, k, replace=False))
            M = mp.matrix(k, k)
            for i in range(k):
                for j in range(k):
                    mm = int(rows[i] - cols[j]); M[i, j] = a[mm] if 0 <= mm <= MM else 0
            vals.append(norm_minor(M))
        nz = [v for v in vals if v != 0]
        neg = [v for v in nz if v < -mp.mpf(10) ** (-45)]
        out[k] = dict(n=len(vals), nonzero=len(nz), negatives=len(neg), min=mp.nstr(min(nz), 5) if nz else None)
    return out
Eout = {}
key = [k for k in R['B'] if k.startswith('V_N')] or [k for k in R['B'] if k.startswith('V_40')]
kb = key[0]
meas_list = {
    'A_fit (%s)' % kb: (np.array(R['B'][kb]['alpha_fit']), np.array(R['B'][kb]['p_fit'])),
    'first 40 zeros, Gaussian weights': (np.concatenate([g_eta[:40], -g_eta[:40]]), np.concatenate([np.exp(-EPS ** 2 * g_eta[:40] ** 2)] * 2)),
    'first 40 zeros, unit weights': (np.concatenate([g_eta[:40], -g_eta[:40]]), np.ones(80)),
    'Hecke T(2) at e_eta (Gross masses at lambda_j(2))': (lamq[2][Zi], wZ),
    'd_Gross measure (Hecke member)': (a_g, wZ),
}
for lbl, (al, pm) in meas_list.items():
    mk = moments(al, pm)
    Eout[lbl] = dict(m2=mp.nstr(mk[1], 8), m4=mp.nstr(mk[2], 8), aswe=aswe(mk, lbl))
    log("E %-48s m2 = %s, ASWE negatives per order 2..6: %s" % (lbl, Eout[lbl]['m2'], [Eout[lbl]['aswe'][k]['negatives'] for k in range(2, 7)]))
# polynomial check: for a Hecke member A = sum c_n T(n) on Z, <e, A^k e> is a polynomial in G_eta(n) = 6<e,T(n)e>; verify k = 2 for the window span fit
nsub = [n for n in nwin if n <= 6]
c_sub = c_w[:len(nsub)]
a_w = np.array([lam[n][Zi] for n in nsub]).T @ c_sub
m2_direct = float(np.sum(wZ * a_w ** 2))
# <e, (sum c_n T_n)^2 e> = sum_{n,n'} c_n c_n' sum_{d|(n,n')} d <e, T(nn'/d^2) e>
def gcd(a, b):
    while b: a, b = b, a % b
    return a
lam_big = lam_all(lamq, max(nsub) ** 2, H)
m2_poly = 0.0
for i, n in enumerate(nsub):
    for j, n2 in enumerate(nsub):
        g_ = gcd(n, n2)
        for d in range(1, g_ + 1):
            if g_ % d == 0:
                m2_poly += c_sub[i] * c_sub[j] * d * float(np.sum(w_eta * lam_big[n * n2 // (d * d)]))
Eout['Hecke-polynomial check (window-span fit, k=2)'] = dict(direct=m2_direct, via_traces=m2_poly,
     note='A = sum_{n<=6} c_n T(n) (first fitted coefficients); traces <e,T(n)e> = G_eta(n)/6 needed up to n = 36; G_eta(n) = 6a_eta(n) only for n < N = %d, so the moments of a window-Hecke generator are polynomials in level traces beyond the window' % N)
R['E'] = Eout
log("E Hecke-polynomial check: m2 direct %.10g vs via traces %.10g" % (m2_direct, m2_poly))

# ---------------------------------------------------------------- F. determinants
Fout = {}
ys = np.linspace(0, 0.5, 101)
al = np.array(R['B'][kb]['alpha_fit']); pmf = np.array(R['B'][kb]['p_fit'])
alw = al[pmf > 1e-8 * pmf.max()]
def logdet(alph, u):
    return np.sum(np.log(np.abs(1 - np.outer(u, alph))), axis=1)
u = 1j * ys
F_fit = logdet(alw, u)
F_had = np.sum(np.log(np.abs(1 - np.outer(u ** 2, g_eta[:40] ** 2))), axis=1)
F_eul = np.sum(np.log(np.abs(1 - np.outer(u, lamq[2][Zi]) + 2 * (u ** 2)[:, None])), axis=1)
QN = span_basis(spans[kb], cZ); TVN2 = QN.conj().T @ (lam[2][Zi][:, None] * QN)
F_eulV = np.array([np.log(abs(np.linalg.det(np.eye(QN.shape[1]) - uu * TVN2 + 2 * uu ** 2 * np.eye(QN.shape[1])))) for uu in u])
def rel(a, b): return float(np.linalg.norm(a - b) / max(np.linalg.norm(a), np.linalg.norm(b)))
Fout['u = i y, y in [0, 0.5]'] = {
    'log|det(1-uA_fit)| vs truncated Hadamard (40 zeros)': rel(F_fit, F_had),
    'log|det(1-uA_fit)| vs Euler det on Z (q=2)': rel(F_fit, F_eul),
    'log|det(1-uA_fit)| vs Euler det on V (q=2, compressed)': rel(F_fit, F_eulV),
    'Euler det on Z vs truncated Hadamard': rel(F_eul, F_had)}
# zero geometry
zf = np.sort(1 / alw[np.abs(alw) > 1e-9]); zh = np.sort(np.concatenate([1 / g_eta[:40], -1 / g_eta[:40]]))
Fout['zeros'] = dict(det_fit='real, u = 1/alpha: %d zeros in [%.3f, %.3f]' % (len(zf), zf.min(), zf.max()),
                     hadamard='real, u = +-1/gamma: [%.3f, %.3f]' % (zh.min(), zh.max()),
                     euler='complex, |u| = 2^{-1/2} = 0.7071 for every cusp form (Ramanujan): max ||u|-0.7071| = %.2e' % (
                         max(abs(abs(r) - 2 ** -0.5) for l2 in lamq[2][Zi] for r in np.roots([2, -l2, 1]))))
pairs = []
for a in alw:
    if abs(a) > 1e-6: pairs.append(float(np.min(np.abs(np.abs(a) - g_eta))))
Fout['A_fit eigenvalues vs nearest zero (|alpha| - gamma), max over atoms with mass'] = float(max(pairs)) if pairs else None
R['F'] = Fout
log("F %s" % Fout)
R['seconds'] = time.time() - T0
json.dump(R, open(os.path.join(HERE, "hg_%d.json" % p), "w"), indent=1, default=str)
log("wrote hg_%d.json" % p)
