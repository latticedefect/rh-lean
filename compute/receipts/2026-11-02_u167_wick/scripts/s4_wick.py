"""u167_wick step 4a-4c: Krein (Wick) doubles on photon-free windows at level 167.
W-harness copied from compute/sage/cand_theta/cand_theta.py (itself from edge_scan.py); basis Phi_j, window Gram = I.
Conventions (repo coordinates, see data/s1_log.txt): V = R^15, T_n = B(n)^T on column vectors, Brandt metric N = diag(w/6),
photon H = m = 6/w (N-norm^2 83), <H,u>_N = sum(u), P_H u = H sum(u)/83.
  -B_L^Br(u,v) = u^T N v - 2 sum(u) sum(v)/83     (Brandt metric, photon +, cusp -)
  -B_L^rep(u,v) = -u^T Kz v,  Kz = 11^T - 3D + B(2) D   (the repo's L167.BH, Hodge form)
Usage: sage -python s4_wick.py   (from the repo root)"""
import sys, json, math, time
import numpy as np
from scipy.special import psi, eval_jacobi
from scipy.optimize import nnls
from scipy.linalg import eigh
D = 'compute/receipts/2026-11-02_u167_wick/data/'
d = json.load(open(D + 'brandt167_repo_order.json'))
w = np.array(d['w'], float); m = 6.0 / w; N = np.diag(w / 6.0); Ns = np.sqrt(np.diag(N)); h = 15
Bn = {int(n): np.array(v, float) for n, v in d['B'].items()}
Tn = {n: Bn[n].T for n in Bn}
one = np.ones(15)
Kz = np.outer(one, one) - 3 * np.diag(w) + Bn[2] @ np.diag(w)
assert np.allclose(Kz, Kz.T)
P2 = np.argsort(np.array(d['perm_sage_to_repo']))      # P2[c] = repo index of Sage class c  (cand_theta used Sage class 0)
sage0 = int(np.where(np.array(d['perm_sage_to_repo']) == 0)[0][0])
S2 = (Ns[:, None] * Tn[2]) / Ns[None, :]
ev, EV = np.linalg.eigh((S2 + S2.T) / 2)               # orthonormal eigenvectors in sym coordinates; column 14 = photon
def a_f(n):
    Sn = (Ns[:, None] * Tn[n]) / Ns[None, :]; return np.diag(EV.T @ Sn @ EV).copy()
AF = {n: a_f(n) for n in range(1, 61)}
# step-3 frequencies
s3 = json.load(open(D + 's3_hecke.json')); TAUF = np.array([c['tau'][0] for c in s3['cusp']])   # all Im = 0 (checked in s3 output)
assert max(abs(c['tau'][1]) for c in s3['cusp']) < 1e-6
# ---------- W harness ----------
JMAX = 14; T = 300.0; GAM = [14.134725, 21.022040, 25.010858]
def vm(n):
    for p in range(2, n + 1):
        if n % p == 0:
            mm = n
            while mm % p == 0: mm //= p
            return math.log(p) if mm == 1 else 0.0
    return 0.0
def harness(x):
    a = math.log(x) / 2; NMAX = int(math.floor(x))
    xw, ww = np.polynomial.legendre.leggauss(2400); w_ = (xw + 1) / 2 * a; wts_w = ww / 2 * a
    xt, wt = np.polynomial.legendre.leggauss(60)
    tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
    u = w_ / a
    raw = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(JMAX)])
    nrm = np.sqrt(2 * (raw ** 2) @ wts_w); Phi = raw / nrm[:, None]
    Ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w_, tau))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    prime = np.zeros_like(tau)
    for n in range(2, NMAX + 1):
        if n < x:
            L = vm(n)
            if L: prime += L / math.sqrt(n) * np.cos(tau * math.log(n))
    M0 = 2 * (Phi * wts_w) @ np.cosh(w_ / 2)
    A = (Ghat * (wts_t * k)) @ Ghat.T / math.pi + 2 * np.outer(M0, M0)
    B = (Ghat * (wts_t * (-2 * prime))) @ Ghat.T / math.pi
    def phi_at(pts):
        uu = np.asarray(pts, float) / a
        return np.array([(1 - uu ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, uu) for j in range(JMAX)]) / nrm[:, None]
    def ghat_at(taus): return 2 * (Phi * wts_w) @ np.cos(np.outer(w_, np.asarray(taus, float)))
    return dict(a=a, x=x, N=NMAX, W=A + B, M0=M0, phi_at=phi_at, ghat_at=ghat_at, gram_err=float(abs(2 * (Phi * wts_w) @ Phi.T - np.eye(JMAX)).max()))
def inertia(S, rel=1e-10):
    e = np.linalg.eigvalsh((S + S.T) / 2); tol = rel * max(abs(e).max(), 1e-300)
    return [int((e > tol).sum()), int((abs(e) <= tol).sum()), int((e < -tol).sum())]
def fit(WS, G):
    nW = np.linalg.norm(WS); gg = (G * G).sum()
    if gg == 0: return dict(s=0.0, r=1.0, r_plus=1.0)
    s = float((WS * G).sum() / gg)
    return dict(s=s, r=float(np.linalg.norm(WS - s * G) / nW), r_plus=float(np.linalg.norm(WS - max(s, 0) * G) / nW))
def geneig(WS, G):
    """generalized eigenvalues of (W_S, G_S) on range(G_S) for PSD G_S; None if G_S has negative part"""
    e, V = np.linalg.eigh((G + G.T) / 2); tol = 1e-10 * abs(e).max()
    if (e < -tol).any(): return None
    k = e > tol
    if not k.any(): return None
    Gm = V[:, k] / np.sqrt(e[k]); M = Gm.T @ WS @ Gm
    g = np.linalg.eigvalsh((M + M.T) / 2); return [float(g.min()), float(g.max()), int(k.sum())]
def controls(WS, G, rng_seed=0, n=20):
    Jp = WS.shape[0]; res = {}
    pd, ind = [], []
    for sd in range(n):
        rs = np.random.RandomState(1000 * rng_seed + sd)
        X = rs.randn(Jp, Jp); R = X @ X.T; pd.append(fit(WS, R)['r_plus'])
        sig = inertia(G); npos, nneg = sig[0], sig[2]
        Q, _ = np.linalg.qr(rs.randn(Jp, Jp)); dd = np.abs(rs.randn(Jp)); sg = np.zeros(Jp)
        sg[:npos] = 1; sg[npos:npos + nneg] = -1
        if npos + nneg == 0: sg[:] = 1
        Rind = (Q * (sg * dd)) @ Q.T; ind.append(fit(WS, Rind)['r_plus'])
    return dict(pd_median=float(np.median(pd)), pd_min=float(min(pd)), pd_p5=float(np.percentile(pd, 5)),
                ind_median=float(np.median(ind)), ind_min=float(min(ind)), ind_p5=float(np.percentile(ind, 5)))
def Zbasis(M0, J):
    u, s, vt = np.linalg.svd(M0[None, :J]); return vt[1:].T          # J x (J-1), orthonormal, M0 . Z = 0
def theta_U(hz, e):
    ns = np.arange(1, hz['N'] + 1); P = hz['phi_at'](0.5 * np.log(ns)) * (ns ** -0.5)[None, :]    # (JMAX, #n)
    TE = np.stack([Tn[n] @ e for n in ns], axis=1)                                                   # (15, #n)
    return TE @ P.T                                                                                   # (15, JMAX)
def gram_BrL(U): ph = one @ U; return U.T @ N @ U - 2 * np.outer(ph, ph) / 83.0
def gram_rep(U): return -U.T @ Kz @ U
def proj_cusp(e): return e - m * (one @ e) / 83.0
res = {'meta': {'JS': [6, 10, 14], 'levels': [2.99, 7.39, 20.09], 'sage_class0_in_repo_index': sage0, 'tau_f': TAUF.tolist()}, 'levels': {}}
t0 = time.time()
rows = []
for x in res['meta']['levels']:
    hz = harness(x); W = hz['W']; M0 = hz['M0']; L = {}
    gz = hz['ghat_at'](TAUF)                                   # (JMAX, 14) g-hat_j(tau_f)
    gz_ph = hz['ghat_at']([0.0])                               # unused placeholder
    for J in res['meta']['JS']:
        Z = Zbasis(M0, J); WS = Z.T @ W[:J, :J] @ Z; R = {}
        R['W_S'] = dict(inertia=inertia(WS), lam_min=float(np.linalg.eigvalsh(WS)[0]), lam_max=float(np.linalg.eigvalsh(WS)[-1]))
        def run(name, Gfull, with_geneig=True, ctrl=True):
            GS = Z.T @ Gfull[:J, :J] @ Z; f = fit(WS, GS); f['inertia_G'] = inertia(GS); f['inertia_res'] = inertia(WS - f['s'] * GS)
            if with_geneig: f['geneig'] = geneig(WS, GS)
            if ctrl: f['ctrl'] = controls(WS, GS)
            R[name] = f; return f
        # K0 baseline: cand_theta T2 (Sage class 0 projected to the cusp), Brandt-metric Krein form
        e0 = proj_cusp(np.eye(15)[sage0]); U0 = theta_U(hz, e0)
        K0 = run('K0_sage0_BrL', gram_BrL(U0)); run('K0_sage0_rep', gram_rep(U0))
        # positive Gram (cand_theta) for the identity check:  e^T-cusp: U^T N U on the cusp vector
        Gpos = U0.T @ N @ U0
        R['K0_equals_positive_gram_maxdiff'] = float(abs(Z.T @ (gram_BrL(U0) - Gpos)[:J, :J] @ Z).max())
        # K0 over all 15 classes
        rr, rr_rep = [], []
        for i in range(15):
            Ui = theta_U(hz, proj_cusp(np.eye(15)[i]))
            rr.append(run('tmp', gram_BrL(Ui), False, False)['r_plus']); rr_rep.append(run('tmp', gram_rep(Ui), False, False)['r_plus'])
        R.pop('tmp'); R['K0_all15_BrL_rplus'] = [float(min(rr)), float(np.median(rr)), float(max(rr))]; R['K0_all15_rep_rplus'] = [float(min(rr_rep)), float(np.median(rr_rep)), float(max(rr_rep))]
        # K1 aligned: photon coefficient kappa*M0(g) on H-hat; on S identical to K0.
        kap = 1.0; Hh = m / math.sqrt(83.0)
        U1 = U0 + np.outer(Hh, kap * M0)                      # (15, JMAX) ; note photon coordinate of U1 g = kap M0(g) |H|... (sum(Hh)=83/sqrt83)
        K1 = run('K1_aligned_BrL', gram_BrL(U1), True, False)
        R['K1_vs_K0_maxdiff_on_S'] = float(abs(Z.T @ (gram_BrL(U1) - gram_BrL(U0))[:J, :J] @ Z).max())
        if J == 14:   # full-window two-parameter fit  W ~ s G_cusp - t' m m^T (t' = Krein photon coefficient; W has +2 M0^2)
            Gc = (U0.T @ N @ U0)[:J, :J]; Mm = np.outer(M0, M0)[:J, :J]
            Xs = np.stack([Gc.ravel(), Mm.ravel()], axis=1); coef, *_ = np.linalg.lstsq(Xs, W[:J, :J].ravel(), rcond=None)
            R['K1_full_window_fit'] = dict(s=float(coef[0]), pole_coef=float(coef[1]), r=float(np.linalg.norm(W[:J, :J].ravel() - Xs @ coef) / np.linalg.norm(W[:J, :J])), krein_sign_pole_coef='negative')
        # K2 unaligned light: raw class vectors e_i (with their own photon part), H, and mean class
        k2 = []; k2rep = []
        for i in range(15):
            Ui = theta_U(hz, np.eye(15)[i]); k2.append(run('tmp', gram_BrL(Ui), False, False)['r_plus']); k2rep.append(run('tmp', gram_rep(Ui), False, False)['r_plus'])
        R.pop('tmp')
        R['K2_unaligned_all15_BrL_rplus'] = [float(min(k2)), float(np.median(k2)), float(max(k2))]; R['K2_unaligned_all15_rep_rplus'] = [float(min(k2rep)), float(np.median(k2rep)), float(max(k2rep))]
        iK = int(np.argmin(k2)); run('K2_unaligned_best_class_BrL', gram_BrL(theta_U(hz, np.eye(15)[iK])), True, True); R['K2_best_class'] = iK
        run('K2_unaligned_mean_class_BrL', gram_BrL(theta_U(hz, one / 15.0)), True, True)
        run('K2_pure_photon_H', gram_BrL(theta_U(hz, m)), True, True)
        # K3 spectral: U g = sum_f c_f g-hat(tau_f) f   with tau_f the Hecke-forced frequency (step 3)
        V = EV[:, :14]                                           # cusp eigenvectors in sym coordinates (columns); photon is column 14
        gzJ = gz[:J, :]                                          # (J, 14)
        def gram_spec(c2): return (gzJ * c2[None, :]) @ gzJ.T
        Zg = Z.T
        c2avg = np.full(14, 1.0 / 15.0)
        run3 = lambda name, c2, ctrl=True: R.__setitem__(name, dict(**fit(WS, Zg @ gram_spec(c2) @ Z), ctrl=controls(WS, Zg @ gram_spec(c2) @ Z) if ctrl else None))
        run3('K3_avg_weights', c2avg)
        k3 = []
        for i in range(15):
            c2 = (EV[i, :14]) ** 2; k3.append(fit(WS, Zg @ gram_spec(c2) @ Z)['r_plus'])
        R['K3_per_class_rplus'] = [float(min(k3)), float(np.median(k3)), float(max(k3))]
        # control for the per-class K3: same construction (class weights EV[i,f]^2) at 14 RANDOM frequencies in [0,80]; statistic = min over the 15 classes of r_plus
        rsK = np.random.RandomState(11); mins = []
        for _ in range(300):
            gr = hz['ghat_at'](rsK.uniform(0, 80, 14))[:J, :]
            mins.append(min(fit(WS, Zg @ ((gr * (EV[i, :14] ** 2)[None, :]) @ gr.T) @ Z)['r_plus'] for i in range(15)))
        R['K3_per_class_min_random_tau'] = dict(observed_min=float(min(k3)), random_median=float(np.median(mins)), random_p5=float(np.percentile(mins, 5)), random_min=float(min(mins)),
                                                frac_random_le_observed=float((np.array(mins) <= min(k3)).mean()))
        # K3 oracle: NNLS on 14 weights at tau_f vs random tau
        iu = np.triu_indices(J - 1)
        def oracle(taus, WS=WS):
            g = hz['ghat_at'](taus)[:J, :]; cols = [(Zg @ np.outer(g[:, k], g[:, k]) @ Z)[iu] for k in range(g.shape[1])]
            Amat = np.stack(cols, axis=1); b = WS[iu]; wt = np.where(iu[0] == iu[1], 1.0, math.sqrt(2.0))   # Frobenius weights
            c, rn = nnls(Amat * wt[:, None], b * wt); return float(np.linalg.norm((Amat @ c - b) * wt) / np.linalg.norm(WS)), c
        ro, co = oracle(TAUF); R['K3_oracle_tau_f'] = dict(r=ro, nnz=int((co > 1e-12 * co.max()).sum()), max_over_mean=float(co.max() / co.mean()))
        for lo, hi, nm in ((0, 30, 'K3_oracle_random_tau_0_30'), (0, 80, 'K3_oracle_random_tau_0_80')):
            rs = np.random.RandomState(7); vals = [oracle(rs.uniform(lo, hi, 14))[0] for _ in range(200)]
            R[nm] = dict(median=float(np.median(vals)), p5=float(np.percentile(vals, 5)), min=float(min(vals)))
        L['J%d' % J] = R
        print('x=%.2f J=%2d  K0(sage0) r=%.4f r+=%.4f | K0 all15 r+ %s | K2 all15 %s | K3avg r+ %.4f | K3 oracle(tau_f) %.4f vs random[0,30] med %.4f p5 %.4f, [0,80] med %.4f | ctrl PD med %.3f IND med %.3f  (%.0fs)' % (
            x, J, K0['r'], K0['r_plus'], np.round(R['K0_all15_BrL_rplus'], 3), np.round(R['K2_unaligned_all15_BrL_rplus'], 3), R['K3_avg_weights']['r_plus'],
            ro, R['K3_oracle_random_tau_0_30']['median'], R['K3_oracle_random_tau_0_30']['p5'], R['K3_oracle_random_tau_0_80']['median'], K0['ctrl']['pd_median'], K0['ctrl']['ind_median'], time.time() - t0), flush=True)
    L['harness'] = dict(a=hz['a'], N=hz['N'], gram_err=hz['gram_err'], W_symm_err=float(abs(W - W.T).max()))
    res['levels'][str(x)] = L
    json.dump(res, open(D + 's4_wick.json', 'w'), indent=1)
res['secs'] = round(time.time() - t0, 1); json.dump(res, open(D + 's4_wick.json', 'w'), indent=1)
