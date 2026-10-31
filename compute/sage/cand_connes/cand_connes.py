"""cand_connes (registered: compute/receipts/2026-10-30_cand_connes/proposal.md).
Connes's semilocal Sonin double ||S_Lam U(g)^*||_HS^2 on the window basis, against Weil's window form W_x.
Usage: sage -python cand_connes.py check <out.json>      (V0, V1 validations)
       sage -python cand_connes.py level <a> <out.json>  (one level, cutoffs log Lam in LS)"""
import sys, json, math, time
import numpy as np
from scipy.special import psi, eval_jacobi, loggamma, eval_legendre
from scipy.linalg import eigh
t0 = time.time()
GAM = [14.134725, 21.022040, 25.010858, 30.424876, 32.935062]
LS = [-0.5, -0.25, 0.0, 0.25, 0.5]
NL = 32
def primes_below(x): return [p for p in range(2, int(math.ceil(x))) if p < x and all(p % q for q in range(2, int(p ** .5) + 1))]

# ---- window form: copied from compute/sage/ground_state/edge_scan.py (same basis, grids, A, B) ----
def window_form(A_, J, use_primes=True):
    T = 300.0
    X = math.exp(2 * A_); NMAX = int(math.floor(X))
    def vm(n):
        for p in range(2, n + 1):
            if n % p == 0:
                m = n
                while m % p == 0: m //= p
                return math.log(p) if m == 1 else 0.0
        return 0.0
    xw, ww = np.polynomial.legendre.leggauss(2400); w = (xw + 1) / 2 * A_; wts_w = ww / 2 * A_
    xt, wt = np.polynomial.legendre.leggauss(60)
    tau = np.concatenate([u + (xt + 1) / 2 for u in range(int(T))]); wts_t = np.tile(wt / 2, int(T))
    u = w / A_
    Phi = np.array([(1 - u ** 2) ** 4 * eval_jacobi(2 * j, 8, 8, u) for j in range(J)])
    Phi = Phi / np.sqrt(2 * (Phi ** 2) @ wts_w)[:, None]
    Gram = 2 * (Phi * wts_w) @ Phi.T
    Ghat = 2 * (Phi * wts_w) @ np.cos(np.outer(w, tau))
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    prime = np.zeros_like(tau)
    if use_primes:
        for n in range(2, NMAX + 1):
            if n < X:
                L = vm(n)
                if L: prime += L / math.sqrt(n) * np.cos(tau * math.log(n))
    M0 = 2 * (Phi * wts_w) @ np.cosh(w / 2)
    A = (Ghat * (wts_t * k)) @ Ghat.T / math.pi + 2 * np.outer(M0, M0)
    B = (Ghat * (wts_t * (-2 * prime))) @ Ghat.T / math.pi
    g0 = 2 * (Phi * wts_w) @ np.ones_like(w)
    return dict(Phi=Phi, w=w, wts_w=wts_w, tau=tau, wts_t=wts_t, Gram=Gram, Ghat=Ghat, M0=M0, A=A, B=B, W=A + B, g0=g0)

# ---- semilocal model ----
def eiTheta(t, S):
    """gamma_S(1/2 - it) = prod_v L_v(1/2+it)/L_v(1/2-it) = exp(i Theta_S(t))."""
    ph = np.exp(-1j * t * math.log(math.pi) + 2j * loggamma(0.25 + 0.5j * t).imag)
    for p in S:
        ph = ph * (1 - p ** (-0.5 + 1j * t)) / (1 - p ** (-0.5 - 1j * t))
    return ph
def beta(t, Lam, nl=NL):
    """Mellin transform at 1/2+it of sqrt((4m+1)/Lam) P_{2m}(u/Lam) on [0, Lam]."""
    z = 0.5 + 1j * t; mu = z - 1
    out = np.empty((nl, len(t)), dtype=complex)
    for m in range(nl):
        lg = 0.5 * math.log(math.pi) - (mu + 1) * math.log(2) + loggamma(1 + mu) - loggamma(1 + mu / 2 - m) - loggamma(1.5 + mu / 2 + m)
        out[m] = math.sqrt((4 * m + 1) / Lam) * np.exp(z * math.log(Lam) + lg)
    return out
def Cmatrix(Lam, S, T=4000, nper=60, chunk=200):
    xt, wt = np.polynomial.legendre.leggauss(nper)
    C = np.zeros((NL, NL))
    for c0 in range(0, T, chunk):
        t = np.concatenate([u + (xt + 1) / 2 for u in range(c0, c0 + chunk)]); wts = np.tile(wt / 2, chunk)
        b = beta(t, Lam); ph = np.conj(eiTheta(t, S))
        C += ((b * (wts * ph)) @ b.T).real / math.pi
    return C
def hat_nodes(R1, dr=0.0125, R=32.0, drmax=0.25):
    """r-nodes: uniform dr on [0, R1], then spacing growing by 3% per node up to drmax, to R."""
    r = list(np.arange(0, R1 + 1e-12, dr)); d = dr
    while r[-1] < R:
        d = min(d * 1.03, drmax); r.append(r[-1] + d)
    return np.array(r)
def _up(a, b, t):   # int_a^b (r-a)/(b-a) e^{-itr} dr
    al = 1j * t; D = b - a; x = al * D
    with np.errstate(invalid='ignore', divide='ignore'):
        v = np.where(np.abs(x) < 1e-4, D * (0.5 - x / 3 + x ** 2 / 8), (1 - np.exp(-x) * (1 + x)) / (al ** 2 * D))
    return np.exp(-al * a) * v
def _down(b, c, t):  # int_b^c (c-r)/(c-b) e^{-itr} dr
    al = 1j * t; D = c - b; x = al * D
    with np.errstate(invalid='ignore', divide='ignore'):
        v = np.where(np.abs(x) < 1e-4, D * (0.5 - x / 6 + x ** 2 / 24), (1 - np.exp(-x)) / al - (1 - np.exp(-x) * (1 + x)) / (al ** 2 * D))
    return np.exp(-al * b) * v
def hat_ft(t, r):
    """FTs int h_j(r) e^{-itr} dr of the hat basis on nodes r (j = 0: half-hat at r = 0 with value 1; last node: value 0)."""
    N = len(r) - 1; out = np.empty((N, len(t)), dtype=complex)
    out[0] = _down(r[0], r[1], t)
    for j in range(1, N): out[j] = _up(r[j - 1], r[j], t) + _down(r[j], r[j + 1], t)
    return out
def hat_overlap(r):
    N = len(r) - 1; d = np.diff(r); O = np.zeros((N, N)); O[0, 0] = d[0] / 3
    for j in range(1, N): O[j, j] = (d[j - 1] + d[j]) / 3
    for j in range(N - 1): O[j, j + 1] = O[j + 1, j] = d[j] / 6
    return O
def sonin_density_hat(Lam, S, tau, r, T=1200, nper=48, chunk=50, eps_cut=0.0):
    """Same as sonin_density in the hat basis (x^{-1/2} h_j(log(Lam/x)) on [0, Lam]); states with 1 - mu^2 < eps_cut
    (deep in P ^ P-hat, localised away from the edge) are given d_n = 0 (count reported)."""
    N = len(r) - 1
    xt, wt = np.polynomial.legendre.leggauss(nper)
    C = np.zeros((N, N))
    for c0 in range(0, T, chunk):
        t = np.concatenate([u + (xt + 1) / 2 for u in range(c0, c0 + chunk)]); wts = np.tile(wt / 2, chunk)
        b = hat_ft(t, r) * np.exp(1j * t * math.log(Lam))[None, :]
        ph = np.conj(eiTheta(t, S))
        C += ((b * (wts * ph)) @ b.T).real / math.pi
    C = (C + C.T) / 2; O = hat_overlap(r)
    mu, U = eigh(C, O)
    keep = np.abs(mu) > 1e-9
    deep = keep & (1 - mu ** 2 < eps_cut)
    use = keep & ~deep
    bt = hat_ft(tau, r) * np.exp(1j * tau * math.log(Lam))[None, :]
    psit = U[:, use].T @ bt; ph = eiTheta(tau, S); mu_u = mu[use]
    h = np.zeros_like(tau)
    for n in range(len(mu_u)):
        h += 2 * mu_u[n] / (1 - mu_u[n] ** 2) * ((ph * np.conj(psit[n]) ** 2).real - mu_u[n] * np.abs(psit[n]) ** 2)
    return h, mu, {'N': N, 'n_kept': int(keep.sum()), 'n_deep_zeroed': int(deep.sum()), 'n_used': int(use.sum()),
                   'min_1_minus_mu2': float((1 - mu[keep] ** 2).min())}
def sonin_density_hat2(Lam, S, tau, r, T=1200, nper=48, chunk=50):
    """FAILED validation V2b (E differs from the Legendre result by 0.8 at S = {inf}); not used. Stable form (pass 2): h(t) = sum_n |psi~_n(t)|^2 - |chi~_n(t)|^2, chi_n = (1-P)F_S psi_n / norm computed directly
    as the Galerkin projection onto a hat basis u^{-1/2} h_k(log(u/Lam)) on u > Lam (D = <f_k, F_S e_n>), so no division
    by 1 - mu^2.  Uses F_S^2 = 1 (gamma_S(z) gamma_S(1-z) = 1): phi_n = F_S psi_n, |phi~_n| = |psi~_n|."""
    N = len(r) - 1
    xt, wt = np.polynomial.legendre.leggauss(nper)
    C = np.zeros((N, N)); D = np.zeros((N, N))
    for c0 in range(0, T, chunk):
        t = np.concatenate([u + (xt + 1) / 2 for u in range(c0, c0 + chunk)]); wts = np.tile(wt / 2, chunk)
        lam = np.exp(1j * t * math.log(Lam))[None, :]
        b = hat_ft(t, r) * lam; f = hat_ft(-t, r) * lam
        ph = np.conj(eiTheta(t, S)) * wts
        C += ((b * ph) @ b.T).real / math.pi
        D += ((f * ph) @ b.T).real / math.pi
    C = (C + C.T) / 2; O = hat_overlap(r)
    mu, U = eigh(C, O)
    keep = np.abs(mu) > 1e-9
    Y = np.linalg.solve(O, D @ U[:, keep]); ny2 = np.einsum('kn,kl,ln->n', Y, O, Y)
    lam = np.exp(1j * tau * math.log(Lam))[None, :]
    psit = U[:, keep].T @ (hat_ft(tau, r) * lam)
    chit = (Y / np.sqrt(1 - mu[keep] ** 2)).T @ (hat_ft(-tau, r) * lam)  # exact norm of (1-P)phi_n; the basis misses only t > ~250
    h = (np.abs(psit) ** 2 - np.abs(chit) ** 2).sum(axis=0)
    ratio = ny2 / (1 - mu[keep] ** 2)
    sig = np.abs(mu[keep]) > 1e-3
    return h, mu, {'N': N, 'n_kept': int(keep.sum()), 'min_1_minus_mu2': float((1 - mu[keep] ** 2).min()),
                   'leak_norm_ratio_min': float(ratio[sig].min()), 'leak_norm_ratio_max': float(ratio[sig].max())}
def sonin_density(Lam, S, tau):
    """h(t): E_prol = (1/pi) int_0^inf ghat_i ghat_j h dt.  Returns h, mu, C."""
    C = Cmatrix(Lam, S); C = (C + C.T) / 2
    mu, U = eigh(C)
    bt = beta(tau, Lam); psit = U.T @ bt  # psi~_n(t)
    ph = eiTheta(tau, S)
    h = np.zeros_like(tau)
    for n in range(NL):
        h += 2 * mu[n] / (1 - mu[n] ** 2) * ((ph * np.conj(psit[n]) ** 2).real - mu[n] * np.abs(psit[n]) ** 2)
    return h, mu, C
def thetaprime(tau, S):
    k = psi(0.25 + 0.5j * tau).real - math.log(math.pi)
    pr = np.zeros_like(tau)
    for p in S:
        for m in range(1, 200):
            c = math.log(p) * p ** (-m / 2)
            if c < 1e-18: break
            pr += c * np.cos(m * tau * math.log(p))
    return k - 2 * pr
def gen_eigs(Mx, G, n=5): return eigh((Mx + Mx.T) / 2, G, eigvals_only=True)[:n]
def zeros_of(c, wf, hi=60.0, step=0.01):
    t = np.arange(0.005, hi, step)
    gh = (2 * (wf['Phi'] * wf['wts_w']) @ np.cos(np.outer(wf['w'], t))).T @ c
    zs = []
    for i in range(len(t) - 1):
        if gh[i] * gh[i + 1] < 0:
            zs.append(float(t[i] - gh[i] * (t[i + 1] - t[i]) / (gh[i + 1] - gh[i])))
    return zs

mode = sys.argv[1]
if mode == 'check':
    OUT = sys.argv[2]; res = {}
    # V0: S = {infinity}: C against direct quadrature of the kernel 2cos(2 pi x y) on [0, Lam]^2
    for Lam in (1.0, math.exp(0.5)):
        C = Cmatrix(Lam, [])
        xq, wq = np.polynomial.legendre.leggauss(400); xq = (xq + 1) / 2 * Lam; wq = wq / 2 * Lam
        Bq = np.array([math.sqrt((4 * m + 1) / Lam) * eval_legendre(2 * m, xq / Lam) for m in range(NL)])
        Cd = (Bq * wq) @ (2 * np.cos(2 * math.pi * np.outer(xq, xq))) @ (Bq * wq).T
        res['V0_Lam%.4f' % Lam] = {'max_abs_diff': float(np.abs(C - Cd).max()), 'max_abs_C': float(np.abs(Cd).max()),
                                   'lambda_top': sorted((np.linalg.eigvalsh(Cd) ** 2).tolist())[::-1][:8]}
        print('V0', Lam, res['V0_Lam%.4f' % Lam]['max_abs_diff'], flush=True)
    # V1: [CC20] at S = {infinity}, Lam = 1, a = log 2 / 2
    a = math.log(2) / 2; J = int(40 + 30 * a)
    wf = window_form(a, J, use_primes=False)
    h, mu, C = sonin_density(1.0, [], wf['tau'])
    E = (wf['Ghat'] * (wf['wts_t'] * h)) @ wf['Ghat'].T / math.pi
    R = E - 2 * np.outer(wf['M0'], wf['M0'])
    sig = thetaprime(wf['tau'], []) + h
    Gc = wf['W'] + R
    # subspace {M0 = 0}, {M0 = 0, g0 = 0} in the Gram metric
    def restrict(cons):
        Q, _ = np.linalg.qr(np.array(cons).T, mode='complete'); N = Q[:, len(cons):]
        return N
    N1 = restrict([wf['M0']]); N2 = restrict([wf['M0'], wf['g0']])
    lmaxR2 = float(eigh(N2.T @ R @ N2, N2.T @ wf['Gram'] @ N2, eigvals_only=True)[-1])
    def lmax_c(c):
        Rc = R - c * np.outer(wf['g0'], wf['g0'])
        return eigh(N1.T @ Rc @ N1, N1.T @ wf['Gram'] @ N1, eigvals_only=True)[-1]
    lo, hi = 0.0, 1e4
    if lmax_c(hi) > 1e-12: cmin = None
    else:
        for _ in range(80):
            mid = (lo + hi) / 2
            if lmax_c(mid) > 1e-12: lo = mid
            else: hi = mid
        cmin = hi
    res['V1'] = {'a': a, 'J': J, 'mu': mu.tolist(), 'lmax_R_on_M0_g0_zero': lmaxR2, 'c_min': cmin,
                 'lmin_Gcand': float(gen_eigs(Gc, wf['Gram'], 1)[0]), 'sigma_min': float(sig.min()),
                 'sigma_argmin_t': float(wf['tau'][np.argmin(sig)]), 'W_eigs': gen_eigs(wf['W'], wf['Gram']).tolist(),
                 'Gcand_eigs': gen_eigs(Gc, wf['Gram']).tolist(), 'secs': round(time.time() - t0, 1)}
    print('V1', json.dumps(res['V1']), flush=True)
    # V2: hat basis (used for the levels) against the Legendre basis, S = {infinity}, Lam = 1, same windows
    hH, muH, info = sonin_density_hat(1.0, [], wf['tau'], hat_nodes(4.0))
    EH = (wf['Ghat'] * (wf['wts_t'] * hH)) @ wf['Ghat'].T / math.pi
    res['V2'] = {'info': info, 'E_rel_diff_hat_vs_legendre': float(np.linalg.norm(EH - E) / np.linalg.norm(E)),
                 'sigma_max_abs_diff': float(np.abs(hH - h).max()), 'mu_top_hat': sorted(np.abs(muH).tolist())[::-1][:6],
                 'mu_top_legendre': sorted(np.abs(mu).tolist())[::-1][:6]}
    print('V2', json.dumps(res['V2']), flush=True)
    hH2, muH2, info2 = sonin_density_hat2(1.0, [], wf['tau'], hat_nodes(4.0))
    EH2 = (wf['Ghat'] * (wf['wts_t'] * hH2)) @ wf['Ghat'].T / math.pi
    res['V2b'] = {'info': info2, 'E_rel_diff_hat2_vs_legendre': float(np.linalg.norm(EH2 - E) / np.linalg.norm(E)),
                  'sigma_max_abs_diff': float(np.abs(hH2 - h).max())}
    print('V2b', json.dumps(res['V2b']), flush=True)
    json.dump(res, open(OUT, 'w'), indent=1)
elif mode == 'level':
    a = float(sys.argv[2]); OUT = sys.argv[3]
    TC = int(sys.argv[4]) if len(sys.argv) > 4 else 1200
    if len(sys.argv) > 5: LS = [float(v) for v in sys.argv[5].split(',')]
    RMAX = float(sys.argv[6]) if len(sys.argv) > 6 else 32.0; NPER = int(sys.argv[7]) if len(sys.argv) > 7 else 48
    x = math.exp(2 * a); J = int(40 + 30 * a); S = primes_below(x)
    wf = window_form(a, J)
    W, G = wf['W'], wf['Gram']; nW = np.linalg.norm(W)
    th = thetaprime(wf['tau'], S)
    # identity check: (1/pi) int ghat^2 Theta_S' + 2 M0 M0^T == W
    Wmodel = (wf['Ghat'] * (wf['wts_t'] * th)) @ wf['Ghat'].T / math.pi + 2 * np.outer(wf['M0'], wf['M0'])
    res = {'a': a, 'x': x, 'J': J, 'S': S, 'W_model_rel_diff': float(np.linalg.norm(Wmodel - W) / nW),
           'W_eigs': gen_eigs(W, G).tolist(), 'W_ground_zeros': None, 'cutoffs': []}
    ew, vw = eigh((W + W.T) / 2, G); res['W_ground_zeros'] = zeros_of(vw[:, 0], wf)[:6]
    tf = np.linspace(0, 1200, 600001); depth = 2 * max(LS) - thetaprime(tf, S).min()
    nodes = hat_nodes(depth + 2.0, R=RMAX); res['hat'] = {'R1': depth + 2.0, 'N': len(nodes) - 1, 'R': float(nodes[-1]), 'T': TC, 'nper': NPER}
    for L in LS:
        Lam = math.exp(L)
        h, mu, info = sonin_density_hat(Lam, S, wf['tau'], nodes, T=TC, nper=NPER)
        E = (wf['Ghat'] * (wf['wts_t'] * h)) @ wf['Ghat'].T / math.pi
        R = -2 * L * G - 2 * np.outer(wf['M0'], wf['M0']) + E
        Gc = W + R
        sig = th - 2 * L + h
        ec, vc = eigh((Gc + Gc.T) / 2, G)
        zs = zeros_of(vc[:, 0], wf)
        out = {'logLam': L, 'basis_info': info, 'mu_abs_desc': sorted(np.abs(mu).tolist())[::-1][:12], 'resid_rel_frob': float(np.linalg.norm(R) / nW),
               'resid_rel_frob_on_M0_zero': None, 'Gcand_eigs': ec[:5].tolist(), 'Gcand_lmin': float(ec[0]),
               'sigma_min': float(sig.min()), 'sigma_argmin_t': float(wf['tau'][np.argmin(sig)]),
               'ground_zeros': zs[:6], 'dist_to_gamma': [min([abs(z - g) for z in zs], default=None) for g in GAM[:3]]}
        hsc = np.maximum(2 * L - th, 0) - 2 * L   # semiclassical sigma - Theta' = (Theta' - 2L)_+ - Theta'
        Rsc = (wf['Ghat'] * (wf['wts_t'] * hsc)) @ wf['Ghat'].T / math.pi - 2 * np.outer(wf['M0'], wf['M0'])
        out['semiclassical_resid_rel_frob'] = float(np.linalg.norm(Rsc) / nW)
        out['checks_pass'] = bool(out['sigma_min'] > -1e-3 and out['Gcand_lmin'] > -1e-8)
        Q, _ = np.linalg.qr(wf['M0'][:, None], mode='complete'); N = Q[:, 1:]
        out['resid_rel_frob_on_M0_zero'] = float(np.linalg.norm(N.T @ R @ N) / np.linalg.norm(N.T @ W @ N))
        res['cutoffs'].append(out)
        print('x=%.2f logLam=%+.2f resid=%.3e (M0=0: %.3e; semiclassical %.3e) lmin(Gc)=%.3e sigma_min=%.3e checks=%s zeros=%s' % (
            x, L, out['resid_rel_frob'], out['resid_rel_frob_on_M0_zero'], out['semiclassical_resid_rel_frob'], out['Gcand_lmin'], out['sigma_min'], out['checks_pass'],
            [round(z, 4) for z in zs[:4]]), flush=True)
        json.dump(res, open(OUT, 'w'), indent=1)
    res['secs'] = round(time.time() - t0, 1); json.dump(res, open(OUT, 'w'), indent=1)
    print('done', res['secs'], 's', flush=True)
