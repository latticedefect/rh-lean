# fv_core.py -- exp_fricke_parity_v2 (2026-10-29). Spectral data of the eta row, odd-span targets, Gram fits.
# Run with `sage -python` (numpy). Everything is in the Hecke eigenbasis of the eta row's cyclic space: P = sum_f c_f phi_f,
# w_f = |c_f|^2; a vector F(T)P has Eichler Gram  sum_f w_f conj(F_i(f)) F_j(f); pencil (l = 2): weight w_f (8 - a_f(2)^2).
import json, math, os
import numpy as np

RC = "/Users/tomblackburn/Developer/rh-lean/compute/receipts/"
SCR = "/private/tmp/claude-501/-Users-tomblackburn-Developer-rh-lean/2508b358-1889-4c9f-96ac-75d5c781ca21/scratchpad/"
HG = SCR + "exp_hecke_generator/level_%d.npz"
WA = "/Users/tomblackburn/Developer/new-physics/research/bridge_2026-10/sage_2026-10-24/weight_aspect/brandt_decomp_%d.npz"
NOF = {1013: 9, 5003: 46, 20021: 185}
PR = [2, 3, 5, 7]


def spectral(p):
    """dict: w (eta row weights over cusp forms), a {q: a_f(q)}, eps (W sign, None at 20021), checks."""
    chk = {}
    if p in (1013, 5003):
        Z = np.load(HG % p)
        u = Z['u'].astype(float); us = np.sqrt(u); CM = sorted(int(x) for x in Z['CM']); Wp = Z['Wperm'].astype(int)
        H = len(u)
        S = {}
        for q in PR:
            M = Z['B%d' % q] @ np.diag(u)                      # B = M U^-1
            chk['M_%d symmetric (max asym)' % q] = float(np.max(np.abs(M - M.T)))
            S[q] = (M / us[None, :]) / us[:, None]
        A = S[2] + 0.318309886 * S[3] + 0.123456789 * S[5] + 0.0731 * S[7]
        ev, Zv = np.linalg.eigh((A + A.T) / 2)
        chk['min gap of the combined spectrum'] = float(np.min(np.diff(ev)))
        Wm = np.zeros((H, H)); Wm[Wp, np.arange(H)] = 1.0
        ph = (1 / us) / np.linalg.norm(1 / us); ip = int(np.argmax(np.abs(Zv.T @ ph)))
        cusp = [i for i in range(H) if i != ip]; Zc = Zv[:, cusp]
        a = {q: np.einsum('bi,bc,ci->i', Zc, S[q], Zc) for q in PR}
        chk['eigen residual max'] = float(max(np.max(np.linalg.norm(S[q] @ Zc - Zc * a[q][None, :], axis=0)) for q in PR))
        eps = np.einsum('bi,bc,ci->i', Zc, Wm, Zc)
        chk['max |eps| - 1'] = float(np.max(np.abs(np.abs(eps) - 1)))
        eps = np.sign(eps)
        P = np.zeros(H, complex); w3 = np.exp(2j * np.pi / 3)
        for k, x in enumerate(CM): P[x] = w3 ** k
        c = Zc.T @ (us * P); w = np.abs(c) ** 2
        chk['sum w_f'] = float(w.sum())
        chk['photon overlap |<1,P~>|'] = float(abs(np.sum(P)))
        for q in PR:   # completeness: P^* M_q P = sum w_f a_f(q)
            Mq = Z['B%d' % q] @ np.diag(u)
            chk['|P*M_%dP - sum w a| ' % q] = float(abs(np.vdot(P, Mq @ P) - np.sum(w * a[q])))
            chk['S(%d) = P*M P' % q] = float(np.real(np.vdot(P, Mq @ P)))
        return dict(w=w, a=a, eps=eps, chk=chk)
    Z = np.load(WA % p)
    prim = list(Z['primes'])
    a = {q: Z['aq'][:, prim.index(q)].copy() for q in PR}
    w = Z['w'].copy()
    chk['sum w_f'] = float(w.sum())
    big = w > 1e-12 * w.max()
    chk['max |a_f(q)|/2sqrt q on support'] = float(max(np.max(np.abs(a[q][big])) / (2 * math.sqrt(q)) for q in PR))
    return dict(w=w, a=a, eps=None, chk=chk)


def a_n(a, n):
    """a_f(n) for 7-smooth n by multiplicativity and the Hecke recursion (n coprime to p)."""
    out = np.ones_like(a[2])
    for q in PR:
        j = 0
        while n % q == 0: n //= q; j += 1
        if j:
            x0, x1 = np.ones_like(a[q]), a[q].copy()
            for _ in range(j - 1): x0, x1 = x1, a[q] * x1 - q * x0
            out = out * x1
    assert n == 1
    return out


def smooth(limit, emax=None):
    out = []
    for i in range(0, 40):
        for j in range(0, 30):
            for k in range(0, 20):
                for l in range(0, 20):
                    n = 2 ** i * 3 ** j * 5 ** k * 7 ** l
                    if n >= limit: break
                    if emax is None or max(i, j, k, l) <= emax: out.append(n)
    return sorted(out)


# ---------- targets: odd span, L^2-orthonormalised ----------
def mpmat(M): return np.array([[float(x) for x in r] for r in M])


def target_eta(N):
    d = json.load(open(RC + "2026-10-26_fricke_parity/data/fpw_%d.json" % N))['odd']
    A0 = mpmat(d['A0']); Q = mpmat(d['K108']) - mpmat(d['comb']['eta'])
    return Q, A0


def ortho(Q, A0):
    Li = np.linalg.inv(np.linalg.cholesky(A0))
    X = Li @ Q @ Li.T
    return (X + X.T) / 2, Li


def g_odd(N, x, nb=15):
    """g_k(x) = sin(2 pi k x / L) beta(x), k = 1..15 (fp_window_mp's odd span), x array -> (15, len x)."""
    L = math.log(N); L2 = L / 2; D = min(L / 4, 0.25)
    y = (L2 - np.abs(x)) / D
    b = np.zeros_like(y); inn = (y > 0) & (y < 1)
    e1 = np.exp(-1 / y[inn]); e2 = np.exp(-1 / (1 - y[inn])); b[inn] = e1 / (e1 + e2); b[y >= 1] = 1
    return np.array([np.sin(2 * math.pi * k * x / L) * b for k in range(1, nb + 1)])


# ---------- fits ----------
def free_fit(Tt, Fmat, mu, rtol=1e-12):
    """Best C^* G C ~ Tt with G = F^* diag(mu) F (mu >= 0). Returns d (analytic), rank, inertia of fit, explicit residual."""
    X = np.sqrt(np.maximum(mu, 0))[:, None] * Fmat
    sv = np.linalg.svd(X, compute_uv=False)
    r = int(np.sum(sv > rtol * sv[0]))
    tau, Qv = np.linalg.eigh(Tt); o = np.argsort(tau)[::-1]; tau, Qv = tau[o], Qv[:, o]
    keep = [i for i in range(len(tau)) if tau[i] > 0][:r]
    fit = (Qv[:, keep] * tau[keep]) @ Qv[:, keep].T
    d = float(np.linalg.norm(Tt - fit) / np.linalg.norm(Tt))
    # explicit construction (float check)
    U, s, Vh = np.linalg.svd(X, full_matrices=False)
    K = np.zeros((r, Tt.shape[0])); kk = min(r, len(keep))
    K[:kk] = (np.sqrt(tau[keep[:kk]])[:, None] * Qv[:, keep[:kk]].T)
    C = Vh[:r].conj().T @ (K / s[:r, None])
    G = X.conj().T @ X
    R = C.conj().T @ G @ C
    dexp = float(np.linalg.norm(Tt - R.real) / np.linalg.norm(Tt))
    ev = np.linalg.eigvalsh((R + R.conj().T) / 2)
    tol = 1e-9 * max(1.0, np.max(np.abs(ev)))
    inert = (int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol)))
    return dict(d=d, d_explicit=dexp, rank=r, m=Fmat.shape[1], inertia_fit=inert, sv_min_kept=float(s[r - 1] / s[0]))


def scalar_fit(Tt, Rt):
    nr = np.sum(Rt * Rt)
    if nr == 0: return 1.0, 0.0
    c = max(0.0, float(np.sum(Rt * Tt) / nr))
    return float(np.linalg.norm(Tt - c * Rt) / np.linalg.norm(Tt)), c
