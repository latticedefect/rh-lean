"""
joint_weil.py -- the joint Weil window form over the Brandt row family (2026-10-24).

Normalization (thesis, archimedean_payment_cluster.md section 1; script 162): window L = log N, g even, supported in
[-L/2, L/2] (so A_g = g * g~ is supported in |t| < L and the comb sees exactly n < N, where the Brandt row is exact),
  W_r(g_i * g~_j) = Pole_r[i,j] + Arch_r[i,j] - Comb_r[i,j]
  Pole[i,j] = 2 M0_i M0_j,  M0 = int g e^{-w/2}          (trivial row and cell trace only; one simple pole)
  Arch[i,j] = (1/pi) int_0^oo ghat_i ghat_j k_r(tau) dtau
  Comb[i,j] = 2 sum_{2<=n<N} Lambda_r(n) n^{-1/2} A_ij(log n),  A_ij(t) = int g_i(w) g_j(w+t) dw
Kernels: zeta (gate only): k(tau) = Re psi(1/4 + i tau/2) - log pi.
         both Brandt rows: k_108(tau) = 2 Re psi(1/2 + i tau) + log(108/(4 pi^2))   [Gamma_C(s), conductor 108;
         for the trivial row the conductor is 3 (zeta_K) x 4 (1+2*4^-s) x 9 (1-3^-s+3*9^-s)]
Arch is computed in real space (exact representation of psi), the near band by Gauss-Legendre in tau:
  (1/2pi) int hhat(r) Re psi(a + i r) dr = h(0) psi(a) + int_0^oo (h(0) - h(t)) e^{-a t}/(1 - e^{-t}) dt.
Band splits at tau_s in {tau0 = 6.2898... (thesis, root of zeta's k), tau0_108 (root of k_108)}:
  A-split (thesis payment / hpay): NearA = Pole + Knear - Comb,      FarA = Kfar  (>= 0 when k >= 0 beyond tau_s)
  B-split (collapsed m = k - 2D):  NearB = Pole + Knear - CombNear,  FarB = Kfar - CombFar
Eigenvalues are generalized (against the L2 Gram): Rayleigh quotients W(g)/||g||^2, basis-free within the span.
Usage: python3 joint_weil.py            (all levels, both bases; writes joint_weil.json, prints the tables)
       python3 joint_weil.py gate       (zeta gate against thesis receipt 162 only)
"""
import sys, os, json, math
import numpy as np
from scipy.linalg import eigh
from scipy.special import psi, digamma
from scipy.optimize import brentq
from scipy.integrate import quad

HERE = os.path.dirname(os.path.abspath(__file__))
TAU0 = 6.289835988836902
NW = 4001
NT_GL = 600       # Gauss-Legendre nodes in t on [0, L] (real-space arch)
NTAU_GL = 400     # Gauss-Legendre nodes in tau on [0, tau_s] (near band)
C108 = math.log(108.0 / (4 * math.pi ** 2))


def k108(tau):
    tau = np.atleast_1d(np.asarray(tau, dtype=float))
    return 2 * psi(0.5 + 1j * tau).real + C108


def kzeta(tau):
    tau = np.atleast_1d(np.asarray(tau, dtype=float))
    return psi(0.25 + 0.5j * tau).real - math.log(math.pi)


TAU0_108 = brentq(lambda t: k108(t)[0], 0.01, 5.0)


def smooth_step(t):
    t = np.clip(np.asarray(t, dtype=float), 0.0, 1.0)
    out = np.zeros_like(t)
    inner = (t > 0) & (t < 1)
    ti = t[inner]
    a = np.exp(-1.0 / ti); b = np.exp(-1.0 / (1.0 - ti))
    out[inner] = a / (a + b)
    out[t >= 1] = 1.0
    return out


def basis(L, kind):
    delta = min(L / 4.0, 0.25)
    beta = lambda w: smooth_step((L / 2.0 - np.abs(w)) / delta)
    tc = 0.9 * np.pi / L
    if kind == 'thesis':      # 162's 3-span + three tapered Gaussians
        fns = [lambda w: np.cosh(w / 2.0) * beta(w),
               lambda w: np.cos(tc * w) * beta(w),
               lambda w: w * np.sinh(w / 2.0) * beta(w)]
        for sg in (L / 4.0, L / 8.0, L / 16.0):
            fns.append(lambda w, sg=sg: np.exp(-w ** 2 / (2 * sg ** 2)) * beta(w))
        names = ['R=cosh(w/2)b', 'Q=cos(tc w)b', 'S=w sinh(w/2)b', 'Gauss L/4', 'Gauss L/8', 'Gauss L/16']
    elif kind == 'span3':
        fns = basis(L, 'thesis')[0][:3]; names = ['R', 'Q', 'S']
    elif kind == 'cosine':    # cos(2 pi k w / L) b, k = 0..15
        fns = [lambda w, k=k: np.cos(2 * np.pi * k * w / L) * beta(w) for k in range(16)]
        names = ['cos(2pi %d w/L)b' % k for k in range(16)]
    return fns, names


class Window:
    def __init__(self, L, kind, nw=NW):
        self.L = L
        self.fns, self.names = basis(L, kind)
        self.M = len(self.fns)
        self.w = np.linspace(-L / 2, L / 2, nw)
        self.h = self.w[1] - self.w[0]
        G = np.array([f(self.w) for f in self.fns])
        self.scale = np.sqrt(self.h * np.sum(G * G, axis=1))
        self.G = G / self.scale[:, None]
        self.Nm = self.h * self.G @ self.G.T
        self.M0 = self.h * self.G @ np.exp(-self.w / 2)
        self.pole = 2 * np.outer(self.M0, self.M0)
        # Gauss-Legendre in t for real-space arch
        x, wt = np.polynomial.legendre.leggauss(NT_GL)
        self.tt = 0.5 * L * (x + 1); self.wt = 0.5 * L * wt
        self.At = np.array([self.A(t) for t in self.tt])          # NT x M x M
        self.A0 = self.Nm

    def A(self, t):
        Gs = np.array([f(self.w + t) for f in self.fns]) / self.scale[:, None]
        Am = self.h * self.G @ Gs.T
        return 0.5 * (Am + Am.T)

    def arch_real(self, a, scale_t, const):
        """(1/2pi) int hhat(r) [const + c2 Re psi(a + i r / scale_t)] dr, c2 = 2 for k_108 (scale 1), 1 for zeta (scale 2):
        returns the bilinear block. For k_108: a=1/2, scale_t=1, factor 2. For zeta: a=1/4, scale_t=2 (ghat at r/2)."""
        raise NotImplementedError

    def arch108(self):
        a = 0.5
        f = (self.A0[None] - self.At) * (np.exp(-a * self.tt) / -np.expm1(-self.tt))[:, None, None]
        integral = np.tensordot(self.wt, f, axes=1)
        tail = sum(math.exp(-(a + k) * self.L) / (a + k) for k in range(200))
        return self.A0 * (C108 + 2 * digamma(a)) + 2 * (integral + self.A0 * tail)

    def archzeta(self):
        # (1/2pi) int hhat(r)[Re psi(1/4 + i r/2) - log pi] dr = h0 (psi(1/4) - log pi) + 2 int_0^oo (h0 - h(u)) e^{-u/2}/(1-e^{-2u}) du
        f = (self.A0[None] - self.At) * (np.exp(-0.5 * self.tt) / -np.expm1(-2 * self.tt))[:, None, None]
        integral = np.tensordot(self.wt, f, axes=1)
        tail = sum(math.exp(-(0.5 + 2 * k) * self.L) / (0.5 + 2 * k) for k in range(200))
        return self.A0 * (digamma(0.25) - math.log(math.pi)) + 2 * (integral + self.A0 * tail)

    def ghat(self, tau):
        return self.h * self.G @ np.cos(np.outer(self.w, tau))      # M x len(tau)

    def near(self, tau_s, kern, lam_n):
        """(1/pi) int_0^tau_s ghat ghat^T k, and (1/pi) int_0^tau_s ghat ghat^T 2 D(tau) for each Lambda list."""
        x, wt = np.polynomial.legendre.leggauss(NTAU_GL)
        tau = 0.5 * tau_s * (x + 1); wt = 0.5 * tau_s * wt
        gh = self.ghat(tau)
        kv = kern(tau)
        Kn = (gh * (wt * kv)) @ gh.T / np.pi
        Cn = {}
        for key, (ns, lam) in lam_n.items():
            D = (lam / np.sqrt(ns)) @ np.cos(np.outer(np.log(ns), tau))
            Cn[key] = (gh * (wt * 2 * D)) @ gh.T / np.pi
        return Kn, Cn

    def comb(self, ns, lam):
        C = np.zeros((self.M, self.M))
        for n, l in zip(ns, lam):
            if l != 0.0 and math.log(n) < self.L:
                C += l / math.sqrt(n) * self.A(math.log(n))
        return 2 * C


def geig(W, Nm):
    W = 0.5 * (W + W.T)
    ev, V = eigh(W, Nm)
    return ev, V


def compress_min(B, Nm, u):
    """min generalized eigenvalue of B on the Nm-subspace {v : u.v = 0} (the directions the rank-1 pole 2 (M0.v)^2
    cannot see). If < 0, no multiple of the pole makes B + c Pole PSD."""
    from scipy.linalg import null_space
    Z = null_space(u[None, :])
    return float(eigh(0.5 * (Z.T @ B @ Z + (Z.T @ B @ Z).T), Z.T @ Nm @ Z)[0][0])


def pole_multiple(B, pole, Nm, M0, tol):
    """least c >= 0 with B + c*pole PSD (generalized); inf if B is negative on M0-perp (no multiple can pay)."""
    if geig(B, Nm)[0][0] >= -tol:
        return 0.0
    if compress_min(B, Nm, M0) < -tol:
        return float('inf')
    lo, hi = 0.0, 1.0
    while geig(B + hi * pole, Nm)[0][0] < -tol:
        lo, hi = hi, 2 * hi
        if hi > 1e6:
            return float('inf')
    for _ in range(200):
        mid = 0.5 * (lo + hi)
        if geig(B + mid * pole, Nm)[0][0] < -tol: lo = mid
        else: hi = mid
    return hi


def sig(ev, tol):
    return (int(np.sum(ev > tol)), int(np.sum(ev < -tol)), int(np.sum(np.abs(ev) <= tol)))


# ---------------------------------------------------------------- zeta gate vs 162
def gate162():
    from sympy import factorint
    path = os.path.join(HERE, '..', '..', '..', '..', 'thesis_final', '16_riemann_hypothesis', 'sage', '_out',
                        '162_confluence_carrier_bench.json')
    R = json.load(open(path))['data']['rows']
    out = {}
    for key in ['0.70', '2.00', '3.00', '4.60', '7.00']:
        L = float(key)
        win = Window(L, 'span3', nw=8001)
        x = math.exp(L)
        ns, lam = [], []
        for n in range(2, int(x) + 1):
            f = factorint(n)
            if len(f) == 1:
                ns.append(n); lam.append(math.log(list(f)[0]))
        W = win.pole + win.archzeta() - win.comb(ns, lam)
        ev, _ = geig(W, win.Nm)
        Wr = np.array(R[key]['W_gram'])
        out[key] = {'max_rel_dev_W_gram': float(np.max(np.abs(W - Wr)) / np.max(np.abs(Wr))),
                    'min_eig_ours': float(ev[0]), 'min_eig_162': R[key]['min_eig'],
                    'eigs_ours': ev.tolist(), 'eigs_162': R[key]['eigs']}
        print('gate L=%s  max|dW|/max|W| = %.2e   min eig ours %.6e  162 %.6e' %
              (key, out[key]['max_rel_dev_W_gram'], ev[0], R[key]['min_eig']))
    return out


# ---------------------------------------------------------------- the rows
def load_lambda(p):
    d = json.load(open(os.path.join(HERE, 'lambda_%d.json' % p)))
    N = d['meta']['N']
    ns = np.arange(2, N)
    lam = {k: np.array(d['window_lambda_float'][k][2:N]) for k in ['0', '1', '2', 'c']}
    return N, ns, lam, d


def analyse(p, kind, verbose=True):
    N, ns, lam, _ = load_lambda(p)
    L = math.log(N)
    win = Window(L, kind)
    Nm = win.Nm
    tol = 3e-8      # eigenvalue noise floor: 1e-16 x cond(Nm) (<= 2e7) x max|W| (<= 25)
    comb = {k: win.comb(ns, lam[k]) for k in lam}
    K = win.arch108()
    res = {'p': p, 'N': N, 'L': L, 'kind': kind, 'M': win.M, 'cond_Nm': float(np.linalg.cond(Nm)),
           'names': win.names}
    W = {'0': win.pole + K - comb['0'], 'eta': K - comb['1'], 'etabar': K - comb['2'],
         'c': win.pole + K - comb['c']}
    W['joint'] = W['0'] + W['eta'] + W['etabar']
    res['etabar_minus_eta_maxabs'] = float(np.max(np.abs(W['eta'] - W['etabar'])))
    E = {}
    for k in ['0', 'eta', 'joint', 'c']:
        ev, V = geig(W[k], Nm)
        E['W_' + k] = ev
    E['3W_c - joint'] = geig(3 * W['c'] - W['joint'], Nm)[0]
    E['Pole_0'] = geig(win.pole, Nm)[0]
    E['Arch_108'] = geig(K, Nm)[0]
    E['Comb_eta'] = geig(comb['1'], Nm)[0]
    E['Comb_0'] = geig(comb['0'], Nm)[0]
    res['pole_rayleigh_max'] = float(E['Pole_0'][-1])          # = 2 M0^T Nm^{-1} M0
    for tag, ts in [('tau0', TAU0), ('tau0_108', TAU0_108)]:
        Kn, Cn = win.near(ts, k108, {'0': (ns, lam['0']), '1': (ns, lam['1'])})
        Kf = K - Kn
        nearA = {'0': win.pole + Kn - comb['0'], 'eta': Kn - comb['1']}
        nearB = {'0': win.pole + Kn - Cn['0'], 'eta': Kn - Cn['1']}
        farB = {'0': Kf - (comb['0'] - Cn['0']), 'eta': Kf - (comb['1'] - Cn['1'])}
        blocks = {
            'Knear': Kn, 'Kfar (=FarA)': Kf,
            'NearA_eta': nearA['eta'], 'NearA_0': nearA['0'], 'NearA_0 - Pole_0': nearA['0'] - win.pole,
            'Pole_0 + 2 NearA_eta': win.pole + 2 * nearA['eta'],
            'Joint NearA = NearA_0 + 2 NearA_eta': nearA['0'] + 2 * nearA['eta'],
            'Joint NearA without pole': nearA['0'] - win.pole + 2 * nearA['eta'],
            'NearB_eta': nearB['eta'], 'NearB_0': nearB['0'],
            'Pole_0 + 2 NearB_eta': win.pole + 2 * nearB['eta'],
            'Joint NearB': nearB['0'] + 2 * nearB['eta'],
            'Joint NearB without pole': nearB['0'] - win.pole + 2 * nearB['eta'],
            'FarB_eta': farB['eta'], 'FarB_0': farB['0'], 'Joint FarB': farB['0'] + 2 * farB['eta'],
            'Joint FarA = 3 Kfar': 3 * Kf,
        }
        for bk, B in blocks.items():
            E[tag + ': ' + bk] = geig(B, Nm)[0]
        # alignment of the pole with the eta near-block's most negative direction
        for split, nb in [('A', nearA['eta']), ('B', nearB['eta'])]:
            ev, V = geig(nb, Nm)
            v = V[:, 0]                        # Nm-normalised
            res['%s: Near%s_eta lowest: pole Rayleigh 2(M0.v)^2' % (tag, split)] = float(2 * (win.M0 @ v) ** 2)
            res['%s: Near%s_eta lowest eigenvalue' % (tag, split)] = float(ev[0])
            # the smallest multiple c of the pole that makes Pole*c + 2 Near_eta PSD (inf if impossible)
            res['%s: Near%s: #neg eigen of 2Near_eta (rank-1 pole can fix at most 1)' % (tag, split)] = int(np.sum(ev < -tol))
            res['%s: Near%s: pole multiple needed to pay 2 Near_eta' % (tag, split)] = pole_multiple(2 * nb, win.pole, Nm, win.M0, tol)
            res['%s: Near%s: pole-blind min of 2 Near_eta (compressed to M0-perp)' % (tag, split)] = compress_min(2 * nb, Nm, win.M0)
        jA = nearA['0'] + 2 * nearA['eta']; jB = nearB['0'] + 2 * nearB['eta']
        res['%s: pole-blind min of Joint NearA (compressed to M0-perp)' % tag] = compress_min(jA, Nm, win.M0)
        res['%s: pole-blind min of Joint NearB (compressed to M0-perp)' % tag] = compress_min(jB, Nm, win.M0)
        res['%s: pole-blind min of W_joint (compressed to M0-perp)' % tag] = compress_min(W['joint'], Nm, win.M0)
        res['%s: pole multiple needed for NearA_0 alone' % tag] = pole_multiple(nearA['0'] - win.pole, win.pole, Nm, win.M0, tol)
        res['%s: pole multiple needed for NearB_0 alone' % tag] = pole_multiple(nearB['0'] - win.pole, win.pole, Nm, win.M0, tol)
        res['%s: pole multiple needed for Joint NearA' % tag] = pole_multiple(jA - win.pole, win.pole, Nm, win.M0, tol)
        res['%s: pole multiple needed for Joint NearB' % tag] = pole_multiple(jB - win.pole, win.pole, Nm, win.M0, tol)
    # basis-free: the collapsed multipliers m_r = k_108 - 2 D_r on [0, tau0]; the near block's Rayleigh quotient is
    # >= min m (+ pole for row 0), and ~ L |{m < 0}| / (2 pi) even window functions fit in the negative set
    tau = np.linspace(0, TAU0, 20001)
    cosm = np.cos(np.outer(np.log(ns), tau))
    D = {k: (lam[k] / np.sqrt(ns)) @ cosm for k in ('0', '1')}
    kk = k108(tau)
    m = {'eta': kk - 2 * D['1'], '0': kk - 2 * D['0']}
    m['joint'] = m['0'] + 2 * m['eta']
    for k, mv in m.items():
        neg = mv < 0
        res['multiplier %s: min on [0,tau0]' % k] = float(mv.min())
        res['multiplier %s: argmin' % k] = float(tau[np.argmin(mv)])
        res['multiplier %s: |{m<0}| in [0,tau0]' % k] = float(np.sum(neg) * (tau[1] - tau[0]))
        res['multiplier %s: L|{m<0}|/(2pi) (even cells)' % k] = float(L * np.sum(neg) * (tau[1] - tau[0]) / (2 * np.pi))
    res['eig'] = {k: [float(x) for x in v] for k, v in E.items()}
    res['sig'] = {k: sig(v, tol) for k, v in E.items()}
    return res


def explicit_formula_check():
    """Gaussian test h(t) = exp(-t^2/(2 s^2)); zero side vs prime/arch(/pole) side, for L(eta) and Z_0."""
    Z = json.load(open(os.path.join(HERE, 'lfun_zeros.json')))['zeros']
    d = json.load(open(os.path.join(HERE, 'lambda_50021.json')))
    lam_eta = np.array(d['direct_eta_float_to_nmax']); lam_0 = np.array(d['direct_0_float_to_nmax'])
    nmax = len(lam_eta) - 1
    ns = np.arange(2, nmax + 1)
    out = {}
    for s in (0.25, 0.5, 1.0):
        h = lambda t: math.exp(-t * t / (2 * s * s))
        hh = lambda g: s * math.sqrt(2 * math.pi) * math.exp(-s * s * g * g / 2)
        I = quad(lambda t: (1 - h(t)) * math.exp(-0.5 * t) / -math.expm1(-t), 0, np.inf, limit=400, epsabs=1e-14)[0]
        arch = C108 + 2 * digamma(0.5) + 2 * I
        hv = np.exp(-np.log(ns) ** 2 / (2 * s * s)) / np.sqrt(ns)
        comb_eta = 2 * np.sum(lam_eta[2:] * hv); comb_0 = 2 * np.sum(lam_0[2:] * hv)
        tailbound = 2 * math.log(nmax) * 2 * math.exp(-math.log(nmax) ** 2 / (2 * s * s)) / math.sqrt(nmax) * nmax
        pole = 2 * s * math.sqrt(2 * math.pi) * math.exp(s * s / 8)
        zs_eta = 2 * sum(hh(g) for g in Z['L_eta'])
        zs_0 = 2 * sum(hh(g) for g in Z['zeta'] + Z['L_chi-3'] + Z['P_2'] + Z['R_3'])
        ztail = 2 * hh(Z['TMAX']) * 50
        out['sigma=%g' % s] = {
            'L_eta zero side': zs_eta, 'L_eta arch - comb': arch - comb_eta, 'L_eta diff': zs_eta - (arch - comb_eta),
            'Z_0 zero side': zs_0, 'Z_0 pole + arch - comb': pole + arch - comb_0, 'Z_0 diff': zs_0 - (pole + arch - comb_0),
            'Z_0 with conductor 3 only (diff)': zs_0 - (pole + arch - math.log(36) - comb_0),
            'comb truncation bound (n > %d)' % nmax: tailbound, 'zero truncation scale': ztail}
        print('EF sigma=%-5g L(eta): zeros %.12f  arch-comb %.12f  diff %.1e |  Z_0: zeros %.12f  pole+arch-comb %.12f  diff %.1e (cond-3-only diff %.3f)'
              % (s, zs_eta, arch - comb_eta, zs_eta - (arch - comb_eta), zs_0, pole + arch - comb_0,
                 zs_0 - (pole + arch - comb_0), out['sigma=%g' % s]['Z_0 with conductor 3 only (diff)']))
    return out


def zero_side_gram(p, kind):
    """W_eta[i,j] vs sum over zeros |gamma| <= 40 of ghat_i ghat_j (truncated: ghat of a tapered bump decays slowly)."""
    Z = json.load(open(os.path.join(HERE, 'lfun_zeros.json')))['zeros']
    N, ns, lam, _ = load_lambda(p)
    win = Window(math.log(N), kind)
    W = win.arch108() - win.comb(ns, lam['1'])
    g = np.array(Z['L_eta'])
    gh = win.ghat(g)
    Zs = 2 * gh @ gh.T
    return {'max|W_eta - zero sum(<=40)| / max|W_eta|': float(np.max(np.abs(W - Zs)) / np.max(np.abs(W))),
            'min eig zero-sum Gram': float(geig(Zs, win.Nm)[0][0]), 'min eig W_eta': float(geig(W, win.Nm)[0][0]),
            'ghat max at gamma=40': float(np.max(np.abs(win.ghat(np.array([40.0])))))}


if __name__ == '__main__':
    print('tau0 (zeta) = %.12f   tau0_108 (root of k_108) = %.12f   k_108(0) = %.6f   k_108(tau0) = %.6f' %
          (TAU0, TAU0_108, k108(0.0)[0], k108(TAU0)[0]))
    allres = {'tau0': TAU0, 'tau0_108': TAU0_108, 'C108': C108}
    allres['gate162'] = gate162()
    if len(sys.argv) > 1 and sys.argv[1] == 'gate':
        sys.exit(0)
    allres['explicit_formula'] = explicit_formula_check()
    allres['zero_side_gram'] = {}
    for p in (5003, 20021, 50021):
        allres['zero_side_gram'][str(p)] = zero_side_gram(p, 'thesis')
        print('zero-side Gram p=%d:' % p, allres['zero_side_gram'][str(p)])
    allres['levels'] = {}
    for kind in ('thesis', 'cosine'):
        for p in (5003, 20021, 50021):
            r = analyse(p, kind)
            allres['levels']['%s_%d' % (kind, p)] = r
            print('=== p=%d N=%d L=%.4f basis=%s M=%d cond(Nm)=%.1e' % (p, r['N'], r['L'], kind, r['M'], r['cond_Nm']))
            for k in r['eig']:
                ev = r['eig'][k]
                print('  %-58s min %+.6e  max %+.6e  sig(+,-,0)=%s' % (k, ev[0], ev[-1], r['sig'][k]))
            for k in r:
                if (':' in k or k.startswith('multiplier')) and k not in ('eig', 'sig'):
                    print('  %-80s %s' % (k, r[k]))
    json.dump(allres, open(os.path.join(HERE, 'joint_weil.json'), 'w'), indent=1, default=float)
    print('saved joint_weil.json')
