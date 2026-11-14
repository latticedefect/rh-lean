# linear_gram.py -- stage 2 of exp linear_gram (registered 2026-11-14, compute/receipts/2026-11-14_linear_gram/proposal.md).
# The Gram of level vectors assigned linearly to windows, v_g = sum_n g(log n - a - L/2) n^-sigma B(n) P, against the
# pole-free Weil form on the window span.  Reads the rows written by linear_gram.sage.
#
# Usage (repository root):  sage -python compute/sage/linear_gram/linear_gram.py DATADIR p [p ...]
# Writes DATADIR/results_<p>.json for each level and prints a log.
#
# Reused read-only (read end to end before use): intake/raw/research/sage_2026-10-24/joint_weil/joint_weil.py (Window:
# basis, L2 Gram, arch108, archzeta, comb, pole) and pontryagin_index/pontryagin_windows.py (true_lambdas).
# The distance is pencil_compare.compare's (pontryagin_index): L2-orthonormal coordinates, one free scalar.
import os, sys, json, math, time, importlib.util
import numpy as np
from scipy.linalg import eigh, cholesky, solve_triangular
from scipy.optimize import nnls

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
R24 = os.path.join(ROOT, 'intake', 'raw', 'research', 'sage_2026-10-24')


def _load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    return m


jw = _load('joint_weil', os.path.join(R24, 'joint_weil', 'joint_weil.py'))
pw = _load('pw', os.path.join(R24, 'pontryagin_index', 'pontryagin_windows.py'))
_basis0 = jw.basis


def _basis(L, kind):
    """joint_weil's bases plus the odd span of fricke_parity (sin(2 pi k w / L) beta(w), k = 1..15)."""
    if kind == 'sine':
        delta = min(L / 4.0, 0.25)
        beta = lambda w: jw.smooth_step((L / 2.0 - np.abs(w)) / delta)
        return ([lambda w, k=k: np.sin(2 * np.pi * k * w / L) * beta(w) for k in range(1, 16)],
                ['sin(2pi %d w/L)b' % k for k in range(1, 16)])
    return _basis0(L, kind)


jw.basis = _basis

SEED = 20261114
NULL_DRAWS = 200
NULL_FORMS = 300
A_STAR = 0.5 * math.log(108.0 / (4 * math.pi ** 2))
SHIFTS = {'0': 0.0, 'a*': A_STAR}
SIGMAS = {'1/2': 0.5, '1': 1.0}
SPANS = ('cosine', 'sine')
OMEGA = complex(-0.5, math.sqrt(3) / 2)
T0 = time.time()


def say(*a):
    print('[%7.1fs]' % (time.time() - T0), *a, flush=True)


# ------------------------------------------------------------------ the Brandt rows
class Rows:
    def __init__(self, p, datadir):
        Z = np.load(os.path.join(datadir, 'rows_%d.npz' % p))
        self.p = p; self.N = p // 108
        self.M = Z['M'].astype(float); self.NMAX = self.M.shape[0] - 1
        self.Mcol = Z['Mcol'].astype(float) if 'Mcol' in Z.files else None
        self.units = Z['units'].astype(float); self.CM = [int(x) for x in Z['CM']]
        self.chi = [np.array([OMEGA ** (r * j) for j in range(3)]) for r in range(3)]
        self.G = {(r, s): np.einsum('j,kjl,l->k', self.chi[r].conj(), self.M, self.chi[s]) for r in range(3) for s in range(3)}
        self.G11 = self.G[(1, 1)].real; self.G00 = self.G[(0, 0)].real
        self.phase = self.G[(2, 1)][p] / 6.0          # B(p) P_1~ = phase P_2~
        Dc = self.phase * self.G[(1, 2)]              # <P_1~, B(k) B(p) P_1~>
        self.D = Dc.real
        self.chk = {
            'max asymmetry of M': float(np.max(np.abs(self.M - np.transpose(self.M, (0, 2, 1))))),
            'max |Im G11|': float(np.max(np.abs(self.G[(1, 1)].imag))),
            '|phase|': float(abs(self.phase)), 'phase': [float(self.phase.real), float(self.phase.imag)],
            'G11(p) (0 expected)': float(self.G11[p]), 'G00(p) (6 expected)': float(self.G00[p]),
            'max |Im(phase G12)|': float(np.max(np.abs(Dc.imag))),
            'G12 = 0 for k <= N': bool(np.all(np.abs(self.G[(1, 2)][1:self.N + 1]) < 1e-9)),
            'first k with G12 != 0': int(np.nonzero(np.abs(self.G[(1, 2)][1:]) > 1e-9)[0][0] + 1),
        }


def kern(seq, ns):
    """K[m, n] = sum_{d | (m, n)} d * seq[m n / d^2] for m, n in ns (the Hecke relation B(m)B(n) = sum d B(mn/d^2))."""
    ns = np.asarray(ns, dtype=np.int64)
    assert int(ns.max()) ** 2 < len(seq), (int(ns.max()) ** 2, len(seq))
    K = np.zeros((len(ns), len(ns)))
    for d in range(1, int(ns.max()) + 1):
        sel = np.nonzero(ns % d == 0)[0]
        if len(sel) == 0: continue
        q = ns[sel] // d
        K[np.ix_(sel, sel)] += d * seq[np.outer(q, q)]
    return K


def pencil_seq(G, kmax):
    """H(k) = <P, B(k) B(4) P> = G(4k) + 2 [2 | k] G(k) + 4 [4 | k] G(k/4);  8 - B(2)^2 = 6 - B(4)."""
    assert 4 * kmax < len(G)
    k = np.arange(kmax + 1)
    Hs = G[4 * k].copy()
    ev = (k % 2 == 0); Hs[ev] += 2 * G[k[ev]]
    q4 = (k % 4 == 0); Hs[q4] += 4 * G[k[q4] // 4]
    return Hs


def sigma1(nmax):
    s = np.zeros(nmax + 1)
    for d in range(1, nmax + 1): s[d::d] += d
    return s


def a_eta(nmax):
    """Dirichlet coefficients of L(eta) = zeta_{Q(2^(1/3))}/zeta from its Euler product (as true_lambdas)."""
    a = np.ones(nmax + 1); a[0] = 0
    sieve = np.ones(nmax + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]: sieve[i * i::i] = False
    for q in np.nonzero(sieve)[0]:
        q = int(q)
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, qk = 1, q
        while qk <= nmax:
            if q in (2, 3): v = 0.0
            elif q % 3 == 2: v = 1.0 if k % 2 == 0 else 0.0
            elif cube: v = k + 1.0
            else: v = (1.0, -1.0, 0.0)[k % 3]
            idx = np.arange(qk, nmax + 1, qk); idx = idx[(idx // qk) % q != 0]
            a[idx] *= v
            k += 1; qk *= q
    return a


def seq_sets(rows, N):
    """coefficient sequences for the three vectors, whole and split at the level's window (k < N inside)."""
    out = {}
    k = np.arange(rows.NMAX + 1)
    for tag, mask in (('all', np.ones_like(k, dtype=float)), ('in', (k < N).astype(float)), ('out', (k >= N).astype(float))):
        out[tag] = {'G11': rows.G11 * mask, 'D': rows.D * mask, 'G00': rows.G00 * mask}
    return out


# ------------------------------------------------------------------ windows, targets, distances
class Span:
    def __init__(self, N, kind):
        self.N = N; self.kind = kind; self.L = math.log(N)
        self.win = jw.Window(self.L, kind)
        self.Nm = self.win.Nm; self.Mdim = self.win.M
        self.R = cholesky(self.Nm)
        TL = pw.true_lambdas(max(N, 10))
        ns = np.arange(2, N)
        comb = {k: self.win.comb(ns, TL[k][2:N]) for k in ('eta', 'Z0', 'zeta')}
        K108 = self.win.arch108(); Kz = self.win.archzeta()
        self.T = {'Q_eta': K108 - comb['eta'], 'Q_Z0': K108 - comb['Z0'], 'Q_zeta': Kz - comb['zeta'],
                  'Arch108': K108, '-Comb_eta': -comb['eta'], '-Comb_Z0': -comb['Z0']}
        if kind == 'cosine': self.T['-Pole'] = -self.win.pole
        self.Tt = {k: ortho(v, self.R) for k, v in self.T.items()}

    def fvals(self, u):
        return np.array([f(u) for f in self.win.fns]) / self.win.scale[:, None]

    def samples(self, ns, a, sigma):
        ns = np.asarray(ns, dtype=float)
        return self.fvals(np.log(ns) - a - self.L / 2) * ns[None, :] ** (-sigma)


def ortho(X, R):
    Ri = solve_triangular(R, np.eye(R.shape[0]))
    Y = Ri.T @ X @ Ri
    return 0.5 * (Y + Y.T)


def dist(Qt, Xt):
    """pencil_compare.compare: best scalar c (any sign), d = ||Q~ - c X~||_F / ||Q~||_F."""
    nx = float(np.sum(Xt * Xt))
    if nx == 0: return 1.0, 0.0
    c = float(np.sum(Qt * Xt) / nx)
    return float(np.linalg.norm(Qt - c * Xt) / np.linalg.norm(Qt)), c


def dist_pos(Qt, Xt):
    """fricke_parity_v2's scalar_fit: c >= 0."""
    nx = float(np.sum(Xt * Xt))
    if nx == 0: return 1.0, 0.0
    c = max(0.0, float(np.sum(Qt * Xt) / nx))
    return float(np.linalg.norm(Qt - c * Xt) / np.linalg.norm(Qt)), c


def inertia(X, Nm):
    ev, V = eigh(0.5 * (X + X.T), Nm)
    tol = 1e-9 * float(np.max(np.abs(ev))) if np.max(np.abs(ev)) > 0 else 0.0
    return [int(np.sum(ev > tol)), int(np.sum(np.abs(ev) <= tol)), int(np.sum(ev < -tol))], ev, V


def window_ns(N, a):
    lo, hi = math.exp(a), math.exp(a) * N
    return [n for n in range(1, int(hi) + 2) if lo + 1e-9 < n < hi - 1e-9]


# ------------------------------------------------------------------ the candidates
def kernels(seqs, ns, p, want_pencil):
    """kernel matrices over ns for the three vectors: Eichler, Fricke-twisted, pencil (q = 2)."""
    kmax = int(max(ns)) ** 2
    K = {'eta|G': kern(seqs['G11'], ns), 'eta|W': kern(seqs['D'], ns), 'P0|G': kern(seqs['G00'], ns)}
    if want_pencil:
        K['eta|Pen2'] = 6 * K['eta|G'] - kern(pencil_seq(seqs['G11'], kmax), ns)
        K['P0|Pen2'] = 6 * K['P0|G'] - kern(pencil_seq(seqs['G00'], kmax), ns)
    return K


def forms_from(K, C, sig_ns, p, want_pencil):
    """the registered forms as matrices on the span (C: span x n samples)."""
    def q(Kx): return 0.5 * (C @ Kx @ C.T + (C @ Kx @ C.T).T)
    F = {'eta|G': q(K['eta|G'])}
    GW = q(K['eta|W'])
    F['eta|G+'] = 0.5 * (F['eta|G'] + GW); F['eta|G-'] = 0.5 * (F['eta|G'] - GW)
    F['P0|G'] = q(K['P0|G'])
    if sig_ns is not None:
        phi = C @ sig_ns
        F['photon|G'] = (p - 1) / 24.0 * np.outer(phi, phi)
    if want_pencil:
        F['eta|Pen2'] = q(K['eta|Pen2']); F['P0|Pen2'] = q(K['P0|Pen2'])
        if sig_ns is not None: F['photon|Pen2'] = -F['photon|G']
    return F


TARGETS_OF = {'eta': ('Q_eta',), 'P0': ('Q_Z0', 'Q_zeta'), 'photon': ('Q_Z0', 'Q_zeta')}
PIECES_OF = {'eta': ('Arch108', '-Comb_eta'), 'P0': ('Arch108', '-Comb_Z0', '-Pole'), 'photon': ('Arch108', '-Comb_Z0', '-Pole')}


def score(sp, name, X):
    vec = name.split('|')[0]
    Xt = ortho(X, sp.R)
    out = {'d': {}, 'c': {}, 'pieces': {}}
    for t in TARGETS_OF[vec]:
        out['d'][t], out['c'][t] = dist(sp.Tt[t], Xt)
    for t in PIECES_OF[vec]:
        if t in sp.Tt: out['pieces'][t] = dist(sp.Tt[t], Xt)[0]
    ins, ev, V = inertia(X, sp.Nm)
    out['inertia'] = ins
    if sp.kind == 'cosine' and ins[2] >= 1:
        v = V[:, 0]; M0 = sp.win.M0
        out['mirror_cos'] = float(abs(M0 @ v) / math.sqrt(M0 @ np.linalg.solve(sp.Nm, M0)))
    return out


def level_candidates(seqrows, sp, p, N, pencil_ok):
    """all registered candidates on the span sp of level N's window, built from the rows `seqrows`."""
    res = {}
    for sname, sigma in SIGMAS.items():
        for aname, a in SHIFTS.items():
            ns = window_ns(N, a)
            kmax = max(ns) ** 2
            if kmax >= seqrows.NMAX + 1: continue
            wp = pencil_ok and 4 * kmax < seqrows.NMAX + 1
            C = sp.samples(ns, a, sigma)
            sig = sigma1(max(ns))[np.array(ns)]
            S = seq_sets(seqrows, N)
            for part in ('all', 'in', 'out'):
                K = kernels(S[part], ns, p, wp)
                F = forms_from(K, C, sig if part == 'all' else None, p, wp)
                for fname, X in F.items():
                    key = '%s|sigma=%s|a=%s' % (fname, sname, aname)
                    if part == 'all':
                        res[key] = score(sp, fname, X); res[key]['n_range'] = [int(min(ns)), int(max(ns))]
                    else:
                        Xt = ortho(X, sp.R)
                        res[key]['d_' + part] = {t: dist(sp.Tt[t], Xt)[0] for t in TARGETS_OF[fname.split('|')[0]]}
            # reported: best nonnegative combination of the two sector Grams against Q_eta
            S_all = seq_sets(seqrows, N)['all']
            K = kernels(S_all, ns, p, False); F = forms_from(K, C, None, p, False)
            A = np.stack([ortho(F['eta|G+'], sp.R).ravel(), ortho(F['eta|G-'], sp.R).ravel()], axis=1)
            coef, rn = nnls(A, sp.Tt['Q_eta'].ravel())
            res['eta|nnls(G+,G-)|sigma=%s|a=%s' % (sname, aname)] = {'coef': [float(x) for x in coef],
                                                                 'd': float(rn / np.linalg.norm(sp.Tt['Q_eta']))}
    return res


# ------------------------------------------------------------------ the null: random spectra
def fake_spectrum(rng, nmax, m):
    a = np.ones((nmax + 1, m)); a[0] = 0
    spf = np.zeros(nmax + 1, dtype=np.int64)
    for i in range(2, nmax + 1):
        if spf[i] == 0: spf[i::i] = np.where(spf[i::i] == 0, i, spf[i::i])
    for q in range(2, nmax + 1):
        if spf[q] != q: continue
        aq = rng.uniform(-2 * math.sqrt(q), 2 * math.sqrt(q), size=m)
        x0, x1 = np.ones(m), aq.copy(); qk = q
        while qk <= nmax:
            a[qk] = x1
            x0, x1 = x1, aq * x1 - q * x0; qk *= q
    for n in range(2, nmax + 1):
        q = int(spf[n]); r = n; qk = 1
        while r % q == 0: r //= q; qk *= q
        if r > 1: a[n] = a[qk] * a[r]
    z = rng.normal(size=m) + 1j * rng.normal(size=m)
    w = 6 * np.abs(z) ** 2 / np.sum(np.abs(z) ** 2)
    eps = rng.choice([-1.0, 1.0], size=m)
    return a, w, eps


def null_forms(a, w, eps, C, ns, p, want_pencil, sig_ns):
    Phi = C @ a[np.array(ns)]                              # span x forms
    def g(wt): return (Phi * wt[None, :]) @ Phi.T
    F = {'eta|G': g(w), 'eta|G+': g(np.where(eps > 0, w, 0.0)), 'eta|G-': g(np.where(eps < 0, w, 0.0))}
    pwt = 216.0 / (p - 1)                                  # the photon's share of P0~: |<1, P0~>|^2 / <1, 1>
    phi = C @ sig_ns
    w0 = w * (6.0 - pwt) / 6.0
    F['P0|G'] = g(w0) + pwt * np.outer(phi, phi)
    if want_pencil:
        pen = 8.0 - a[2] ** 2
        F['eta|Pen2'] = g(w * pen)
        F['P0|Pen2'] = g(w0 * pen) - pwt * np.outer(phi, phi)
    return F


def run_null(sp, p, N, rows, pencil_ok):
    rng = np.random.default_rng(SEED)
    conf = []
    for sname, sigma in SIGMAS.items():
        for aname, a in SHIFTS.items():
            ns = window_ns(N, a); kmax = max(ns) ** 2
            if kmax >= rows.NMAX + 1: continue
            conf.append((sname, aname, ns, sp.samples(ns, a, sigma), pencil_ok and 4 * kmax < rows.NMAX + 1,
                         sigma1(max(ns))[np.array(ns)]))
    nmax = max(max(c[2]) for c in conf)
    D = {}
    for it in range(NULL_DRAWS):
        a, w, eps = fake_spectrum(rng, nmax, NULL_FORMS)
        for sname, aname, ns, C, wp, sig in conf:
            F = null_forms(a, w, eps, C, ns, p, wp, sig)
            for fname, X in F.items():
                Xt = ortho(X, sp.R)
                for t in TARGETS_OF[fname.split('|')[0]]:
                    D.setdefault('%s|sigma=%s|a=%s' % (fname, sname, aname), {}).setdefault(t, []).append(dist(sp.Tt[t], Xt)[0])
    return {k: {t: sorted(v) for t, v in d.items()} for k, d in D.items()}


# ------------------------------------------------------------------ controls
def control_C1(rows):
    N = rows.N; out = dict(rows.chk)
    ae = a_eta(max(N * N, 100))
    out['Deuring window: max |G11(k) - 6 a_eta(k)|, k < N'] = float(np.max(np.abs(rows.G11[1:N] - 6 * ae[1:N])))
    out['G11(N), 6 a_eta(N) (first index outside the window)'] = [float(rows.G11[N]), float(6 * ae[N])]
    if rows.Mcol is not None:
        NC = rows.Mcol.shape[1] - 1; worst = 0.0
        vec = {(n, r): np.einsum('jb,j->b', rows.Mcol[:, n, :], rows.chi[r]) for n in range(1, NC + 1) for r in range(3)}
        for m in range(1, NC + 1):
            for n in range(1, NC + 1):
                if m * n > rows.NMAX: continue
                for r in range(3):
                    for s in range(3):
                        lhs = np.sum(vec[(m, r)].conj() * vec[(n, s)] / rows.units)
                        rhs = sum(d * rows.G[(r, s)][m * n // (d * d)] for d in range(1, min(m, n) + 1) if m % d == 0 and n % d == 0)
                        worst = max(worst, abs(lhs - rhs))
        out['Hecke relation vs vectors from full theta columns, m, n <= %d: max |diff|' % NC] = float(worst)
    # the paper identity of the Disclosure: sum_{d|(m,n)} d a(mn/d^2) = sum_{j|(m,n)} e(j) a(m/j) a(n/j) for mn < N
    def emult(chi):
        e = np.zeros(N + 1); e[1] = 1
        for j in range(2, N + 1):
            r = j; val = 1.0; q = 2
            while r > 1:
                if r % q == 0:
                    i = 0
                    while r % q == 0: r //= q; i += 1
                    val *= q ** i - chi(q) * q ** (i - 1)
                q += 1
            e[j] = val
        return e
    chi_prim = lambda q: 0 if q % 3 == 0 else (1 if q % 3 == 1 else -1)          # chi_{-3}, primitive (as registered)
    chi_108 = lambda q: 0 if (q % 3 == 0 or q % 2 == 0) else (1 if q % 3 == 1 else -1)  # the same character mod 108
    for tag, chi in (('primitive chi_-3 (as registered)', chi_prim), ('chi_-3 mod 108 (0 at 2 and 3)', chi_108)):
        e = emult(chi); bad = 0; tot = 0; worst = 0.0; first = None
        for m in range(1, N):
            for n in range(1, N):
                if m * n >= N: break
                g = math.gcd(m, n)
                lhs = sum(d * ae[m * n // (d * d)] for d in range(1, g + 1) if g % d == 0)
                rhs = sum(e[j] * ae[m // j] * ae[n // j] for j in range(1, g + 1) if g % j == 0)
                tot += 1
                if abs(lhs - rhs) > 1e-9:
                    bad += 1; worst = max(worst, abs(lhs - rhs))
                    if first is None: first = [m, n, float(lhs), float(rhs)]
        out['paper identity, %s: failures / pairs with mn < N' % tag] = [bad, tot]
        out['paper identity, %s: first failure [m, n, lhs, rhs]' % tag] = first
        out['paper identity, %s: min e(j), j <= N' % tag] = float(np.min(e[1:]))
    return out


def control_C2(spans):
    out = {}
    for kind, sp in spans.items():
        for t in ('Q_eta', 'Q_Z0', 'Q_zeta'):
            ins, ev, _ = inertia(sp.T[t], sp.Nm)
            out['%s %s inertia (+,0,-), lowest two eigenvalues' % (kind, t)] = [ins, float(ev[0]), float(ev[1])]
        out['%s cond(L2 Gram)' % kind] = float(np.linalg.cond(sp.Nm))
    return out


def quadratic_recipe(sp, rows, N, T=None):
    """the 2026-10-24 recipe (pontryagin_index F, 'lit'): v_i = sum_{2<=n<N} A_ii(log n) n^-1/2 B(n) P_eta, Gram in Pen2."""
    ns = list(range(2, N))
    An = np.array([sp.win.A(math.log(n)) for n in ns])
    Nm, Q = sp.Nm, sp.T['Q_eta']
    if T is not None:
        An = np.einsum('ij,njk,lk->nil', T, An, T); Nm = T @ Nm @ T.T; Q = T @ Q @ T.T
    W = np.array([An[:, i, i] for i in range(An.shape[1])]) / np.sqrt(np.array(ns, dtype=float))[None, :]
    S = seq_sets(rows, N)['all']
    Kp = 6 * kern(S['G11'], ns) - kern(pencil_seq(S['G11'], max(ns) ** 2), ns)
    G = W @ Kp @ W.T
    R = cholesky(0.5 * (Nm + Nm.T))
    return dist(ortho(Q, R), ortho(G, R))[0]


def control_C3(sp, rows, N, p, pencil_ok):
    """basis change: a linear candidate's d is unchanged; the quadratic recipe's is not."""
    rng = np.random.default_rng(SEED + 1)
    M = sp.Mdim; out = {}
    ns = window_ns(N, 0.0); C = sp.samples(ns, 0.0, 0.5)
    K = kern(seq_sets(rows, N)['all']['G11'], ns)
    d0 = dist(sp.Tt['Q_eta'], ortho(C @ K @ C.T, sp.R))[0]
    devs = []; quad = []
    q0 = quadratic_recipe(sp, rows, N) if pencil_ok else None
    for _ in range(20):
        T = np.eye(M) + 0.5 * rng.normal(size=(M, M)) / math.sqrt(M)
        Nm = T @ sp.Nm @ T.T; R = cholesky(0.5 * (Nm + Nm.T))
        C2 = T @ C                                   # samples of the transformed functions
        d1 = dist(ortho(T @ sp.T['Q_eta'] @ T.T, R), ortho(C2 @ K @ C2.T, R))[0]
        devs.append(abs(d1 - d0))
        if pencil_ok: quad.append(quadratic_recipe(sp, rows, N, T))
    out['linear (eta|G, sigma=1/2, a=0): d'] = d0
    out['linear: max |d(new basis) - d| over 20 bases'] = float(max(devs))
    if pencil_ok:
        out['quadratic recipe (Pen2): d in the stored basis'] = q0
        out['quadratic recipe: min, max d over 20 bases'] = [float(min(quad)), float(max(quad))]
    return out


def control_C4_F4(sp, rows, N):
    """F4 of fricke_parity_v2: v_g = sum g(s log n) n^-1/2 T(n) P over 7-smooth n < N, its s grid, Eichler, c >= 0."""
    ns = [n for n in range(1, N) if _smooth7(n)]
    K = kern(seq_sets(rows, N)['all']['G11'], ns)
    best = (9.0, None)
    for s in np.exp(np.linspace(math.log(0.02), math.log(20.0), 241)):
        gx = sp.fvals(s * np.log(np.array(ns, dtype=float))) / np.sqrt(np.array(ns, dtype=float))[None, :]
        d, c = dist_pos(sp.Tt['Q_eta'], ortho(gx @ K @ gx.T, sp.R))
        if d < best[0]: best = (d, float(s))
    return {'d': best[0], 's': best[1], 'n_count': len(ns)}


def _smooth7(n):
    for q in (2, 3, 5, 7):
        while n % q == 0: n //= q
    return n == 1


# ------------------------------------------------------------------ driver
def main():
    datadir = sys.argv[1]; levels = [int(x) for x in sys.argv[2:]]
    rows = {p: Rows(p, datadir) for p in levels}
    for p in levels: say('rows p=%d: NMAX = %d, checks %s' % (p, rows[p].NMAX, json.dumps(rows[p].chk)))
    for p in levels:
        N = p // 108; r = rows[p]
        res = {'p': p, 'N': N, 'L': math.log(N), 'NMAX': r.NMAX, 'a_star': A_STAR, 'controls': {}, 'spans': {}}
        res['controls']['C1'] = control_C1(r)
        say('p=%d C1: %s' % (p, json.dumps(res['controls']['C1'])))
        spans = {kind: Span(N, kind) for kind in SPANS}
        res['controls']['C2'] = control_C2(spans)
        say('p=%d C2: %s' % (p, json.dumps(res['controls']['C2'])))
        pencil_ok = 4 * (N - 1) ** 2 < r.NMAX + 1
        res['pencil_available'] = bool(pencil_ok)
        for kind, sp in spans.items():
            out = {'M': sp.Mdim}
            out['candidates'] = level_candidates(r, sp, p, N, pencil_ok)
            null = run_null(sp, p, N, r, pencil_ok)
            for key, c in out['candidates'].items():
                if key in null:
                    c['null'] = {}
                    for t, arr in null[key].items():
                        arr = np.array(arr); dv = c['d'][t]
                        c['null'][t] = {'min': float(arr[0]), 'pct1': float(arr[1]), 'pct5': float(arr[9]),
                                        'median': float(np.median(arr)), 'max': float(arr[-1]),
                                        'share of draws with d <= candidate': float(np.mean(arr <= dv))}
            # the wrong level: the same candidates from another level's rows on this level's window
            out['wrong_level'] = {}
            for p2 in levels:
                if p2 == p: continue
                wl = level_candidates(rows[p2], sp, p2, N, 4 * (N - 1) ** 2 < rows[p2].NMAX + 1)
                out['wrong_level'][str(p2)] = {k: v['d'] for k, v in wl.items() if 'd' in v and isinstance(v['d'], dict)}
            out['C3'] = control_C3(sp, r, N, p, pencil_ok)
            if pencil_ok and kind == 'cosine': out['C4 quadratic recipe, Pen2, vs Q_eta'] = quadratic_recipe(sp, r, N)
            if kind == 'sine': out['C4 F4 (fricke_parity_v2), Eichler, eta unsplit'] = control_C4_F4(sp, r, N)
            res['spans'][kind] = out
            say('p=%d %s done: %d candidates' % (p, kind, len(out['candidates'])))
            for key in sorted(out['candidates']):
                c = out['candidates'][key]
                if 'inertia' not in c:
                    say('   %-34s d %.4f coef %s' % (key, c['d'], c['coef'])); continue
                dn = ' '.join('%s %.4f (null min %.4f med %.4f)' % (t, c['d'][t], c['null'][t]['min'], c['null'][t]['median'])
                              if 'null' in c else '%s %.4f' % (t, c['d'][t]) for t in c['d'])
                say('   %-34s %s | in %s out %s | inertia %s' % (
                    key, dn, ' '.join('%.3f' % v for v in c.get('d_in', {}).values()),
                    ' '.join('%.3f' % v for v in c.get('d_out', {}).values()), c['inertia']))
            say('   C3 %s' % json.dumps(out['C3']))
            for k in out:
                if k.startswith('C4'): say('   %s: %s' % (k, json.dumps(out[k])))
        json.dump(res, open(os.path.join(datadir, 'results_%d.json' % p), 'w'), indent=1)
        say('wrote results_%d.json' % p)


if __name__ == '__main__':
    main()
