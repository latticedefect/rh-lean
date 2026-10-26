"""fp_window_mp.py -- the pole-free Weil forms on the EVEN (cosine, k=0..15) and ODD (sine, k=1..15) window spans, mpmath.
Adapted from rh-lean/intake/raw/research/sage_2026-10-24/pontryagin_index/mp_window.py (read in full; same beta, same arch and
comb formulas, same two-level quadrature error estimate).  New: the sine span, the sinh pole moment for odd functions, and the
matrices themselves are saved (as strings) for the Gram comparisons.
  A_kl(t) = int g_k(w) g_l(w+t) dw;  cos: (C[k+l]cl - S[k+l]sl + C[|k-l|]cl + s2 sl)/2 ;  sin: (-C[k+l]cl + S[k+l]sl + C[|k-l|]cl + s2 sl)/2
  arch108 = A0 (log(108/4pi^2) + 2psi(1/2) + 2 tail108) + 2 int_0^L (A0 - A(t)) e^{-t/2}/(1-e^{-t}) dt ;  archzeta likewise (mp_window)
  comb_r = 2 sum_{log n < L} Lambda_r(n) n^{-1/2} A(log n)
  even pole (W = Q + pole): +2 M0 M0^T, M0 = int g cosh(w/2);  odd pole: -2 S0 S0^T, S0 = int g sinh(w/2)
Usage: python3 fp_window_mp.py N [NPROC]  -> fpw_<N>.json
"""
import sys, os, json, time
import multiprocessing as mpc
import mpmath as mp

DPS = int(os.environ.get('MPDPS', '40'))
mp.mp.dps = DPS
HERE = os.path.dirname(os.path.abspath(__file__))
NB = 16
T0 = time.time()
N = int(sys.argv[1]) if len(sys.argv) > 1 else 46
NPROC = int(sys.argv[2]) if len(sys.argv) > 2 else 12
L = mp.log(N); L2 = L / 2
DELTA = min(L / 4, mp.mpf(1) / 4)
OMEGA = 2 * mp.pi / L
EPS = mp.mpf(10) ** (-(DPS + 5))


def S(x):
    if x <= 0: return mp.mpf(0)
    if x >= 1: return mp.mpf(1)
    a = mp.exp(-1 / x); b = mp.exp(-1 / (1 - x))
    return a / (a + b)


def beta(w):
    return S((L2 - abs(w)) / DELTA)


_TS = {}
def ts_nodes(h):
    key = str(h)
    if key in _TS: return _TS[key]
    nodes = []; k = 0
    while True:
        t = k * h; u = mp.pi / 2 * mp.sinh(t); x = mp.tanh(u)
        w = h * mp.pi / 2 * mp.cosh(t) / mp.cosh(u) ** 2
        if w < EPS: break
        nodes.append((x, w))
        if k > 0: nodes.append((-x, w))
        k += 1
    _TS[key] = nodes
    return nodes


def CS(t, hw):
    MM = 2 * (NB - 1)
    C = [mp.mpf(0)] * (MM + 1); Sn = [mp.mpf(0)] * (MM + 1)
    lo, hi = -L2, L2 - t
    if hi <= lo: return C, Sn
    bps = sorted(set([lo, hi] + [b for b in (-L2 + DELTA, L2 - DELTA, -L2 - t, -L2 + DELTA - t, L2 - DELTA - t) if lo < b < hi]))
    for a, b in zip(bps[:-1], bps[1:]):
        if b - a <= 0: continue
        mid = (a + b) / 2
        flat = abs(mid) <= L2 - DELTA and abs(mid + t) <= L2 - DELTA
        if flat:
            C[0] += b - a
            for m in range(1, MM + 1):
                c = OMEGA * m
                C[m] += (mp.sin(c * b) - mp.sin(c * a)) / c
                Sn[m] += (mp.cos(c * a) - mp.cos(c * b)) / c
        else:
            half = (b - a) / 2
            for x, wt in ts_nodes(hw):
                w = mid + half * x
                f = beta(w) * beta(w + t)
                if f == 0: continue
                f *= wt * half
                e1 = mp.expj(OMEGA * w); z = mp.mpc(1)
                C[0] += f
                for m in range(1, MM + 1):
                    z *= e1
                    C[m] += f * z.real; Sn[m] += f * z.imag
    return C, Sn


def Amats(t, hw):
    """(A_cos 16x16, A_sin 15x15) at lag t."""
    C, Sn = CS(t, hw)
    Ac = [[mp.mpf(0)] * NB for _ in range(NB)]
    As = [[mp.mpf(0)] * (NB - 1) for _ in range(NB - 1)]
    for l in range(NB):
        cl, sl = mp.cos(OMEGA * l * t), mp.sin(OMEGA * l * t)
        for k in range(NB):
            m1, m2 = k + l, k - l
            s2 = Sn[abs(m2)] * (1 if m2 > 0 else (-1 if m2 < 0 else 0))
            Ac[k][l] = (C[m1] * cl - Sn[m1] * sl + C[abs(m2)] * cl + s2 * sl) / 2
            if k >= 1 and l >= 1:
                As[k - 1][l - 1] = (-C[m1] * cl + Sn[m1] * sl + C[abs(m2)] * cl + s2 * sl) / 2
    for A, n in ((Ac, NB), (As, NB - 1)):
        for k in range(n):
            for l in range(k):
                s = (A[k][l] + A[l][k]) / 2; A[k][l] = s; A[l][k] = s
    return Ac, As


def _worker(args):
    t, hw = args
    mp.mp.dps = DPS
    return Amats(mp.mpf(t), hw)


def lambdas(nmax):
    """verbatim from mp_window.lambdas (Lambda for zeta, L(eta), Z0)."""
    sieve = [True] * (nmax + 1); sieve[0] = sieve[1] = False
    for i in range(2, int(nmax ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, nmax + 1, i): sieve[j] = False
    lz, le, l0 = {}, {}, {}
    for q in range(2, nmax + 1):
        if not sieve[q]: continue
        lq = mp.log(q)
        cube = (q % 3 == 1) and pow(2, (q - 1) // 3, q) == 1
        k, n = 1, q
        while n <= nmax:
            lz[n] = lq
            if q in (2, 3): te = 0
            elif q % 3 == 2: te = 2 if k % 2 == 0 else 0
            elif cube: te = 2
            else: te = 2 if k % 3 == 0 else -1
            if te: le[n] = te * lq
            chi = 0 if q == 3 else (1 if q % 3 == 1 else (-1) ** k)
            if 1 + chi: l0[n] = (1 + chi) * lq
            k += 1; n *= q
    j, n = 1, 4
    while n <= nmax:
        l0[n] = l0.get(n, 0) + (-1) ** (j - 1) * 2 ** j * mp.log(4); j += 1; n *= 4
    c = [0, -1]; Nn = {1: -1, 2: 6}
    j, n = 1, 3
    while n <= nmax:
        if j >= 2: c.append(Nn.get(j, 0) + c[j - 1] - 3 * c[j - 2])
        l0[n] = l0.get(n, 0) + c[j] * mp.log(3); j += 1; n *= 3
    return {'zeta': lz, 'eta': le, 'Z0': l0}


def zeros(n): return [[mp.mpf(0)] * n for _ in range(n)]
def madd(A, B, s=1): return [[A[i][j] + s * B[i][j] for j in range(len(A))] for i in range(len(A))]


def geig(Q, Nm):
    Lc = mp.cholesky(mp.matrix(Nm)); Li = mp.inverse(Lc)
    X = Li * mp.matrix(Q) * Li.T; X = (X + X.T) / 2
    ev = mp.eigsy(X, eigvals_only=True)
    return sorted([ev[i] for i in range(len(ev))])


def assemble(hw, ht, pool, lam, combn):
    bps = [mp.mpf(0), DELTA, L - 2 * DELTA, L - DELTA, L]
    pieces = []
    for a, b in zip(bps[:-1], bps[1:]):
        k = int(mp.ceil((b - a) / (mp.mpf(1) / 4)))
        for i in range(k): pieces.append((a + (b - a) * i / k, a + (b - a) * (i + 1) / k))
    tn = []
    for a, b in pieces:
        mid, half = (a + b) / 2, (b - a) / 2
        for x, w in ts_nodes(ht): tn.append((mid + half * x, w * half))
    jobs = [(mp.mpf(0), hw)] + [(t, hw) for t, _ in tn] + [(mp.log(n), hw) for n in combn]
    res = pool.map(_worker, jobs, chunksize=4)
    out = {}
    tail108 = mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + k) * L) / (mp.mpf(1) / 2 + k), [0, mp.inf])
    tailz = mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + 2 * k) * L) / (mp.mpf(1) / 2 + 2 * k), [0, mp.inf])
    c108 = mp.log(mp.mpf(108) / (4 * mp.pi ** 2)) + 2 * mp.digamma(mp.mpf(1) / 2)
    cz = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    for par, idx, nb in (('even', 0, NB), ('odd', 1, NB - 1)):
        A0 = res[0][idx]; At = [r[idx] for r in res[1:1 + len(tn)]]; Acomb = [r[idx] for r in res[1 + len(tn):]]
        I108 = zeros(nb); Iz = zeros(nb)
        for (t, w), A in zip(tn, At):
            if t <= 0: continue
            k108 = w * mp.exp(-t / 2) / (-mp.expm1(-t)); kz = w * mp.exp(-t / 2) / (-mp.expm1(-2 * t))
            for i in range(nb):
                for j in range(nb):
                    d = A0[i][j] - A[i][j]; I108[i][j] += d * k108; Iz[i][j] += d * kz
        K108 = [[A0[i][j] * (c108 + 2 * tail108) + 2 * I108[i][j] for j in range(nb)] for i in range(nb)]
        Kz = [[A0[i][j] * (cz + 2 * tailz) + 2 * Iz[i][j] for j in range(nb)] for i in range(nb)]
        comb = {}
        for r in ('Z0', 'eta', 'zeta'):
            Cm = zeros(nb)
            for n, A in zip(combn, Acomb):
                v = lam[r].get(n, 0)
                if v:
                    f = 2 * v / mp.sqrt(n)
                    for i in range(nb):
                        for j in range(nb): Cm[i][j] += f * A[i][j]
            comb[r] = Cm
        M = []
        for k in range(nb):
            if par == 'even':
                f = lambda w, k=k: mp.cos(OMEGA * k * w) * beta(w) * mp.cosh(w / 2)
            else:
                f = lambda w, k=k: mp.sin(OMEGA * (k + 1) * w) * beta(w) * mp.sinh(w / 2)
            M.append(mp.quad(f, [-L2, -L2 + DELTA, 0, L2 - DELTA, L2]))
        sgn = 1 if par == 'even' else -1
        pole = [[sgn * 2 * M[i] * M[j] for j in range(nb)] for i in range(nb)]
        Q = {'Z0': madd(K108, comb['Z0'], -1), 'zeta': madd(Kz, comb['zeta'], -1), 'eta': madd(K108, comb['eta'], -1)}
        Q['W_Z0 (pole in)'] = madd(Q['Z0'], pole); Q['W_zeta (pole in)'] = madd(Q['zeta'], pole)
        Q['arch108'] = K108; Q['-comb_eta'] = [[-x for x in r] for r in comb['eta']]
        eig = {k: geig(v, A0) for k, v in Q.items()}
        # lowest generalized eigenvector of Q_zeta / Q_Z0 against the pole direction (Nm-metric cosine)
        out[par] = dict(A0=A0, K108=K108, Kz=Kz, comb=comb, M=M, eig=eig)
    return out, len(tn)


if __name__ == '__main__':
    nmax = N - 1
    lam = lambdas(nmax)
    combn = sorted(n for n in set(lam['zeta']) | set(lam['eta']) | set(lam['Z0']) if mp.log(n) < L)
    res = {'N': N, 'L': str(L), 'dps': DPS, 'comb_n': combn}
    with mpc.get_context("fork").Pool(NPROC) as pool:
        lev = {}
        for tag, hw, ht in (('coarse', mp.mpf(2) ** -6, mp.mpf(2) ** -5), ('fine', mp.mpf(2) ** -7, mp.mpf(2) ** -6)):
            t1 = time.time()
            lev[tag], ntn = assemble(hw, ht, pool, lam, combn)
            print('[%7.1fs] level %s: %d t-nodes, %d comb terms, %.1fs' % (time.time() - T0, tag, ntn, len(combn), time.time() - t1), flush=True)
    ms = lambda X: [[mp.nstr(x, DPS) for x in r] for r in X]
    for par in ('even', 'odd'):
        F, Cc = lev['fine'][par], lev['coarse'][par]
        d = {'A0': ms(F['A0']), 'K108': ms(F['K108']), 'Kz': ms(F['Kz']), 'comb': {r: ms(v) for r, v in F['comb'].items()},
             'M': [mp.nstr(x, DPS) for x in F['M']], 'forms': {}}
        for k in F['eig']:
            ef, ec = F['eig'][k], Cc['eig'][k]
            dev = max(abs(a - b) for a, b in zip(ef, ec))
            neg = sum(1 for x in ef if x < -dev * 10); pos = sum(1 for x in ef if x > dev * 10)
            d['forms'][k] = {'eig_fine': [mp.nstr(x, 20) for x in ef], 'max_level_dev': mp.nstr(dev, 5),
                             'inertia (+,0,-) at 10x level dev': [pos, len(ef) - pos - neg, neg]}
            print('%-5s %-18s inertia %s  dev %s  lowest %s' % (par, k, d['forms'][k]['inertia (+,0,-) at 10x level dev'],
                  mp.nstr(dev, 3), [mp.nstr(x, 6) for x in ef[:3]]), flush=True)
        res[par] = d
    fn = os.path.join(HERE, 'fpw_%d.json' % N)
    json.dump(res, open(fn, 'w'), indent=0)
    print('[%7.1fs] wrote %s' % (time.time() - T0, fn))
