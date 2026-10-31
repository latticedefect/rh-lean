"""
mp_window.py -- high-precision (mpmath) recomputation of the pole-free forms on the cosine span, to resolve the
eigenvalues that sit below the float64 floor in pontryagin_windows.py (items A-D).

Same objects as joint_weil.py / pontryagin_windows.py (thesis normalization), cosine span g_k = cos(2 pi k w / L) beta(w),
k = 0..15, beta(w) = S((L/2 - |w|)/delta), delta = min(L/4, 1/4), S(x) = e^{-1/x}/(e^{-1/x} + e^{-1/(1-x)}).
Generalized eigenvalues against Nm are basis-scale free, so the g_k are left unnormalized.
  A_kl(t) = int g_k(w) g_l(w + t) dw, assembled from C_m(t) = int cos(2 pi m w/L) b_t(w) dw, S_m(t) (same with sin),
            b_t(w) = beta(w) beta(w + t), m = 0..30: exact on the pieces where b_t = 1, tanh-sinh on the tapered pieces.
  Nm = A(0);  M0_k = int g_k(w) cosh(w/2) dw;  Pole = 2 M0 M0^T.
  arch108 = A0 (log(108/4pi^2) + 2 psi(1/2)) + 2 [ int_0^L (A0 - A(t)) e^{-t/2}/(1 - e^{-t}) dt + A0 sum_k e^{-(1/2+k)L}/(1/2+k) ]
  archzeta = A0 (psi(1/4) - log pi) + 2 [ int_0^L (A0 - A(t)) e^{-t/2}/(1 - e^{-2t}) dt + A0 sum_k e^{-(1/2+2k)L}/(1/2+2k) ]
  comb_r = 2 sum_{n: log n < L} Lambda_r(n) n^{-1/2} A(log n)   (true Lambda; equal to the Brandt rows for n < N).
  The t-integral is split at the non-analytic points {delta, L - 2 delta, L - delta} of A and into pieces of length <= 1/4,
  tanh-sinh on each piece.
Working precision dps = 60 (env MPDPS). Two quadrature levels (h_w, h_t) = (2^-6, 2^-5) ('coarse') and (2^-7, 2^-6)
('fine'); the max eigenvalue difference between them is the error estimate, and inertia is counted at 10x that.
Usage: python3 mp_window.py N [double] [NPROC]     (double: g supported in |w| < log N, comb to n < N^2)
       -> mp_window_<N>[_double].json
"""
import sys, os, json, math, time
import multiprocessing as mpc
import mpmath as mp

DPS = int(os.environ.get('MPDPS', '60'))
mp.mp.dps = DPS
HERE = os.environ.get("OUTDIR", os.path.dirname(os.path.abspath(__file__)))
NB = 16
T0 = time.time()

N = int(sys.argv[1]) if len(sys.argv) > 1 else 46
DOUBLE = len(sys.argv) > 2 and sys.argv[2] == 'double'
NPROC = int(sys.argv[3]) if len(sys.argv) > 3 else 12
L = mp.log(N) * (2 if DOUBLE else 1)
L2 = L / 2
DELTA = min(L / 4, mp.mpf(1) / 4)
OMEGA = 2 * mp.pi / L          # frequency unit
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
    """tanh-sinh abscissas/weights on [-1, 1] at step h."""
    key = str(h)
    if key in _TS: return _TS[key]
    nodes = []
    k = 0
    while True:
        t = k * h
        u = mp.pi / 2 * mp.sinh(t)
        x = mp.tanh(u)
        w = h * mp.pi / 2 * mp.cosh(t) / mp.cosh(u) ** 2
        if w < EPS: break
        nodes.append((x, w))
        if k > 0: nodes.append((-x, w))
        k += 1
    _TS[key] = nodes
    return nodes


def CS(t, hw):
    """C_m(t), S_m(t), m = 0..2(NB-1)."""
    MM = 2 * (NB - 1)
    C = [mp.mpf(0)] * (MM + 1); Sn = [mp.mpf(0)] * (MM + 1)
    lo, hi = -L2, L2 - t
    if hi <= lo: return C, Sn
    bps = sorted(set([lo, hi] + [b for b in (-L2 + DELTA, L2 - DELTA, -L2 - t, -L2 + DELTA - t, L2 - DELTA - t)
                                 if lo < b < hi]))
    for a, b in zip(bps[:-1], bps[1:]):
        if b - a <= 0: continue
        mid = (a + b) / 2
        flat = abs(mid) <= L2 - DELTA and abs(mid + t) <= L2 - DELTA
        if flat:                                          # b_t = 1 on [a, b]: exact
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
                e1 = mp.expj(OMEGA * w)
                z = mp.mpc(1)
                C[0] += f
                for m in range(1, MM + 1):
                    z *= e1
                    C[m] += f * z.real; Sn[m] += f * z.imag
    return C, Sn


def Amat(t, hw):
    C, Sn = CS(t, hw)
    A = [[mp.mpf(0)] * NB for _ in range(NB)]
    for l in range(NB):
        cl, sl = mp.cos(OMEGA * l * t), mp.sin(OMEGA * l * t)
        for k in range(NB):
            m1, m2 = k + l, k - l
            s2 = Sn[abs(m2)] * (1 if m2 > 0 else (-1 if m2 < 0 else 0))
            A[k][l] = (C[m1] * cl - Sn[m1] * sl + C[abs(m2)] * cl + s2 * sl) / 2
    for k in range(NB):
        for l in range(k):
            s = (A[k][l] + A[l][k]) / 2; A[k][l] = s; A[l][k] = s
    return A


def _worker(args):
    t, hw = args
    mp.mp.dps = DPS
    return Amat(mp.mpf(t), hw)


# ---------------------------------------------------------------- Lambda (exact multiples of log q)
def lambdas(nmax):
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


def madd(A, B, s=1):
    return [[A[i][j] + s * B[i][j] for j in range(NB)] for i in range(NB)]


def mscale(A, s):
    return [[A[i][j] * s for j in range(NB)] for i in range(NB)]


def geig(Q, Nm):
    Lc = mp.cholesky(mp.matrix(Nm))
    Li = mp.inverse(Lc)
    X = Li * mp.matrix(Q) * Li.T
    X = (X + X.T) / 2
    ev = mp.eigsy(X, eigvals_only=True)
    return sorted([ev[i] for i in range(len(ev))])


def assemble(hw, ht, pool, lam, combn):
    # t nodes for the arch integral
    bps = [mp.mpf(0), DELTA, L - 2 * DELTA, L - DELTA, L]
    pieces = []
    for a, b in zip(bps[:-1], bps[1:]):
        k = int(mp.ceil((b - a) / (mp.mpf(1) / 4)))
        for i in range(k):
            pieces.append((a + (b - a) * i / k, a + (b - a) * (i + 1) / k))
    tn = []
    for a, b in pieces:
        mid, half = (a + b) / 2, (b - a) / 2
        for x, w in ts_nodes(ht):
            tn.append((mid + half * x, w * half))
    jobs = [(mp.mpf(0), hw)] + [(t, hw) for t, _ in tn] + [(mp.log(n), hw) for n in combn]
    res = pool.map(_worker, jobs, chunksize=4)
    A0 = res[0]
    At = res[1:1 + len(tn)]
    Acomb = res[1 + len(tn):]
    I108 = [[mp.mpf(0)] * NB for _ in range(NB)]; Iz = [[mp.mpf(0)] * NB for _ in range(NB)]
    for (t, w), A in zip(tn, At):
        if t <= 0: continue                               # A0 - A(0) = 0
        k108 = w * mp.exp(-t / 2) / (-mp.expm1(-t))
        kz = w * mp.exp(-t / 2) / (-mp.expm1(-2 * t))
        for i in range(NB):
            for j in range(NB):
                d = A0[i][j] - A[i][j]
                I108[i][j] += d * k108; Iz[i][j] += d * kz
    tail108 = mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + k) * L) / (mp.mpf(1) / 2 + k), [0, mp.inf])
    tailz = mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + 2 * k) * L) / (mp.mpf(1) / 2 + 2 * k), [0, mp.inf])
    c108 = mp.log(mp.mpf(108) / (4 * mp.pi ** 2)) + 2 * mp.digamma(mp.mpf(1) / 2)
    cz = mp.digamma(mp.mpf(1) / 4) - mp.log(mp.pi)
    K108 = [[A0[i][j] * (c108 + 2 * tail108) + 2 * I108[i][j] for j in range(NB)] for i in range(NB)]
    Kz = [[A0[i][j] * (cz + 2 * tailz) + 2 * Iz[i][j] for j in range(NB)] for i in range(NB)]
    comb = {}
    for r in ('Z0', 'eta', 'zeta'):
        Cm = [[mp.mpf(0)] * NB for _ in range(NB)]
        for n, A in zip(combn, Acomb):
            v = lam[r].get(n, 0)
            if v:
                f = 2 * v / mp.sqrt(n)
                for i in range(NB):
                    for j in range(NB):
                        Cm[i][j] += f * A[i][j]
        comb[r] = Cm
    # M0 = int g_k cosh(w/2)
    M0 = []
    for k in range(NB):
        f = lambda w, k=k: mp.cos(OMEGA * k * w) * beta(w) * mp.cosh(w / 2)
        M0.append(mp.quad(f, [-L2, -L2 + DELTA, 0, L2 - DELTA, L2]))
    pole = [[2 * M0[i] * M0[j] for j in range(NB)] for i in range(NB)]
    Q = {'Z0': madd(K108, comb['Z0'], -1), 'zeta': madd(Kz, comb['zeta'], -1), 'eta': madd(K108, comb['eta'], -1)}
    Q['H = Z0+eta+etabar'] = madd(Q['Z0'], mscale(Q['eta'], 2))
    Q['W_Z0 (pole in)'] = madd(Q['Z0'], pole)
    Q['W_zeta (pole in)'] = madd(Q['zeta'], pole)
    Q['W_H (pole in)'] = madd(Q['H = Z0+eta+etabar'], pole)
    Q['W_eta'] = Q['eta']
    eig = {k: geig(v, A0) for k, v in Q.items()}
    return eig, len(tn)


if __name__ == '__main__':
    nmax = N * N if DOUBLE else N - 1
    lam = lambdas(nmax)
    combn = sorted(n for n in set(lam['zeta']) | set(lam['eta']) | set(lam['Z0']) if mp.log(n) < L)
    out = {'N': N, 'double': DOUBLE, 'L': str(L), 'dps': DPS, 'comb_terms': len(combn)}
    with mpc.get_context("fork").Pool(NPROC) as pool:
        levels = {}
        for tag, hw, ht in (('coarse', mp.mpf(2) ** -6, mp.mpf(2) ** -5), ('fine', mp.mpf(2) ** -7, mp.mpf(2) ** -6)):
            t1 = time.time()
            eig, ntn = assemble(hw, ht, pool, lam, combn)
            levels[tag] = eig
            print('[%7.1fs] level %s: %d t-nodes, %d comb terms, %.1fs' % (time.time() - T0, tag, ntn, len(combn), time.time() - t1), flush=True)
    for k in levels['fine']:
        ef, ec = levels['fine'][k], levels['coarse'][k]
        dev = max(abs(a - b) for a, b in zip(ef, ec))
        neg = sum(1 for x in ef if x < -dev * 10)
        pos = sum(1 for x in ef if x > dev * 10)
        out[k] = {'eig_fine': [mp.nstr(x, 20) for x in ef], 'eig_coarse': [mp.nstr(x, 20) for x in ec],
                  'max_level_dev': mp.nstr(dev, 5), 'inertia (+,0,-) at 10x level dev': [pos, len(ef) - pos - neg, neg]}
        print('%-20s inertia %s  level dev %s  lowest three %s' % (k, out[k]['inertia (+,0,-) at 10x level dev'],
              mp.nstr(dev, 3), [mp.nstr(x, 8) for x in ef[:3]]), flush=True)
    fn = 'mp_window_%d%s.json' % (N, '_double' if DOUBLE else '')
    json.dump(out, open(os.path.join(HERE, fn), 'w'), indent=1)
    print('[%7.1fs] wrote %s' % (time.time() - T0, fn))
