"""
mp_cos_A.py -- adapted copy of mp_window.py (pontryagin_index, 2026-10-24): the function-independent part.
For one N (L = log N) and the cosine span g_k = cos(2 pi k w/L) beta(w), k = 0..15 (exactly mp_window.py's CS/Amat/ts_nodes/beta, copied
verbatim below), compute at 60 digits, at two quadrature levels (coarse (2^-6, 2^-5), fine (2^-7, 2^-6)):
  A0 = A(0) (= Nm),  A(log n) for every n = 2..N-1 (comb matrices, ALL n, not only n with Lambda != 0),
  I_C   = int_0^L (A0 - A(t)) e^{-t/2}/(1 - e^{-t}) dt      (Gamma_C kernels, any conductor)
  I_R0  = int_0^L (A0 - A(t)) e^{-t/2}/(1 - e^{-2t}) dt      (Gamma_R(s)   kernels, z0 = 1/4)
  I_R1  = int_0^L (A0 - A(t)) e^{-3t/2}/(1 - e^{-2t}) dt     (Gamma_R(s+1) kernels, z0 = 3/4)
  M0_k = int g_k cosh(w/2) dw.
The forms Q = Arch - Comb for any function are then assembled in mp_cos_Q.py from this pickle (A matrices are function independent).
Usage: python3 mp_cos_A.py N NPROC   -> mp_A_<N>.pkl
"""
import sys, os, json, math, time
import multiprocessing as mpc
import mpmath as mp

DPS = int(os.environ.get('MPDPS', '60'))
mp.mp.dps = DPS
HERE = os.path.dirname(os.path.abspath(__file__))
NB = 16
T0 = time.time()

N = int(sys.argv[1]) if len(sys.argv) > 1 else 46
DOUBLE = False
NPROC = int(sys.argv[2]) if len(sys.argv) > 2 else 12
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




# ---------------------------------------------------------------- function-independent assembly (new)
import pickle

def assemble_A(hw, ht, pool, combn):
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
    I = {k: [[mp.mpf(0)] * NB for _ in range(NB)] for k in ('C', 'R0', 'R1')}
    for (t, w), A in zip(tn, At):
        if t <= 0: continue
        ks = {'C': w * mp.exp(-t / 2) / (-mp.expm1(-t)),
              'R0': w * mp.exp(-t / 2) / (-mp.expm1(-2 * t)),
              'R1': w * mp.exp(-3 * t / 2) / (-mp.expm1(-2 * t))}
        for i in range(NB):
            for j in range(NB):
                d = A0[i][j] - A[i][j]
                for k in I: I[k][i][j] += d * ks[k]
    M0 = []
    for k in range(NB):
        f = lambda w, k=k: mp.cos(OMEGA * k * w) * beta(w) * mp.cosh(w / 2)
        M0.append(mp.quad(f, [-L2, -L2 + DELTA, 0, L2 - DELTA, L2]))
    return {'A0': A0, 'I': I, 'M0': M0, 'Acomb': {n: A for n, A in zip(combn, Acomb)}, 'ntn': len(tn)}


if __name__ == '__main__':
    combn = list(range(2, N))
    out = {'N': N, 'L': L, 'dps': DPS, 'levels': {}}
    with mpc.get_context("fork").Pool(NPROC) as pool:
        LEV = os.environ.get('MPLEVELS', 'coarse,fine').split(',')
        for tag, hw, ht in [x for x in (('coarse', mp.mpf(2) ** -6, mp.mpf(2) ** -5), ('fine', mp.mpf(2) ** -7, mp.mpf(2) ** -6)) if x[0] in LEV]:
            t1 = time.time()
            out['levels'][tag] = assemble_A(hw, ht, pool, combn)
            print('[%7.1fs] N=%d level %s: %d t-nodes, %d comb matrices, %.1fs' % (time.time() - T0, N, tag, out['levels'][tag]['ntn'], len(combn), time.time() - t1), flush=True)
    out['tails'] = {
        'C': mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + k) * L) / (mp.mpf(1) / 2 + k), [0, mp.inf]),
        'R0': mp.nsum(lambda k: mp.exp(-(mp.mpf(1) / 2 + 2 * k) * L) / (mp.mpf(1) / 2 + 2 * k), [0, mp.inf]),
        'R1': mp.nsum(lambda k: mp.exp(-(mp.mpf(3) / 2 + 2 * k) * L) / (mp.mpf(3) / 2 + 2 * k), [0, mp.inf])}
    out['elapsed_s'] = time.time() - T0
    pickle.dump(out, open('mp_A_%d.pkl' % N, 'wb'))
    print('[%7.1fs] wrote mp_A_%d.pkl' % (time.time() - T0, N), flush=True)
