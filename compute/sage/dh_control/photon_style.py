"""
photon_style.py -- port of the N_line / N_box certificate of photon_xi_count.sage (same grids: nl = 400 line points, ne = 400 edge points,
nh = 60 horizontal points, box [-1/2, 3/2] x [t1, t2], N_line = sign changes of Xi(1/2+it) on the line grid, N_box = sum of phase steps / 2 pi,
mismatch if |N_box - N_line| >= 0.1), applied to a completed function Xi(s) = Lambda(s) that is already symmetric (no (Lam(s)+Lam(1-s))/2 needed).
Usage: sage -python photon_style.py NAME t1 t2 [NPROC]     NAME in DH, ZK, L2, B0.5
"""
import sys, math, cmath
import multiprocessing as mpc
import mpmath as mp
from common import *
mp.mp.dps = 25
NAME = sys.argv[1]; T1 = float(sys.argv[2]); T2 = float(sys.argv[3]); NPROC = int(sys.argv[4]) if len(sys.argv) > 4 else 2
LAM = {'DH': Lam_DH, 'ZK': Lam_Bc(1), 'L2': Lam_Bc(-1), 'B0.5': Lam_Bc(0.5)}[NAME]

def val(xt):
    x, t = xt
    return complex(LAM(mp.mpc(x, t)))

if __name__ == '__main__':
    nl, ne, nh = 400, 400, 60
    tl = [T1 + (T2 - T1) * k / nl for k in range(nl + 1)]
    tr = [T1 + (T2 - T1) * k / ne for k in range(ne + 1)]
    sh = [-0.5 + 2.0 * k / nh for k in range(nh + 1)]
    with mpc.get_context('fork').Pool(NPROC) as pool:
        line = pool.map(val, [(0.5, t) for t in tl], chunksize=8)
        right = dict(zip(tr, pool.map(val, [(1.5, t) for t in tr], chunksize=8)))
        bot = pool.map(val, [(x, T1) for x in sh]); top = pool.map(val, [(x, T2) for x in sh])
    sc = [k for k in range(nl) if (line[k].real > 0) != (line[k + 1].real > 0)]
    seq = bot + [right[t] for t in tr] + top[::-1] + [right[t].conjugate() for t in reversed(tr)]
    seq += [seq[0]]
    steps = [cmath.phase(seq[k + 1] / seq[k]) for k in range(len(seq) - 1)]
    wnd = sum(steps) / (2 * math.pi)
    print('%-4s t in [%6.1f, %6.1f]: N_line = %2d | N_box = %7.3f (max phase step %.2f) -> %s%s' % (NAME, T1, T2, len(sc), wnd, max(abs(s) for s in steps),
          'all on line' if abs(wnd - len(sc)) < 0.1 else 'MISMATCH %.0f zeros not seen by the line count' % (wnd - len(sc)),
          '' if not sc else '   line zeros at ~ ' + ', '.join('%.2f' % tl[k] for k in sc[:40])), flush=True)
