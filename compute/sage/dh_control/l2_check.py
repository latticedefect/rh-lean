import mpmath as mp, multiprocessing as mpc
from common import *
mp.mp.dps = 25
def z(t):
    t = mp.mpf(t)
    return float(mp.sign(Lam_Bc(-1)(mp.mpc(0.5, t)).real))
if __name__ == '__main__':
    ts = [40 + k * 0.004 for k in range(5001)]
    with mpc.get_context('fork').Pool(6) as p:
        s = p.map(z, ts, chunksize=20)
    sc = [ts[k] for k in range(len(ts) - 1) if s[k] != s[k + 1]]
    print('L2 fine-grid (0.004) sign changes in [40,60]: %d' % len(sc))
    print(', '.join('%.3f' % x for x in sc))
    gaps = [(sc[k + 1] - sc[k], sc[k]) for k in range(len(sc) - 1)]
    print('smallest gaps:', sorted(gaps)[:4])
