"""Quick test (not a receipt): the zero density from the primes as the lift weight (battery.py's sixth choice).
r_N(tau) = (1/pi) (k(tau) - 2 sum_{n <= N} Lambda(n) n^{-1/2} cos(tau log n)), N = 68 = 4 x for the widest window x = 17: by the
explicit formula D_zeta(x) = int ghat_x^2 8 sin^2(tau log 2) r_N dtau (the primes past x drop out on these windows), so the
weight uses no zero. W5: D_B = sum_f (8 - t2^2) sum_lifts r_N(tau) ghat^2. Scored as in battery.py (spread over the 8 windows),
and the negative part: the share of sum |term| carried by lifts with r_N < 0 (a pinned form needs every weight >= 0).
Run (repository root): sage -python intake/raw/plans_2026-11-20/latch_battery/scratch/battery_primes.py
"""
import os, sys, json, time, importlib.util
import numpy as np
from multiprocessing import Pool
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import battery as bt
be = bt.be
LEVELS = [263, 1009, 2003]
NMAX = 68
WN = [(n, be.vonmangoldt(n) / np.sqrt(n)) for n in range(2, NMAX + 1) if be.vonmangoldt(n)]


def rN(t):
    t = np.abs(t)
    return (be.archK(t) - 2 * sum(w * np.cos(t * np.log(n)) for n, w in WN)) / np.pi


def task(args):
    e, x = args
    d = bt.WIN[x]
    t2 = np.array(e['t2'])
    th = np.arccos(np.clip(t2 / (2 * np.sqrt(2.0)), -1, 1))
    K = int(bt.T1 * bt.L2 / (2 * np.pi)) + 2
    ks = np.arange(-K, K + 1)
    pos = neg = 0.0
    for s in (1, -1):
        fr = ((s * th)[:, None] + 2 * np.pi * ks[None, :]) / bt.L2
        m = np.abs(fr) <= bt.T1
        g2 = np.zeros_like(fr)
        g2[m] = be.cos_transform(d['gv'], d['wn'], d['wt'], np.abs(fr[m])) ** 2
        r = np.where(m, rN(fr), 0.0)
        term = (8 - t2 ** 2)[:, None] * r * g2
        pos += term[term > 0].sum(); neg += term[term < 0].sum()
    return dict(p=e['p'], x=x, W5=float(pos + neg), neg_share=float(-neg / (pos - neg)))


if __name__ == '__main__':
    t0 = time.time()
    with Pool(15) as pool:
        eigs = pool.map(bt.eig, LEVELS)
    bt.init()
    with Pool(15, initializer=bt.init) as pool:
        rows = pool.map(task, [(e, x) for e in eigs for x in bt.XS])
    taus = np.linspace(1, 3000, 300000)
    print(f"r_N < 0 on {np.mean(rN(taus) < 0):.1%} of tau in [1, 3000]; min r_N = {rN(taus).min():.2f}, mean {rN(taus).mean():.2f}")
    for e in eigs:
        rs = sorted((r for r in rows if r['p'] == e['p']), key=lambda r: r['x'])
        R = np.array([r['W5'] / bt.WIN[r['x']]['D'] for r in rs])
        print(f"p {e['p']:5d} dim {e['dim']:4d}: W5 spread {R.max() / R.min():.3f}  per window (normalised) "
              + " ".join(f"{v / R.mean():.3f}" for v in R) + "  | negative share " + " ".join(f"{r['neg_share']:.2f}" for r in rs))
    print(f"elapsed {time.time() - t0:.0f} s")
