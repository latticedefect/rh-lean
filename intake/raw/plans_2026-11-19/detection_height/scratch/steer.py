"""Quick test (not a receipt): what sets the price of steering round each new band of zeros?

Tom, 2026-11-19: "with complex time we have the radius/pi rotation and some sort of weird flipping that should transfer
positivity", "I think we'll get a weird sense of what e and pi are out of this problem", "test the flip" / "Yes, test that"
(on the steering). minimizer.py: the hardest photon-free window of every level sits below the first zero (|ĝ|² peaks near
τ ≈ 7); each level up it must also steer round the zeros of one more band, about 2π high, and the minimum drops by about 1e-5.

Three zero sets in the same zero-side model (minimizer.py, the smooth density above height 1500):
  zeta     ζ's zeros (PARI);
  rotation the points where the Kerr phase θ(t) = arg Γ(¼ + it/2) − (t/2) log π has turned by a further π:
           θ(s_n) = (n − 3/2)π, n = 1, 2, ... (where the zeros would sit if S(t) = 0; θ(t) ≈ (t/2) log(t/2πe) − π/8,
           so these points carry only e and π);
  flipped  ζ's zeros with the top band (2π(x − 1), 2πx] reflected about its centre (the band flipped, nothing else moved).
For each, the photon-free minimum at levels 3 … 10 and the factor from one level to the next.
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/steer.py
"""
import math, sys, time
import mpmath as mp
sys.path.insert(0, __import__('os').path.dirname(__file__))
import detect as dt
import minimizer as mz

ZETA = list(dt.ZEROS)


def rotation_points():
    mp.mp.dps = 40
    pts, n = [], 1
    t = mp.mpf(14)
    while True:
        target = (n - mp.mpf(3) / 2) * mp.pi
        t = mp.findroot(lambda u: mp.siegeltheta(u) - target, t)
        if t > dt.H:
            break
        pts.append(mp.nstr(t, 35)); n += 1
        t = t + 2 * mp.pi / mp.log(t / (2 * mp.pi))   # next guess: one mean spacing up
    return pts


def flipped(x):
    lo, hi = 2 * math.pi * (x - 1), 2 * math.pi * x
    out = []
    for z in ZETA:
        g = mp.mpf(z)
        out.append(mp.nstr(lo + hi - g, 35) if lo < g <= hi else z)
    return out


def lam(x, zeros):
    dt.ZEROS[:] = zeros
    mp.mp.dps = int(7 * x + 50)
    J = int(math.ceil((2 * math.pi * x + 45) * math.log(x) / 2 / math.pi)) + 8
    a, lv, c, low = mz.minimiser(mp.mpf(x), J)
    return lv


if __name__ == '__main__':
    levels = [float(t) for t in sys.argv[1].split(',')] if len(sys.argv) > 1 else [3, 4, 5, 6, 7, 8, 9, 10]
    ROT = rotation_points()
    print(f'rotation points: {len(ROT)} below {dt.H} (zeta: {len(ZETA)}); first: ' + ', '.join(mp.nstr(mp.mpf(p), 8) for p in ROT[:6]) +
          '; zeta: ' + ', '.join(mp.nstr(mp.mpf(z), 8) for z in ZETA[:6]), flush=True)
    rows = {}
    for x in levels:
        t0 = time.time()
        r = {'zeta': lam(x, ZETA), 'rotation': lam(x, ROT), 'flipped': lam(x, flipped(x))}
        rows[x] = r
        print(f'x {x:5.2f}: zeta {float(r["zeta"]):.4e}  rotation {float(r["rotation"]):.4e}  flipped-top-band {float(r["flipped"]):.4e}'
              f'   rotation/zeta {float(r["rotation"] / r["zeta"]):.3f}  flipped/zeta {float(r["flipped"] / r["zeta"]):.3f}  ({time.time()-t0:.0f}s)',
              flush=True)
    xs = sorted(rows)
    for k in ('zeta', 'rotation', 'flipped'):
        print(f'{k:9s} per-level factor: ' + '  '.join(f'{xs[i]:.0f}->{xs[i+1]:.0f}: {float(rows[xs[i+1]][k] / rows[xs[i]][k]):.3e}'
              for i in range(len(xs) - 1)))
