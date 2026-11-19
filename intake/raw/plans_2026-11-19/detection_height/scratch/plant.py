"""Quick test (not a receipt): an off-line pair planted in the rotating lattice, at every phase of the turn.

Tom, 2026-11-19: "the lattice is rotating", "what if the whole lattice is rotating that is relativity with time", then, on
planting the pair in the rotating lattice: "in fact if you do that you get pi/4 which is the quarter turn".

The rotating lattice (steer.py): s_n with θ(s_n) = (n − 3/2)π, θ the Kerr phase (Riemann–Siegel theta). Two ways to plant
the quadruple ½ ± δ ± iγ0 with θ(γ0) = (n − 3/2)π + φ, 0 < φ < π, between s_n and s_{n+1}:
  collide  s_n and s_{n+1} taken out (two zeros left the line as the pair: the count is kept);
  add      the lattice kept whole, the pair added.
For each φ (in eighths of π), the first level x* at which a photon-free window sees the pair (detect.py's D > 1), by bisection.
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/plant.py [n] [delta]
"""
import math, sys, time
import mpmath as mp
sys.path.insert(0, __import__('os').path.dirname(__file__))
import detect as dt
import steer as st


def D_at(x, zeros, gamma0, delta):
    dt.ZEROS[:] = zeros
    mp.mp.dps = int(6 * x + 40)
    J = int(math.ceil((float(gamma0) + 40) * math.log(x) / 2 / math.pi)) + 6
    return dt.detect(mp.mpf(x), mp.mpf(gamma0), mp.mpf(delta), J)


def threshold(zeros, gamma0, delta, lo=2.5, hi=14.0, steps=9):
    if D_at(hi, zeros, gamma0, delta) <= 1:
        return float('inf')
    for _ in range(steps):
        mid = math.sqrt(lo * hi)
        if D_at(mid, zeros, gamma0, delta) > 1:
            hi = mid
        else:
            lo = mid
    return math.sqrt(lo * hi)


if __name__ == '__main__':
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    delta = float(sys.argv[2]) if len(sys.argv) > 2 else 0.3
    ROT = st.rotation_points()
    sn, sn1 = mp.mpf(ROT[n - 1]), mp.mpf(ROT[n])
    print(f'lattice points s_{n} = {mp.nstr(sn, 10)}, s_{n+1} = {mp.nstr(sn1, 10)}; delta = {delta}', flush=True)
    collide = [z for i, z in enumerate(ROT) if i not in (n - 1, n)]
    fracs = [float(f) for f in sys.argv[3].split(',')] if len(sys.argv) > 3 else [k / 8 for k in range(1, 8)]
    which = sys.argv[4] if len(sys.argv) > 4 else 'both'
    for fr in fracs:
        phi = fr * mp.pi; k = fr * 8
        mp.mp.dps = 40
        target = (n - mp.mpf(3) / 2) * mp.pi + phi
        g0 = mp.findroot(lambda u: mp.siegeltheta(u) - target, sn + (sn1 - sn) * fr)
        t0 = time.time()
        xc = threshold(collide, g0, delta, steps=12) if which in ('both', 'collide') else float('nan')
        xa = threshold(ROT, g0, delta, steps=12) if which in ('both', 'add') else float('nan')
        print(f'phi = {fr:.5f} pi: gamma0 = {mp.nstr(g0, 10)}  x* collide = {xc:.4f} (2pi x* = {2*math.pi*xc:.2f})  '
              f'x* add = {xa:.4f} (2pi x* = {2*math.pi*xa:.2f})  ({time.time()-t0:.0f}s)', flush=True)
