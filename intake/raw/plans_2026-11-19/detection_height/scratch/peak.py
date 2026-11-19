"""Quick test (not a receipt): does the hardest window sit at the Kerr phase's turning point?

Tom, 2026-11-19: "holy shit its the wave function the dice becomes a coin flip but remembers what it was", "chase this it
feels right". ζ(½ + it) = e^{−iθ(t)} Z(t): the phase θ (the rotating lattice) remembers how many sign flips of the real Z are owed.
θ turns backward until θ'(t₀) = 0 (t₀ near 2π, where ½ log(t/2π) changes sign) and forward after; no zero can sit where it turns
backward. minimizer.py: the hardest photon-free window's |ĝ|² peaks at 7.75, 7.25, 7.0, 6.75, 6.75, 6.75, 6.5 at levels
3 … 10 (grid 0.25). Here: t₀ exactly, and the peak found to 1e-6 at levels 3 … 12, for ζ's zeros and for the rotating lattice.
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/peak.py [levels]
"""
import math, sys, time
import mpmath as mp
sys.path.insert(0, __import__('os').path.dirname(__file__))
import detect as dt
import minimizer as mz
import steer as st


def g2(c, a, J, tau):
    f = dt.Fvec(mp.mpf(tau), a, J)
    return sum(ci * fi for ci, fi in zip(c, f)) ** 2


def peak(c, a, J):
    grid = [0.25 * k for k in range(1, 81)]
    vals = [g2(c, a, J, t) for t in grid]
    k = max(range(len(grid)), key=lambda i: vals[i])
    lo, hi = grid[max(k - 1, 0)], grid[min(k + 1, len(grid) - 1)]
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(40):   # golden section for the maximum
        m1, m2 = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if g2(c, a, J, m1) > g2(c, a, J, m2):
            hi = m2
        else:
            lo = m1
    return (lo + hi) / 2


if __name__ == '__main__':
    mp.mp.dps = 40
    t0 = mp.findroot(lambda t: mp.siegeltheta(t, derivative=1), 6.3)
    print(f"theta'(t0) = 0 at t0 = {mp.nstr(t0, 15)}  (2pi = {mp.nstr(2 * mp.pi, 15)}; theta(t0) = {mp.nstr(mp.siegeltheta(t0), 12)})",
          flush=True)
    levels = [float(t) for t in sys.argv[1].split(',')] if len(sys.argv) > 1 else [3, 4, 5, 6, 7, 8, 10, 12]
    ZETA = list(dt.ZEROS); ROT = st.rotation_points()
    for x in levels:
        out = []
        for name, zs in (('zeta', ZETA), ('rotation', ROT)):
            dt.ZEROS[:] = zs
            mp.mp.dps = int(7 * x + 50)
            J = int(math.ceil((2 * math.pi * x + 45) * math.log(x) / 2 / math.pi)) + 8
            tt = time.time()
            a, lam, c, low = mz.minimiser(mp.mpf(x), J)
            out.append(f'{name}: peak {peak(c, a, J):.6f} lambda {float(lam):.3e} ({time.time()-tt:.0f}s)')
        print(f'x {x:5.2f}: ' + '   '.join(out), flush=True)
