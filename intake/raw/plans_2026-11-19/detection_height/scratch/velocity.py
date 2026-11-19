"""Quick test (not a receipt): is a planted pair seen by its velocity, or by its height?

Tom, 2026-11-19: "Yes, do that" (put ym_gap's ZeroPair onto the window ladder). ym_gap `YMGap/ZeroPair.lean`: with time
t = log x, a zero β + iγ and its mirror 1 − β + iγ grow like x^β and x^{1−β}; their velocity is tanh((β − ½) log x)
(`velocity_mirror`), zero exactly on the line (the extremal hole). detect.py: a planted pair at height γ₀ is seen from the level
x* ≈ γ₀/2π, with little dependence on δ = β − ½ at δ = 0.3, 0.05. Here, the same model (ζ's zeros to 1500, the density above,
photon-free), at γ₀ = 27.6 and 46.2 and δ from 0.4 to 0.005: x* by bisection in log x, the velocity tanh(δ log x*) and
δ log x* at detection, and log10 of the per-level steering price λ (minimizer: about −5 per level) for comparison with δ².
Run (repo root): sage -python intake/raw/plans_2026-11-19/detection_height/scratch/velocity.py [gamma0 ...]
"""
import math, sys, os, time
import mpmath as mp
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import detect as dt


def D_at(x, g0, de):
    mp.mp.dps = int(6 * x + 50)
    J = int(math.ceil((g0 + 40) * math.log(x) / 2 / math.pi)) + 6
    return dt.detect(mp.mpf(x), mp.mpf(g0), mp.mpf(de), J)


def threshold(g0, de, lo=3.0, hi=24.0, steps=11):
    if D_at(hi, g0, de) <= 1: return float('inf')
    for _ in range(steps):
        mid = math.sqrt(lo * hi)
        if D_at(mid, g0, de) > 1: hi = mid
        else: lo = mid
    return math.sqrt(lo * hi)


gs = [float(a) for a in sys.argv[1:]] or [27.6, 46.2]
for g0 in gs:
    for de in (0.4, 0.3, 0.2, 0.1, 0.05, 0.02, 0.01, 0.005):
        t0 = time.time()
        xs = threshold(g0, de)
        v = math.tanh(de * math.log(xs)) if xs < float('inf') else float('nan')
        print(f'gamma0 {g0:5.1f} delta {de:6.3f}: x* {xs:7.3f} (2pi x*/gamma0 {2*math.pi*xs/g0:5.2f}); velocity tanh(delta log x*) {v:.4f}, '
              f'delta log x* {de*math.log(xs):.4f}, log10 delta^2 {2*math.log10(de):+.2f}  ({time.time()-t0:.0f}s)', flush=True)
