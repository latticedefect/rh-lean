"""Low side (three variants) + high side with density-hypothesis row counts R = 1 - delta (best case).

High exponent (paper eq. common-high-exponent at d = h, general geometry):
  E = (1+delta)/2 (1 - l_y + ell) - sigma0 - h/6 - ell - delta ell/2 + x delta ell + h R + h delta/2,
  h = 1 + ell - l_x, need E < 0 for delta in [1/50, 5/6], x in [0, 1/2].
Also: small rows h(17/50 - 1/6) < l_y/2; central h < sigma0.
"""
import itertools
def low_sigma(lx, ly, ell, coeff, rescaled):
    b, M = ly - lx, lx + ly
    ds = [ell * j / 8 for j in range(9)] if rescaled else [0.0]
    if rescaled and (lx < ell or ly < ell): return None
    if min(ly - d - 11 * b / 6 for d in ds) < 0: return None
    low = max(lx/2 + b/12 - d + max(0.0, (1 + coeff*ell - 2*M + d)/4)/2 for d in ds) + max(0.0, M - 1)/2
    return low + 5/6 - lx/3 - ell/6
def high_ok(lx, ly, ell, s0):
    h = 1 + ell - lx
    if h * (17/50 - 1/6) >= ly / 2 or h >= s0: return False
    for i in range(41):
        d = 1/50 + (5/6 - 1/50) * i / 40
        for x in (0.0, 0.25, 0.5):
            E = (1+d)/2*(1 - ly + ell) - s0 - h/6 - ell - d*ell/2 + x*d*ell + h*(1 - d) + h*d/2
            if E >= 0: return False
    return True
grid = [i / 48 for i in range(0, 2 * 48 + 1)]
for name, coeff, resc in [("current design", 3, True), ("primes averaged, rescaled kept", 1, True),
                          ("primes averaged, marked-only", 1, False)]:
    best = None
    for lx, ly in itertools.product(grid, grid):
        if ly < lx: continue
        for k in range(0, 49):
            ell = k / 24
            s0 = low_sigma(lx, ly, ell, coeff, resc)
            if s0 is None or (best and s0 >= best[0]): continue
            if high_ok(lx, ly, ell, s0): best = (s0, lx, ly, ell, 1 + ell - lx)
    print(f"{name:34s}", f"sigma0 = {best[0]:.4f}  l_x={best[1]:.3f} l_y={best[2]:.3f} ell={best[3]:.3f} h={best[4]:.3f}" if best else "none")
