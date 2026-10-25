"""Low-side optimum of OpenAI's compensated probe with the geometry free (M + ell = 1 not imposed).

Unit: log of the unmarked theta scale Z. Variables: l_x = log X, l_y = log Y, ell = total slot length.
Signal exponent (paper eq. 5.11 with h := 1 + ell - l_x):  C(s) = s - 5/6 + l_x/3 + ell/6.
Low exponent (Prop. probe-low, paper 8559-8650, rescaled subset of length d in [0, ell]):
    l_x/2 + b/12 - d + loss(d)/2,   b = l_y - l_x,
    loss(d) = max(0, (1 + 3*ell - 2*M + d)/4),  M = l_x + l_y   (marked-row moment, paper 8116/8306)
    plus max(0, M - 1) if the rows outgrow the theta scale (unmarked moment: max{M, 2M - N}, N = 1).
Constraints: (L2) l_y - ell - 11 b / 6 >= 0 (Gram, worst d = ell); Y >= P; ell >= 0, b >= 0;
             (L3) l_x >= ell (rescaled term I(X/p, Y/p, Z)) -- toggled.
Boundary: sigma0 = low - (-5/6 + l_x/3 + ell/6) = 5/6 + (l_x - ell)/6 + b/12 + (loss terms).
High side NOT modelled here.
"""
import itertools


def sigma0(lx, ly, ell):
    b = ly - lx
    M = lx + ly
    low = max(lx / 2 + b / 12 - d + max(0.0, (1 + 3 * ell - 2 * M + d) / 4) / 2
              for d in [ell * k / 20 for k in range(21)])
    low += max(0.0, M - 1) / 2
    return low + 5 / 6 - lx / 3 - ell / 6


def feasible(lx, ly, ell, rescaled):
    b = ly - lx
    if ell < 0 or b < 0 or ly < ell:
        return False
    if ly - ell - 11 * b / 6 < 0:
        return False
    if rescaled and lx < ell:
        return False
    return True


print("check OpenAI point:", sigma0(17 / 48, 23 / 48, 1 / 6))
grid = [i / 96 for i in range(0, 4 * 96 + 1)]  # 0 .. 4 in steps of 1/96
for rescaled in (True, False):
    best = None
    for lx, ly in itertools.product(grid, grid):
        if ly < lx:
            continue
        for k in range(0, 97):
            ell = 2 * k / 96
            if not feasible(lx, ly, ell, rescaled):
                continue
            s = sigma0(lx, ly, ell)
            if best is None or s < best[0] - 1e-12:
                best = (s, lx, ly, ell)
    s, lx, ly, ell = best
    print(f"{'with' if rescaled else 'without'} X>=P: lowest sigma0 = {s:.5f} at "
          f"l_x={lx:.4f} l_y={ly:.4f} ell={ell:.4f}  (h = 1+ell-l_x = {1 + ell - lx:.4f})")
