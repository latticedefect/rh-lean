"""Variants of the low side with the slot primes averaged into the marked-row moment.

marked loss: current  (1 + 3 ell - 2M + d)/4   [paper 8116/8306]
             averaged (1 + 1 ell - 2M + d)/4   [hypothesis: family = rows x prime tuples]
compensation: 'rescaled' keeps I(X/p, Y/p, Z) (d ranges over [0, ell], needs X >= P, Y' = Y/P_J);
              'marked-only' drops it (d = 0 only, no X >= P).
"""
import itertools
def best(marked_coeff, rescaled):
    grid = [i / 48 for i in range(0, 3 * 48 + 1)]
    out = None
    for lx, ly in itertools.product(grid, grid):
        if ly < lx: continue
        b, M = ly - lx, lx + ly
        for k in range(0, 97):
            ell = 2 * k / 96
            ds = [ell * j / 12 for j in range(13)] if rescaled else [0.0]
            if rescaled and (lx < ell or ly < ell): continue
            if min(ly - d - 11 * b / 6 for d in ds) < 0: continue
            low = max(lx / 2 + b / 12 - d + max(0.0, (1 + marked_coeff * ell - 2 * M + d) / 4) / 2 for d in ds)
            low += max(0.0, M - 1) / 2
            s0 = low + 5 / 6 - lx / 3 - ell / 6
            if out is None or s0 < out[0] - 1e-12: out = (s0, lx, ly, ell, 1 + ell - lx)
    return out
for name, coeff, resc in [("current design", 3, True), ("primes averaged, rescaled kept", 1, True),
                          ("primes averaged, marked-only", 1, False)]:
    s0, lx, ly, ell, h = best(coeff, resc)
    print(f"{name:34s} sigma0 = {s0:.5f}  l_x={lx:.3f} l_y={ly:.3f} ell={ell:.3f} h={h:.3f}")
