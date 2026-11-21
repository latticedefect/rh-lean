# Quick test (not a receipt), continuation of profile_lp.py: the best smooth-profile excess E(x) at a FIXED knot spacing s
# (in integers), as x grows, to read its exponent. Same LP (m = 1, all integer q >= 2, R >= 0 and signed).
import numpy as np, sys
sys.path.insert(0, 'intake/raw/plans_2026-11-21/level_z/scratch')
from scipy.optimize import linprog
import profile_lp as P0

P = P0.primes_upto(40000)
T = 2.5
print(f"{'s':>4} {'L':>6} {'B':>5} {'sign':>7} {'xi':>6} {'x':>7} {'E':>9} {'E/x':>9} {'E/sqrt x':>9} {'Gz(x)':>8}")
for s_int in [40, 20]:
    for L in [500, 1000, 2000, 4000]:
        B = int(round(T * L / s_int))
        if B > 260: continue
        qs, C, obj = P0.setup(L, T, B)
        for sign in [False]:
            best = None
            for xi in np.linspace(0.4, 2.4, 41):
                x = xi * L
                rhs = np.maximum(x / qs - 1, 0.0)
                bounds = [(0, None)] * (B + 1) if sign else [(None, None)] * (B + 1)
                bounds[-1] = (0, 0)
                r = linprog(obj, A_ub=-C, b_ub=-rhs, bounds=bounds, method='highs')
                if r.status != 0: continue
                E = r.fun - (x * np.log(x) - (1 + P0.GAMMA) * x)
                if best is None or E / x < best[1] / best[0]:
                    best = (x, E, xi, r.x)
            x, E, xi, a = best
            print(f"{s_int:>4} {L:>6} {B:>5} {('R>=0' if sign else 'signed'):>7} {xi:>6.2f} {x:>7.0f} {E:>9.3f} {E / x:>9.5f} "
                  f"{E / np.sqrt(x):>9.4f} {P0.Gz(x, P):>8.3f}", flush=True)
            np.save(f'intake/raw/plans_2026-11-21/level_z/scratch/profile_s{s_int}_L{L}.npy', a)
