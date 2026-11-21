# Quick test (not a receipt): precision checks of the profile LP and the shape minimum (Tom: "precssion error").
# 1. Each saved LP profile re-evaluated at 50 digits: the hats are exact rationals (d B/(L T) - b), the coefficients are
#    taken as exact binary floats; D_q - (x/q - 1)^+ for every q >= 2, log Z, E = log Z - main, and Gz(x), all in mpmath.
# 2. One LP re-solved with HiGHS tolerances 1e-10 instead of the default 1e-7.
import numpy as np, mpmath as mp, sys, re
sys.path.insert(0, 'intake/raw/plans_2026-11-21/level_z/scratch')
import profile_lp as P0
from scipy.optimize import linprog
mp.mp.dps = 50
GAMMA = mp.euler
T = mp.mpf('2.5')
P = P0.primes_upto(12000)

def Gz_mp(x):
    tot = mp.mpf(0)
    for p in P:
        if p > x: break
        lp = mp.log(p); q = int(p)
        while q <= x:
            tot += lp * (x / q - 1); q *= int(p)
    return tot - x * mp.log(x) + (1 + GAMMA) * x

rows = {}
for line in open('intake/raw/plans_2026-11-21/level_z/scratch/profile_lp_scaling.out'):
    f = line.split()
    if len(f) == 10 and f[0].isdigit():
        rows[(int(f[0]), int(f[1]))] = (int(f[2]), mp.mpf(f[4]), float(f[6]))
print(f"{'s':>3} {'L':>5} {'x':>6} {'E (float, run)':>15} {'E (50 digits)':>16} {'min slack over q':>18} {'Gz(x) (50 digits)':>18}")
for (s_int, L), (B, xi, E_float) in sorted(rows.items()):
    a = np.load(f'intake/raw/plans_2026-11-21/level_z/scratch/profile_s{s_int}_L{L}.npy')
    A = [mp.mpf(float(v)) for v in a]
    x = xi * L
    dmax = int(2.5 * L)
    # R(d) = sum_b a_b max(0, 1 - |d B /(L T) - b|): only b = floor(u), floor(u)+1 contribute, u = d B / (L T)
    R = [mp.mpf(0)] * (dmax + 1)
    for d in range(1, dmax + 1):
        u = mp.mpf(d) * B / (L * T)
        b0 = int(mp.floor(u)); fr = u - b0
        val = mp.mpf(0)
        if b0 <= B: val += A[b0] * (1 - fr)
        if b0 + 1 <= B: val += A[b0 + 1] * fr
        R[d] = val
    logZ = mp.fsum(R[d] * mp.log(d) for d in range(2, dmax + 1))
    E = logZ - (x * mp.log(x) - (1 + GAMMA) * x)
    mins = None
    for q in range(2, dmax + 1):
        D = mp.fsum(R[j] for j in range(q, dmax + 1, q))
        sl = D - max(x / q - 1, mp.mpf(0))
        if mins is None or sl < mins: mins = sl
    print(f"{s_int:>3} {L:>5} {float(x):>6.0f} {E_float:>15.6f} {float(E):>16.9f} {float(mins):>18.3e} {float(Gz_mp(x)):>18.9f}", flush=True)

# 2. tight-tolerance re-solve
L, s_int = 2000, 20; B = int(round(2.5 * L / s_int)); x = 2.4 * L
qs, C, obj = P0.setup(L, 2.5, B)
rhs = np.maximum(x / qs - 1, 0.0)
bounds = [(None, None)] * (B + 1); bounds[-1] = (0, 0)
for tol in [1e-7, 1e-10]:
    r = linprog(obj, A_ub=-C, b_ub=-rhs, bounds=bounds, method='highs',
                options={'primal_feasibility_tolerance': tol, 'dual_feasibility_tolerance': tol})
    E = r.fun - (x * np.log(x) - (1 + float(mp.euler)) * x)
    print(f"re-solve s=20 L=2000 x=4800 with tolerance {tol:g}: E = {E:.6f}, max constraint violation = {max(0, (rhs - C @ r.x).max()):.2e}")
