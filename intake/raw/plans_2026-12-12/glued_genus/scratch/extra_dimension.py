"""Quick test (scratch, not a receipt): a harmonic polynomial of degree d raises a theta series' weight from n/2 to n/2 + d,
as if the lattice had 2d more dimensions. Check that the design breaks where those extra dimensions reach 24 (Delta):
(1) E8 (n = 8): zonal harmonic theta of degree 2, 4, 6 vanish on every shell; degree 8 is a multiple of Delta
    (shell sums proportional to tau(1..5) = 1, -24, 252, -1472, 4830): 8 + 2*8 = 24.
(2) E8 + E8 (n = 16): degree 2 vanishes; degree 4 is a multiple of Delta (8 + 8 + 2*4 = 24).
(3) the roots of both rank-16 classes are exactly 3-designs (Gegenbauer sums, lambda = 7).
Run: sage -python -I scratch/extra_dimension.py"""
import itertools
from fractions import Fraction
import numpy as np

def gegenbauer(lam, k, x):
    c0, c1 = x * 0 + 1, 2 * lam * x
    if k == 0: return c0
    for j in range(2, k + 1):
        c0, c1 = c1, (2 * x * (j - 1 + lam) * c1 - (j - 2 + 2 * lam) * c0) / j
    return c1

def zonal(d, lam, X, v):
    """Zonal harmonic of degree d about v, homogeneous: |x|^d |v|^d C_d^lam(<x,v>/(|x||v|)), on rows of X (floats)."""
    nx = np.sqrt((X * X).sum(1)); nv = np.sqrt((v * v).sum())
    t = (X @ v) / (nx * nv)
    return (nx * nv) ** d * gegenbauer(lam, d, t)

# E8 vectors in doubled coordinates up to |x|^2 = 10 (Sum y_i^2 = 8n <= 40)
def e8_shell_vectors(nmax):
    out = {n: [] for n in range(1, nmax + 1)}
    for parity in (0, 1):
        vals = [v for v in range(-6, 7) if v % 2 == parity]
        def rec(prefix, s):
            if len(prefix) == 8:
                if s > 0 and s % 8 == 0 and sum(prefix) % 4 == 0 and s // 8 <= nmax:
                    out[s // 8].append(prefix)
                return
            for v in vals:
                if s + v * v <= 8 * nmax: rec(prefix + [v], s + v * v)
        rec([], 0)
    return {n: np.array(vs, float) / 2 for n, vs in out.items()}

E8 = e8_shell_vectors(5)
print("E8 shell sizes:", [len(E8[n]) for n in range(1, 6)], "(240 sigma_3: 240, 2160, 6720, 17520, 30240)")
root = E8[1][0]
tau = [1, -24, 252, -1472, 4830]
for d in (2, 4, 6, 8):
    sums = [zonal(d, 3.0, E8[n], root).sum() for n in range(1, 6)]
    if d < 8:
        print(f"E8, degree {d}: shell sums {['%.3g' % s for s in sums]}  (expect all 0)")
    else:
        print(f"E8, degree 8: shell sums / first = {[round(s / sums[0], 6) for s in sums]}  (tau: {tau})")

# E8 + E8 vectors up to |x|^2 = 6, from pairs of E8 shells (shell 0 = the origin)
shells = {0: np.zeros((1, 8))}; shells.update({n: E8[n] for n in range(1, 4)})
def e8e8_shell(n):
    parts = []
    for a in range(0, n + 1):
        A, B = shells[a], shells[n - a]
        parts.append(np.hstack([np.repeat(A, len(B), 0), np.tile(B, (len(A), 1))]))
    return np.vstack(parts)
EE = {n: e8e8_shell(n) for n in range(1, 4)}
print("E8+E8 shell sizes:", [len(EE[n]) for n in range(1, 4)], "(480 sigma_7: 480, 61920, 1050240)")
v16 = np.concatenate([root, np.zeros(8)])
for d in (2, 4):
    sums = [zonal(d, 7.0, EE[n], v16).sum() for n in range(1, 4)]
    if d == 2:
        print(f"E8+E8, degree 2: shell sums {['%.3g' % s for s in sums]}  (expect all 0)")
    else:
        print(f"E8+E8, degree 4: shell sums / first = {[round(s / sums[0], 6) for s in sums]}  (tau: {tau[:3]})")

# design strength of the rank-16 roots (exact, Gegenbauer sums with lambda = 7)
def strength(V, r2, lam, kmax=8):
    G = V @ V.T
    vals, counts = np.unique(G, return_counts=True)
    for k in range(1, kmax + 1):
        S = sum(int(c) * gegenbauer(Fraction(lam), k, Fraction(int(round(v)), r2)) for v, c in zip(vals, counts))
        if S != 0: return k - 1, k, S
    return kmax, None, 0
E8E8_roots = np.vstack([np.hstack([E8[1] * 2, np.zeros((240, 8))]), np.hstack([np.zeros((240, 8)), E8[1] * 2])])  # doubled
D16_roots = []
for i in range(16):
    for j in range(i + 1, 16):
        for si in (1, -1):
            for sj in (1, -1):
                v = [0] * 16; v[i] = 2 * si; v[j] = 2 * sj; D16_roots.append(v)   # doubled
D16_roots = np.array(D16_roots, float)
for name, V in (("E8+E8 roots", E8E8_roots), ("D16+ roots", D16_roots)):
    t, k, S = strength(V, 8, 7)                  # doubled: |x|^2 = 8
    print(f"{name}: {len(V)} vectors, design strength {t} (first nonzero Gegenbauer sum at k = {k}: {S})")
