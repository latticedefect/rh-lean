"""
10_D4_projection_gravity.sage
D₄ root system, adjacency, Laplacian, triality partition,
and projection to FCC. 2026-06-29.
"""

import numpy as np

# ─── D₄ roots ────────────────────────────────────────────────────
d4_roots = []
for i in range(4):
    for j in range(i+1, 4):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0,0,0,0]; v[i] = si; v[j] = sj
                d4_roots.append(vector(QQ, v))

assert len(d4_roots) == 24
print(f"|Φ(D₄)| = {len(d4_roots)}")

# ─── Inner product distribution ──────────────────────────────────
ip_counts = {}
for i in range(24):
    for j in range(i+1, 24):
        ip = int(d4_roots[i].dot_product(d4_roots[j]))
        ip_counts[ip] = ip_counts.get(ip, 0) + 1

print(f"\nD₄ pair inner products:")
for ip in sorted(ip_counts.keys()):
    print(f"  ⟨α,β⟩={ip:+d}: {ip_counts[ip]}")

# ─── Adjacency (⟨α,β⟩=+1 neighbors) ─────────────────────────────
D4_adj = Matrix(ZZ, [[1 if i!=j and d4_roots[i].dot_product(d4_roots[j])==1 else 0
                       for j in range(24)] for i in range(24)])

reg = set(int(sum(D4_adj[i,j] for j in range(24))) for i in range(24))
print(f"\nD₄ adjacency: {D4_adj.nrows()}×{D4_adj.ncols()}, regularity={reg}")
assert reg == {8}

# ─── Eigenvalues ─────────────────────────────────────────────────
eigs = sorted([RR(e) for e in D4_adj.eigenvalues()], reverse=True)
# Collect with multiplicities
from collections import Counter
eig_mult = Counter(round(e, 1) for e in eigs)
print(f"\nD₄ adjacency eigenvalues:")
for ev in sorted(eig_mult.keys(), reverse=True):
    print(f"  λ={ev:+6.1f}  mult={eig_mult[ev]}")

print(f"Trace: {int(D4_adj.trace())}")

# ─── Laplacian ───────────────────────────────────────────────────
L_d4 = 8 * matrix.identity(ZZ, 24) - D4_adj
l_eigs = sorted([RR(e) for e in L_d4.eigenvalues()])
l_mult = Counter(round(e, 1) for e in l_eigs)
print(f"\nD₄ Laplacian eigenvalues:")
for ev in sorted(l_mult.keys()):
    print(f"  μ={ev:+6.1f}  mult={l_mult[ev]}")

gap = min(e for e in l_eigs if e > 0.01)
print(f"Spectral gap: {gap:.1f}")

# ─── Triality partition (by nonzero coordinate pairs) ─────────────
partitions = {}
for i, v in enumerate(d4_roots):
    key = tuple(sorted(k for k in range(4) if v[k] != 0))
    partitions.setdefault(key, []).append(i)

print(f"\nTriality partition (by coordinate pair):")
for key in sorted(partitions.keys()):
    print(f"  {key}: {len(partitions[key])} roots")
print(f"Pairs: {len(partitions)} = C(4,2) = 6")

# ─── Projection D₄ → ℝ³ (drop 4th coord) ────────────────────────
fcc_projs = set()
fcc_type = set()
for v in d4_roots:
    p = (int(v[0]), int(v[1]), int(v[2]))
    fcc_projs.add(p)
    if sum(1 for x in p if x != 0) == 2:
        fcc_type.add(p)

print(f"\nD₄ → ℝ³ projection:")
print(f"  distinct 3D points: {len(fcc_projs)}")
print(f"  FCC face-diagonal type: {len(fcc_type)}")
assert len(fcc_type) == 12

# ─── Compare with B₇(167) ────────────────────────────────────────
M_mod = BrandtModule(167)
B7 = M_mod.hecke_matrix(7)
print(f"\nB₇(167) vs D₄ adjacency:")
print(f"  B₇: {B7.nrows()}×{B7.ncols()}, reg={set(int(sum(B7[i,j] for j in range(15))) for i in range(15))}, trace={int(B7.trace())}")
print(f"  D₄: {D4_adj.nrows()}×{D4_adj.ncols()}, reg={reg}, trace={int(D4_adj.trace())}")
print(f"  24 - 15 = {24 - 15}")

print(f"\nDone.")
