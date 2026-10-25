"""
12_e8_curvature_from_7design.sage
Per-root moments Sum_beta (alpha.beta)^k of the E8 root system, and the 15x16
independent-set partition.
NOTE (corrected): by E8 Weyl-transitivity on the roots, the per-root moment is the
SAME for every root alpha at EVERY degree k -- uniform through degree 10 (verified in
the output, NOT anisotropic at degree 8). This uniformity IS the equivalence principle
(every cell sees the same 4th moment = 144 = cavity). The spherical 7-design property
(exact cubature against the sphere through degree 7, failing at 8) is a SEPARATE
statement that this per-root sum does not test. 2026-06-29.
"""

# ─── Build E8 roots ──────────────────────────────────────────────
# Type 1: all permutations of (±1, ±1, 0, 0, 0, 0, 0, 0) — 112 roots
# Type 2: (±1/2)^8 with even number of minus signs — 128 roots

e8_roots = []

# Type 1
for i in range(8):
    for j in range(i+1, 8):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0]*8; v[i] = si; v[j] = sj
                e8_roots.append(vector(QQ, v))

# Type 2
from itertools import combinations
for neg_count in range(0, 9, 2):  # even number of minus signs
    for neg_positions in combinations(range(8), neg_count):
        v = [QQ(1)/2]*8
        for p in neg_positions:
            v[p] = QQ(-1)/2
        e8_roots.append(vector(QQ, v))

assert len(e8_roots) == 240, f"Got {len(e8_roots)} roots"
print(f"E8 roots: {len(e8_roots)}")

# Verify all norms = 2
norms = set(v.dot_product(v) for v in e8_roots)
assert norms == {2}, f"Norms: {norms}"

# ─── Moments: Σ_β (α·β)^k for each root α ────────────────────────
print(f"\nMoments Σ_β (α·β)^k for each root α:")
print(f"  {'k':>3s}  {'min':>10s}  {'max':>10s}  {'uniform?':>10s}  {'value':>10s}")

for k in [2, 4, 6, 8, 10]:
    moments = []
    for alpha in e8_roots:
        m = sum(alpha.dot_product(beta)**k for beta in e8_roots)
        moments.append(m)

    m_min = min(moments)
    m_max = max(moments)
    uniform = (m_min == m_max)
    val = m_min if uniform else None

    val_str = str(val) if val is not None else f"{m_min}..{m_max}"
    unif = "YES" if uniform else "NO"
    print(f"  {k:3d}  {str(m_min):>10s}  {str(m_max):>10s}  {unif:>10s}  {val_str}")

    if not uniform:
        # Distribution of values
        from collections import Counter
        dist = Counter(moments)
        print(f"        distribution: {dict(dist)}")

# ─── Per-type moments (type 1 vs type 2) ─────────────────────────
print(f"\nPer root type:")
type1 = e8_roots[:112]
type2 = e8_roots[112:]
assert len(type1) == 112 and len(type2) == 128

for k in [4, 8]:
    m1 = [sum(a.dot_product(b)**k for b in e8_roots) for a in type1]
    m2 = [sum(a.dot_product(b)**k for b in e8_roots) for a in type2]
    print(f"  k={k}: type1 {min(m1)}..{max(m1)}, type2 {min(m2)}..{max(m2)}")

# ─── Neighbor-count verification ──────────────────────────────────
nn_counts = [sum(1 for b in e8_roots if a.dot_product(b) == 1) for a in e8_roots]
print(f"\nNeighbors (ip=+1): {set(nn_counts)}")
assert set(nn_counts) == {56}

# ─── 15×16 partition (greedy independent-set coloring) ────────────
print(f"\nBuilding 15×16 partition...")

adj = {}
for i in range(240):
    adj[i] = set()
    for j in range(240):
        if i != j and e8_roots[i].dot_product(e8_roots[j]) == 1:
            adj[i].add(j)

# Greedy proper coloring with 15 colors
color = [-1] * 240
for i in range(240):
    used = set(color[j] for j in adj[i] if color[j] >= 0)
    for c in range(15):
        if c not in used:
            color[i] = c
            break
    assert color[i] >= 0, f"Could not color vertex {i}"

# Check balance
from collections import Counter
color_counts = Counter(color)
print(f"  Color class sizes: {sorted(color_counts.values())}")
assert all(v == 16 for v in color_counts.values()), f"Not balanced: {color_counts}"
print(f"  15 classes of 16: PASS")

# Check independent sets
for c in range(15):
    members = [i for i in range(240) if color[i] == c]
    for i in members:
        for j in members:
            if i < j:
                assert e8_roots[i].dot_product(e8_roots[j]) != 1, f"Edge within class {c}"
print(f"  All classes are independent sets: PASS")

# ─── Per-block moments ───────────────────────────────────────────
print(f"\nPer-block 4th moment:")
print(f"  {'block':>6s}  {'Σ(α·β)^4':>10s}")
for c in range(15):
    members = [i for i in range(240) if color[i] == c]
    # Pick first root in the block
    alpha = e8_roots[members[0]]
    m4 = sum(alpha.dot_product(e8_roots[j])**4 for j in range(240))
    print(f"  {c:6d}  {int(m4):10d}")

# ─── Inter-block coupling matrix ─────────────────────────────────
print(f"\nInter-block edge counts (15×15):")
M_inter = Matrix(ZZ, 15, 15)
for i in range(240):
    for j in adj[i]:
        M_inter[color[i], color[j]] += 1

# Diagonal should be 0 (independent sets)
diag = [int(M_inter[i,i]) for i in range(15)]
print(f"  diagonal: {diag}")
assert all(d == 0 for d in diag), "Intra-block edges exist"

# Off-diagonal
off_diag = set(int(M_inter[i,j]) for i in range(15) for j in range(15) if i != j)
print(f"  off-diagonal values: {sorted(off_diag)}")
print(f"  M_inter / 16 off-diag: {sorted(set(int(M_inter[i,j])//16 for i in range(15) for j in range(15) if i != j))}")

# Per-type neighbor count
per_type_nn = int(M_inter[0, 1]) // 1  # raw count, not divided by 16
print(f"  per-type neighbor count (M[0,1]): {M_inter[0,1]}")
print(f"  = σ₁ × 16? {M_inter[0,1] == 4*16}")

# Eigenvalues of M_inter
m_eigs = sorted([RR(e) for e in M_inter.eigenvalues()], reverse=True)
print(f"\n  M_inter eigenvalues: {[f'{e:.1f}' for e in m_eigs]}")
print(f"  Perron: {m_eigs[0]:.0f} = 16 × 56 = {16*56}")

print(f"\nDone.")
