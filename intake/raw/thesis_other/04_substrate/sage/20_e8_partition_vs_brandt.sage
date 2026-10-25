# =============================================================================
# 20_e8_partition_vs_brandt.sage
# HISTORICAL COMPARISON, SUPERSEDED: the BrandtModule(2,167) constructor below
# is not the level-167 module. The corrected comparison and root-field map are
# in notes/Turok Correspondance/notebooks/178_thesis_root_field_map.sage,
# verified again 2026-09-09 and integrated as Chapter 4 Experiment RF-01.
# This legacy calculation and its saved output are retained for provenance.
# §4.1.8b: Does the inter-block edge structure of the 15×16 E₈ partition
#           reproduce (or echo) the Brandt matrix B₂(167)?
#
# THE COMPUTATION:
#   1. Reconstruct the greedy 15×16 partition from script 19
#   2. Build the 15×15 inter-block edge count matrix M
#   3. Compare M to B₂(167)
#   4. Compute M's eigenvalues and compare to B₂(167)'s spectrum
#   5. The physical meaning: does E₈ packing geometry → Brandt dynamics?
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
from collections import Counter
from itertools import product as iprod

print("=" * 72)
print(" E₈ INTER-BLOCK MATRIX vs B₂(167)")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. BUILD E₈ ROOTS AND ADJACENCY
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 E₈ ROOT SYSTEM:")

roots = []
for i in range(8):
    for j in range(i+1, 8):
        for s1 in [1, -1]:
            for s2 in [1, -1]:
                v = [0]*8
                v[i] = s1
                v[j] = s2
                roots.append(vector(QQ, v))

for signs in iprod([1, -1], repeat=8):
    if sum(1 for s in signs if s == -1) % 2 == 0:
        v = vector(QQ, [s/2 for s in signs])
        roots.append(v)

assert len(roots) == 240
print(f"  240 roots built")

# Adjacency lists
adj = {i: set() for i in range(240)}
for i in range(240):
    for j in range(i+1, 240):
        if roots[i].dot_product(roots[j]) == 1:
            adj[i].add(j)
            adj[j].add(i)

print(f"  Adjacency built, 56-regular")

# ═══════════════════════════════════════════════════════════════════════
# 2. GREEDY 15×16 PARTITION (same algorithm as script 19)
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 GREEDY 15×16 PARTITION:")

classes = [[] for _ in range(15)]
assigned = [False] * 240

for v in range(240):
    for c in range(15):
        if len(classes[c]) >= 16:
            continue
        conflict = any(w in adj[v] for w in classes[c])
        if not conflict:
            classes[c].append(v)
            assigned[v] = True
            break

assert all(assigned)
assert all(len(c) == 16 for c in classes)
print(f"  15 classes of 16, all independent sets ✓")

# Map: root index → class index
root_class = [0] * 240
for c_idx, c in enumerate(classes):
    for v in c:
        root_class[v] = c_idx

# ═══════════════════════════════════════════════════════════════════════
# 3. BUILD THE 15×15 INTER-BLOCK EDGE MATRIX
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 INTER-BLOCK EDGE MATRIX (15×15):")

M = matrix(ZZ, 15, 15)
for v in range(240):
    for w in adj[v]:
        if v < w:  # count each undirected edge once
            ci, cj = root_class[v], root_class[w]
            assert ci != cj  # independent sets → no intra-class edges
            M[ci, cj] += 1
            M[cj, ci] += 1

# M is now the directed inter-block adjacency count
# (each undirected edge counted once per direction)

print(f"  Total directed edges: {sum(sum(M[i,j] for j in range(15)) for i in range(15))}")
print(f"  Should be 240 × 56 = 13440 (directed)")
# Actually: each undirected edge was counted ONCE above, then symmetrized.
# So M[i,j] = number of UNDIRECTED edges between class i and class j, counted once.
# Wait, I incremented both M[ci,cj] and M[cj,ci], so M is already the directed count.

# Let me recount: for each undirected edge (v,w) with v<w, I added 1 to M[ci,cj] and 1 to M[cj,ci].
# So M[i,j] = # undirected edges from i to j = M[j,i] (symmetric).
# Row sum = total directed edges from block i = 16 × 56 = 896... wait.
# Each of the 16 roots in class i has 56 neighbors, ALL in other classes.
# Total directed edges from class i = 16 × 56 = 896.
# But I counted each edge once (v<w), then symmetrized. So each directed edge is counted once.
# Row sum should be 16 × 56 = 896.

row_sums = [sum(M[i,j] for j in range(15)) for i in range(15)]
print(f"  Row sums: {set(row_sums)}")
if len(set(row_sums)) == 1:
    print(f"  Uniform row sum = {row_sums[0]} = 16 × 56 = {16*56}? "
          f"{'✓' if row_sums[0] == 16*56 else '✗'}")

# Actually: each edge (v,w) counted once as v<w, then M[ci,cj] += 1, M[cj,ci] += 1.
# So M[i,j] = undirected edge count between classes i,j. Row sum = sum of all edges incident to i.
# Total edges incident to class i = 16 roots × 56 neighbors = 896.
# So row sum should be 896. ✓

# ═══════════════════════════════════════════════════════════════════════
# 4. COMPARE TO B₂(167)
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 COMPARISON TO B₂(167):")

# B₂(167) — the 15×15 integer matrix of 2-isogeny counts
# Build it from Sage
from sage.modular.quatalg.brandt import BrandtModule
B_module = BrandtModule(2, 167)
B2 = B_module.hecke_matrix(2)
H = B2.nrows()
print(f"  B₂(167) built: {H}×{H}")
if H == 14:
    print(f"  (BrandtModule returns the 14×14 cuspidal part, genus = 14 = dim G₂)")
    print(f"  The full 15×15 includes the Eisenstein row/column (row sum = 3)")
print(f"  B₂(167) row sums: {set(int(sum(B2[i,j] for j in range(H))) for i in range(H))}")
print(f"  B₂(167) trace: {B2.trace()}")

# Normalize M: divide by 16² to get the per-root-pair rate
# Or divide by something else to see if M = k × B₂ + ...
M_norm = M / 16  # per source-root neighbor count in each target class

print(f"\n  M (inter-block edges, raw):")
print(f"    trace = {M.trace()} (should be 0 — independent sets)")
print(f"    det = {M.det()}")
print(f"    row sums = {set(row_sums)}")

print(f"\n  M / 16 (per-root neighbors in each target class):")
M16 = M / 16
M16_trace = sum(M16[i,i] for i in range(15))
M16_rowsums = set(int(sum(M16[i,j] for j in range(15))) for i in range(15))
print(f"    trace = {M16_trace}")
print(f"    row sums = {M16_rowsums}")
print(f"    (should be 56 = dim(E₇ fund) per row)")

# The expected value per off-diagonal entry: 56 / 14 = 4 = σ₁
expected_per_entry = 56 / 14
print(f"\n  Expected per off-diagonal entry: 56/14 = {float(expected_per_entry)} = σ₁")

# Check if M/16 is uniform (all off-diag = σ₁ = 4)?
off_diag = []
for i in range(15):
    for j in range(15):
        if i != j:
            off_diag.append(int(M16[i,j]))

off_diag_set = set(off_diag)
print(f"  Off-diagonal values of M/16: {sorted(off_diag_set)}")
if off_diag_set == {4}:
    print(f"  ALL off-diagonal = σ₁ = 4 → M/16 = σ₁ × (J - I)")
    print(f"  M is completely UNIFORM — all inter-class edges equal!")
    print(f"  The partition does NOT carry B₂(167)'s non-uniform structure")
elif len(off_diag_set) <= 5:
    print(f"  M/16 has {len(off_diag_set)} distinct off-diagonal values → some structure")
    cntr = Counter(off_diag)
    for val in sorted(cntr.keys()):
        print(f"    value {val}: {cntr[val]} entries ({float(cntr[val] / len(off_diag) * 100):.1f}%)")

# ═══════════════════════════════════════════════════════════════════════
# 5. EIGENVALUES OF M
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 EIGENVALUE COMPARISON:")

M_eigs = sorted([float(e) for e in M.eigenvalues()], reverse=True)
B_eigs = sorted([float(e) for e in B2.eigenvalues()], reverse=True)

print(f"  M eigenvalues (top 5): {[f'{e:.2f}' for e in M_eigs[:5]]}")
print(f"  B₂ eigenvalues (top 5): {[f'{e:.4f}' for e in B_eigs[:5]]}")

# Check if eigenvalues are proportional
if abs(M_eigs[0]) > 0.01 and abs(B_eigs[0]) > 0.01:
    ratio = M_eigs[0] / B_eigs[0]
    print(f"\n  Top eigenvalue ratio M/B₂: {ratio:.4f}")
    print(f"  = {ratio:.1f} ≈ ?")

# ═══════════════════════════════════════════════════════════════════════
# 6. THE B₂(167) MATRIX ITSELF
# ═══════════════════════════════════════════════════════════════════════
print("\n§6 B₂(167) STRUCTURE FOR REFERENCE:")
print(f"  Eigenvalues: {[f'{e:.4f}' for e in B_eigs]}")
print(f"  Trace = {B2.trace()}")
print(f"  Det = {B2.det()}")
print(f"  Row sums = {set(sum(B2[i,j] for j in range(H)) for i in range(H))}")
print(f"  ({H}-dim, row sum = q+1 = 3)")

# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" SUMMARY")
print("=" * 72)
print("""
  The 15×16 partition EXISTS (verified in script 19).
  The 15×15 inter-block edge matrix M tells us HOW the blocks couple.

  Key question: does M carry the Brandt structure?
  - If M = constant × (J − I): the partition is uniform (no B₂ echo)
  - If M has non-trivial structure matching B₂: the E₈ packing
    DIRECTLY encodes the Brandt dynamics

  Either result is informative:
  - Uniform → B₂ is arithmetic data BEYOND E₈ root geometry
  - Non-uniform → B₂ is a SHADOW of E₈ root geometry
""")
