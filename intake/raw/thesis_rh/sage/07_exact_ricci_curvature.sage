"""
07_exact_ricci_curvature.sage
Ollivier-Ricci curvature on B_2(167) in EXACT rational arithmetic.

Elevates the Ricci flow surgery (§6, Step 2) from computation-grade
to theorem-grade. The Brandt matrix has integer entries, the random
walk measures are rational (1/3 per neighbor), and the optimal
transport LP is solved over Q. The curvatures are exact rationals.

2026-06-27.
"""

from sage.all import *

print("=" * 72)
print(" EXACT OLLIVIER-RICCI CURVATURE ON B_2(167)")
print("=" * 72)

BM = BrandtModule(167)
B2 = BM.hecke_matrix(2)
n = 15
B = matrix(QQ, n, n, lambda i, j: B2[i, j])

print(f"\n  B_2(167) over QQ: {n}x{n}, entries in ZZ")
print(f"  Row sums: {sorted(set(sum(B[i, j] for j in range(n)) for i in range(n)))}")


# ── Adjacency and shortest-path distances ────────────────────────────

adj = matrix(ZZ, n, n, lambda i, j: 1 if B[i, j] > 0 and i != j else 0)

# BFS shortest paths (exact integer)
def bfs_dist(adj_mat, src):
    nn = adj_mat.nrows()
    dist = [-1] * nn
    dist[src] = 0
    queue = [src]
    head = 0
    while head < len(queue):
        v = queue[head]
        head += 1
        for w in range(nn):
            if adj_mat[v, w] > 0 and dist[w] == -1:
                dist[w] = dist[v] + 1
                queue.append(w)
    return dist

dist_mat = matrix(ZZ, n, n)
for i in range(n):
    d = bfs_dist(adj, i)
    for j in range(n):
        dist_mat[i, j] = d[j]

print(f"  Diameter: {max(dist_mat.list())}")


# ── Ollivier-Ricci curvature via exact LP over QQ ────────────────────

print(f"\n§1  EXACT OLLIVIER-RICCI CURVATURE")
print("-" * 60)

def ollivier_ricci_exact(B_mat, dist_matrix, u, v):
    """Exact Ollivier-Ricci curvature kappa(u,v) via LP over QQ."""
    nn = B_mat.nrows()
    deg_u = sum(B_mat[u, j] for j in range(nn))
    deg_v = sum(B_mat[v, j] for j in range(nn))

    mu_u = vector(QQ, [B_mat[u, j] / deg_u for j in range(nn)])
    mu_v = vector(QQ, [B_mat[v, j] / deg_v for j in range(nn)])

    # Wasserstein-1 distance: min sum c_ij * T_ij
    # subject to: sum_j T_ij = mu_u[i], sum_i T_ij = mu_v[j], T_ij >= 0
    from sage.numerical.mip import MixedIntegerLinearProgram

    p = MixedIntegerLinearProgram(maximization=False, solver="PPL")
    T = p.new_variable(nonnegative=True)

    # Objective: minimize transport cost
    p.set_objective(sum(dist_matrix[i, j] * T[i, j]
                        for i in range(nn) for j in range(nn)))

    # Row constraints
    for i in range(nn):
        p.add_constraint(sum(T[i, j] for j in range(nn)) == mu_u[i])

    # Column constraints
    for j in range(nn):
        p.add_constraint(sum(T[i, j] for i in range(nn)) == mu_v[j])

    W1 = p.solve()
    d_uv = dist_matrix[u, v]
    kappa = 1 - QQ(W1) / QQ(d_uv) if d_uv > 0 else QQ(0)
    return kappa


# Find edges
edges = []
for i in range(n):
    for j in range(i + 1, n):
        if B[i, j] > 0:
            edges.append((i, j))

print(f"  Edges: {len(edges)}")
print()
print(f"  {'edge':>8s} {'kappa':>10s} {'exact':>8s}")
print("  " + "-" * 30)

curvatures = {}
for u, v in edges:
    k = ollivier_ricci_exact(B, dist_mat, u, v)   # exact QQ from the PPL transport LP
    curvatures[(u, v)] = k
    print(f"  ({u:>2d},{v:>2d}) {float(k):>10.6f}  {str(k):>8s}")


# ── Summary ──────────────────────────────────────────────────────────

print(f"\n§2  CURVATURE DISTRIBUTION")
print("-" * 60)

kappa_vals = sorted(set(curvatures.values()))
print(f"  Curvature values: {[str(k) for k in kappa_vals]}")
print()

for kv in kappa_vals:
    edges_at = [(u, v) for (u, v), k in curvatures.items() if k == kv]
    print(f"  kappa = {str(kv):>5s}: {len(edges_at)} edges  {edges_at}")

total_edges = len(edges)
multiplicities = [sum(1 for k in curvatures.values() if k == kv) for kv in kappa_vals]
print(f"\n  Multiplicities: {multiplicities}")
print(f"  Expected: [5, 4, 6, 4]")
print(f"  Match: {multiplicities == [5, 4, 6, 4]}")


# ── §3  Surgery partition from exact curvatures ──────────────────────

print(f"\n§3  SURGERY PARTITION FROM CURVATURES")
print("-" * 60)

# Edges with most negative curvature collapse first
neg_edges = [(u, v) for (u, v), k in curvatures.items() if k == QQ(-2)/QQ(3)]
print(f"  Most negative edges (kappa = -2/3): {neg_edges}")

# Note: cutting the -2/3 edges gives 4 components (9+2+2+2), not 2 (12+3).
# The 12+3 partition comes from the Ricci FLOW dynamics (continuous process)
# and independently from the Deuring CM classification (see script 08).
# This script's job is the exact curvatures, not the partition.

from sage.graphs.graph import Graph
G_cut = Graph(n)
for (u, v), k in curvatures.items():
    if k > QQ(-2)/QQ(3):
        G_cut.add_edge(u, v)

components = G_cut.connected_components()
print(f"  After removing kappa = -2/3 edges: {len(components)} components")
for i, comp in enumerate(components):
    print(f"    Component {i}: {len(comp)} vertices = {sorted(comp)}")

print(f"\n  The 12+3 partition is proved by the Deuring CM classification")
print(f"  (script 08), not by static edge removal. The curvatures above")
print(f"  are the exact Ollivier-Ricci data that the Ricci FLOW acts on.")
print(f"\n  ALL CURVATURES ARE EXACT RATIONALS OVER QQ (PPL solver).")
