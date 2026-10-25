"""
Ollivier-Ricci curvature at every Hecke frequency q — the full
curvature erasure ladder for all quarks.
2026-06-25

At q=2→3 the curvature flattens (asymptotic freedom). What happens
at q=3→5, q=5→7, q=7→11? Each heavier quark accesses a deeper
transition. Does the curvature continue to flatten, or does new
structure appear?
"""

import math
from sage.all import *
from collections import deque
from sage.numerical.mip import MixedIntegerLinearProgram

Bmod = BrandtModule(167)

def graph_dist_matrix(B):
    """BFS distance matrix for the graph defined by B."""
    n = B.nrows()
    dist = [[0]*n for _ in range(n)]
    for s in range(n):
        visited = {s: 0}
        queue = deque([s])
        while queue:
            curr = queue.popleft()
            for nb in range(n):
                if int(B[curr, nb]) > 0 and nb not in visited:
                    visited[nb] = visited[curr] + 1
                    queue.append(nb)
        for t in range(n):
            dist[s][t] = visited.get(t, 999)
    return dist

def ollivier_ricci(B, q_val, u, v, dist):
    """Compute Ollivier-Ricci curvature κ(u,v)."""
    n = B.nrows()
    reg = q_val + 1
    mu_u = [float(B[u, j]) / reg for j in range(n)]
    mu_v = [float(B[v, j]) / reg for j in range(n)]
    d_uv = dist[u][v]
    if d_uv == 0 or d_uv >= 999:
        return 0.0

    p = MixedIntegerLinearProgram(maximization=False)
    gamma = p.new_variable(real=True)
    for i in range(n):
        for j in range(n):
            p.add_constraint(gamma[i, j] >= 0)
    p.set_objective(sum(dist[i][j] * gamma[i, j] for i in range(n) for j in range(n)))
    for i in range(n):
        p.add_constraint(sum(gamma[i, j] for j in range(n)) == mu_u[i])
    for j in range(n):
        p.add_constraint(sum(gamma[i, j] for i in range(n)) == mu_v[j])
    W1 = p.solve()
    return 1.0 - W1 / d_uv

# Edges to check — all edges present in B₂
B2 = Bmod.hecke_matrix(2)
edges = []
for i in range(15):
    for j in range(i+1, 15):
        if int(B2[i, j]) > 0 or int(B2[j, i]) > 0:
            edges.append((i, j))

print("=" * 90)
print("OLLIVIER-RICCI CURVATURE AT EVERY HECKE FREQUENCY")
print("=" * 90)

curvature_data = {}

for q_val in [2, 3, 5, 7]:
    Bq = Bmod.hecke_matrix(q_val)
    dist = graph_dist_matrix(Bq)

    print(f"\n  q = {q_val} ({q_val+1}-regular):")
    curvatures = {}
    for u, v in edges:
        if int(Bq[u, v]) > 0 or int(Bq[v, u]) > 0:
            k = ollivier_ricci(Bq, q_val, u, v, dist)
            curvatures[(u, v)] = k

    curvature_data[q_val] = curvatures

    # Summary statistics
    vals = list(curvatures.values())
    if vals:
        n_pos = sum(1 for v in vals if v > 0.01)
        n_neg = sum(1 for v in vals if v < -0.01)
        n_zero = sum(1 for v in vals if abs(v) <= 0.01)
        avg = sum(vals) / len(vals)
        print(f"    edges computed: {len(vals)}")
        print(f"    positive: {n_pos}, zero: {n_zero}, negative: {n_neg}")
        print(f"    mean κ = {avg:.4f}")
        print(f"    values: {sorted(set(round(v, 4) for v in vals))}")

# Now show the transition Δκ for each q step
print("\n" + "=" * 90)
print("CURVATURE CHANGE Δκ AT EACH HECKE TRANSITION")
print("=" * 90)

q_pairs = [(2, 3), (3, 5), (5, 7)]
for q1, q2 in q_pairs:
    print(f"\n  Transition q={q1} → q={q2}:")
    print(f"  {'edge':>8s}  {'κ(q1)':>8s}  {'κ(q2)':>8s}  {'Δκ':>8s}")
    print("  " + "-" * 40)

    common_edges = set(curvature_data.get(q1, {}).keys()) & set(curvature_data.get(q2, {}).keys())
    for u, v in sorted(common_edges):
        k1 = curvature_data[q1][(u, v)]
        k2 = curvature_data[q2][(u, v)]
        dk = k2 - k1
        if abs(dk) > 0.001:
            print(f"  ({u:2d},{v:2d})  {k1:+8.4f}  {k2:+8.4f}  {dk:+8.4f}")

    # Summary
    dks = [curvature_data[q2][(u,v)] - curvature_data[q1][(u,v)]
           for u, v in common_edges]
    if dks:
        mean_dk = sum(dks) / len(dks)
        print(f"  mean Δκ = {mean_dk:+.4f} over {len(common_edges)} common edges")

# Entropy difference at each transition
print("\n" + "=" * 90)
print("ENTROPY DIFFERENCE AT EACH HECKE TRANSITION (t=2)")
print("=" * 90)

for q1, q2 in [(2, 3), (3, 5), (5, 7), (7, 11)]:
    Bq1 = Bmod.hecke_matrix(q1)
    Bq2 = Bmod.hecke_matrix(q2)
    L1 = matrix(RDF, (q1+1) * matrix.identity(QQ, 15) - Bq1)
    L2 = matrix(RDF, (q2+1) * matrix.identity(QQ, 15) - Bq2)

    t = 2.0
    eigs_L1 = sorted([float(e) for e in L1.eigenvalues()])
    eigs_L2 = sorted([float(e) for e in L2.eigenvalues()])

    w1 = [math.exp(-t * e) for e in eigs_L1]
    Z1 = sum(w1)
    p1 = [w / Z1 for w in w1]
    S1 = -sum(x * math.log(x) for x in p1 if x > 1e-300) / math.log(2)

    w2 = [math.exp(-t * e) for e in eigs_L2]
    Z2 = sum(w2)
    p2 = [w / Z2 for w in w2]
    S2 = -sum(x * math.log(x) for x in p2 if x > 1e-300) / math.log(2)

    dS = S2 - S1
    print(f"  q={q1}→{q2}: S({q1})={S1:.4f} bits, S({q2})={S2:.4f} bits, "
          f"ΔS={dS:+.4f} bits")

print("\nDONE")
