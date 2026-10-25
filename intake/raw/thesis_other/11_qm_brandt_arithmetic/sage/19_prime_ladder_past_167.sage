"""
19_prime_ladder_past_167.sage
One prime past the level prime. 2026-06-29.
"""

import numpy as np

M = BrandtModule(167)

def bfs(adj, n, src):
    dist = [-1]*n; dist[src]=0; q=[src]; h=0
    while h < len(q):
        u = q[h]; h += 1
        for v in range(n):
            if adj[u,v] > 0 and dist[v] == -1:
                dist[v] = dist[u] + 1; q.append(v)
    return dist

primes = list(prime_range(2, 170)) + [173]

for q_val in primes:
    B_q = M.hecke_matrix(q_val)
    tr = int(B_q.trace())

    dm = [bfs(B_q, 15, s) for s in range(15)]
    diam = max(max(row) for row in dm)
    edges = sum(1 for i in range(15) for j in range(i+1,15) if B_q[i,j] > 0 or B_q[j,i] > 0)
    edge_pct = float(100 * edges / 105)

    eigs = [RR(e) for e in B_q.eigenvalues()]
    np_ = sum(1 for e in eigs if e > 0.001)
    nn = sum(1 for e in eigs if e < -0.001)
    idx = np_ - nn

    print(f"q={q_val}: reg={q_val+1} diam={diam} edges={edges} ({edge_pct:.1f}%) trace={tr} n+={np_} n-={nn} idx={idx:+d}")
