"""
17_every_prime_hecke_profile.sage
Every prime from 2 to 47 on BrandtModule(167).
No cherry-picking. 2026-06-29.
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

primes = prime_range(2, 50)
q_H = 13
gap_H = float((sqrt(RR(q_H)) - 1)**2)

print(f"ALL primes 2..47 on BrandtModule(167)")
print(f"  {'q':>4s}  {'reg':>4s}  {'gap':>8s}  {'r/r_s':>8s}  {'g00':>10s}  {'diam':>5s}  {'edges':>6s}  {'trace':>6s}  {'n+':>4s}  {'n-':>4s}  {'idx':>5s}")
print(f"  {'-'*80}")

for q_val in primes:
    B_q = M.hecke_matrix(q_val)
    reg = int(q_val + 1)
    tr = int(B_q.trace())
    gap = float((sqrt(RR(q_val)) - 1)**2)
    r_over_rs = gap_H / gap if gap > 0 else float('inf')
    g00 = 1 - gap / gap_H

    dm = [bfs(B_q, 15, s) for s in range(15)]
    diam = max(max(row) for row in dm)
    edges = sum(1 for i in range(15) for j in range(i+1,15) if B_q[i,j] > 0 or B_q[j,i] > 0)

    eigs = [RR(e) for e in B_q.eigenvalues()]
    np_ = sum(1 for e in eigs if e > 0.001)
    nn = sum(1 for e in eigs if e < -0.001)
    idx = np_ - nn

    r_str = f"{r_over_rs:8.4f}" if r_over_rs < 1000 else "     inf"
    print(f"  {q_val:4d}  {reg:4d}  {gap:8.4f}  {r_str}  {g00:+10.6f}  {diam:5d}  {edges:6d}  {tr:6d}  {np_:4d}  {nn:4d}  {idx:+5d}")

print(f"\nDone.")
