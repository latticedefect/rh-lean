"""
14_resolvent_propagator_decay.sage
The resolvent K = (βI - B)^{-1} as the propagator.
Decay of K_ij with graph distance at EM (q=2) and gravity (q=7).
2026-06-29.
"""

import numpy as np

M = BrandtModule(167)

# BFS distances
def bfs(adj, n, src):
    dist = [-1]*n; dist[src]=0; q=[src]; h=0
    while h < len(q):
        u = q[h]; h += 1
        for v in range(n):
            if adj[u,v] > 0 and dist[v] == -1:
                dist[v] = dist[u] + 1; q.append(v)
    return dist

# ─── EM propagator at β = α⁻¹ = 137 ─────────────────────────────
B2 = M.hecke_matrix(2)
beta_em = RR(137)
K_em = (beta_em * matrix.identity(RR, 15) - Matrix(RR, B2)).inverse()

dm2 = [bfs(B2, 15, s) for s in range(15)]

print("EM propagator K = (137I - B₂)⁻¹")
print(f"  {'d':>3s}  {'count':>6s}  {'mean|K|':>12s}  {'min|K|':>12s}  {'max|K|':>12s}")

for d in range(6):
    vals = []
    for i in range(15):
        for j in range(15):
            if dm2[i][j] == d:
                vals.append(abs(K_em[i,j]))
    if vals:
        print(f"  {d:3d}  {len(vals):6d}  {np.mean(vals):12.8f}  {min(vals):12.8f}  {max(vals):12.8f}")

# ─── Gravity propagator at β near Banach saddle ──────────────────
B7 = M.hecke_matrix(7)
beta_grav = RR(10)  # near the strong Banach saddle
K_grav = (beta_grav * matrix.identity(RR, 15) - Matrix(RR, B7)).inverse()

dm7 = [bfs(B7, 15, s) for s in range(15)]

print(f"\nGravity propagator K = (10I - B₇)⁻¹")
print(f"  {'d':>3s}  {'count':>6s}  {'mean|K|':>12s}  {'min|K|':>12s}  {'max|K|':>12s}")

for d in range(6):
    vals = []
    for i in range(15):
        for j in range(15):
            if dm7[i][j] == d:
                vals.append(abs(K_grav[i,j]))
    if vals:
        print(f"  {d:3d}  {len(vals):6d}  {np.mean(vals):12.8f}  {min(vals):12.8f}  {max(vals):12.8f}")

# ─── Diagonal elements (self-energy) ─────────────────────────────
print(f"\nDiagonal elements K_ii (self-energy):")
print(f"  {'i':>3s}  {'K_em[i,i]':>14s}  {'K_grav[i,i]':>14s}  {'ratio':>10s}")
for i in range(15):
    ke = K_em[i,i]
    kg = K_grav[i,i]
    ratio = kg/ke if ke != 0 else 0
    print(f"  {i:3d}  {float(ke):14.8f}  {float(kg):14.8f}  {float(ratio):10.4f}")

# ─── Resolvent traces ────────────────────────────────────────────
tr_em = sum(K_em[i,i] for i in range(15))
tr_grav = sum(K_grav[i,i] for i in range(15))
print(f"\nResolvent traces:")
print(f"  Tr(K_em) = {float(tr_em):.8f}")
print(f"  Tr(K_grav) = {float(tr_grav):.8f}")
print(f"  Tr[B₂(β_em I - B₂)⁻¹] = {float(sum(B2[i,j]*K_em[j,i] for i in range(15) for j in range(15))):.8f}")

# ─── Eigenvalue decomposition of the propagator ──────────────────
eigs_B2 = sorted([RR(e) for e in B2.eigenvalues()], reverse=True)
eigs_B7 = sorted([RR(e) for e in B7.eigenvalues()], reverse=True)

print(f"\nPropagator pole structure:")
print(f"  {'mode':>6s}  {'λ(B₂)':>10s}  {'1/(β-λ) EM':>14s}  {'λ(B₇)':>10s}  {'1/(β-λ) grav':>14s}")
for i in range(15):
    pole_em = 1 / (beta_em - eigs_B2[i])
    pole_grav = 1 / (beta_grav - eigs_B7[i])
    print(f"  {i:6d}  {eigs_B2[i]:+10.4f}  {float(pole_em):14.8f}  {eigs_B7[i]:+10.4f}  {float(pole_grav):14.8f}")

# ─── Decay comparison: how fast does the propagator fall off? ────
print(f"\nDecay: mean|K_ij| at distance d, normalized to d=0")
print(f"  {'d':>3s}  {'EM norm':>12s}  {'grav norm':>12s}")
em_d0 = float(np.mean([abs(K_em[i,i]) for i in range(15)]))
grav_d0 = float(np.mean([abs(K_grav[i,i]) for i in range(15)]))

for d in range(6):
    em_vals = [abs(K_em[i,j]) for i in range(15) for j in range(15) if dm2[i][j] == d]
    grav_vals = [abs(K_grav[i,j]) for i in range(15) for j in range(15) if dm7[i][j] == d]
    if em_vals and grav_vals:
        em_norm = np.mean(em_vals) / em_d0
        grav_norm = np.mean(grav_vals) / grav_d0
        print(f"  {d:3d}  {em_norm:12.6f}  {grav_norm:12.6f}")

print(f"\nDone.")
