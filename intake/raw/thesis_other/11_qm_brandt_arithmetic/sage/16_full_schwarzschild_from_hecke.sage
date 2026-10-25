"""
16_full_schwarzschild_from_hecke.sage
Full Schwarzschild metric components from the Hecke frequency ladder.
g₀₀, g_rr, angular structure, and the full line element.
2026-06-29.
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

hecke_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47]
q_H = 13  # horizon
gap_H = float((sqrt(RR(q_H)) - 1)**2)

# ─── §1 g₀₀ and g_rr from the gap formula ────────────────────────

print("§1 Metric components from the gap formula")
print(f"  Horizon at q_H = {q_H}, gap_H = {gap_H:.4f}")
print(f"")
print(f"  {'q':>4s}  {'r/r_s':>8s}  {'g₀₀':>10s}  {'g_rr':>10s}  {'g₀₀·g_rr':>10s}  {'Schwarz g₀₀·g_rr':>16s}")
print(f"  {'-'*65}")

for q_val in hecke_primes:
    gap_q = float((sqrt(RR(q_val)) - 1)**2)
    r_over_rs = gap_H / gap_q if gap_q > 0 else float('inf')
    g00 = 1 - gap_q / gap_H  # = 1 - r_s/r

    if abs(g00) > 1e-10:
        g_rr = 1.0 / g00  # Schwarzschild: g_rr = 1/g₀₀
    else:
        g_rr = float('inf')

    # In Schwarzschild, g₀₀ · g_rr = -1 (opposite signature)
    # In our convention g₀₀ · (1/g₀₀) = 1 trivially
    # The real test is whether the PROPAGATOR gives g_rr independently
    product = g00 * g_rr if g_rr != float('inf') else float('nan')
    schwarz_product = -1.0  # Schwarzschild signature convention

    g_rr_str = f"{g_rr:10.4f}" if abs(g_rr) < 1000 else "       inf"
    prod_str = f"{product:10.4f}" if not np.isnan(product) else "       nan"

    print(f"  {q_val:4d}  {r_over_rs:8.4f}  {g00:+10.6f}  {g_rr_str}  {prod_str}  {schwarz_product:16.1f}")

# ─── §2 The propagator as independent metric probe ───────────────

print(f"\n§2 Propagator structure at each Hecke depth")
print(f"  The resolvent K = (βI - B_q)⁻¹ gives metric components independently.")
print(f"")

# For each q, compute:
# - Diagonal mean (= g₀₀ proxy via self-energy)
# - Off-diagonal at d=1 mean (= g_rr proxy via nearest-neighbor coupling)
# - Ratio diagonal/off-diag (should track g₀₀/g_rr)

print(f"  {'q':>4s}  {'<K_ii>':>12s}  {'<K_ij>d=1':>12s}  {'ratio':>10s}  {'g₀₀/g_rr':>10s}  {'match':>8s}")
print(f"  {'-'*60}")

for q_val in hecke_primes:
    B_q = M.hecke_matrix(q_val)
    reg = int(q_val + 1)
    beta = RR(reg + 2)
    K = (beta * matrix.identity(RR, 15) - Matrix(RR, B_q)).inverse()
    dm = [bfs(B_q, 15, s) for s in range(15)]

    diag_mean = float(np.mean([abs(K[i,i]) for i in range(15)]))
    d1_vals = [abs(K[i,j]) for i in range(15) for j in range(15) if dm[i][j] == 1]
    d1_mean = float(np.mean(d1_vals)) if d1_vals else 0

    ratio = diag_mean / d1_mean if d1_mean > 0 else float('inf')

    # g₀₀/g_rr = g₀₀² for Schwarzschild
    gap_q = float((sqrt(RR(q_val)) - 1)**2)
    g00 = 1 - gap_q / gap_H
    g00_sq = g00**2 if abs(g00) > 1e-10 else 0

    ratio_str = f"{ratio:10.4f}" if ratio < 1000 else "       inf"
    match = abs(ratio - g00_sq) / max(abs(g00_sq), 0.01) if g00_sq != 0 else float('nan')
    match_str = f"{match:8.4f}" if not np.isnan(match) else "     nan"

    print(f"  {q_val:4d}  {diag_mean:12.6f}  {d1_mean:12.6f}  {ratio_str}  {g00_sq:10.4f}  {match_str}")

# ─── §3 Angular structure: K_ij variation at fixed distance ───────

print(f"\n§3 Angular structure at each Hecke depth")
print(f"  Variation of |K_ij| among pairs at fixed graph distance d=1.")
print(f"  Uniform = spherically symmetric. Non-uniform = angular structure.")
print(f"")
print(f"  {'q':>4s}  {'n_pairs':>8s}  {'mean':>12s}  {'std':>12s}  {'CV':>8s}  {'max/min':>10s}")
print(f"  {'-'*55}")

for q_val in hecke_primes:
    B_q = M.hecke_matrix(q_val)
    reg = int(q_val + 1)
    beta = RR(reg + 2)
    K = (beta * matrix.identity(RR, 15) - Matrix(RR, B_q)).inverse()
    dm = [bfs(B_q, 15, s) for s in range(15)]

    d1_vals = [abs(K[i,j]) for i in range(15) for j in range(15) if dm[i][j] == 1]
    if d1_vals:
        mean = np.mean(d1_vals)
        std = np.std(d1_vals)
        cv = std / mean if mean > 0 else 0
        maxmin = max(d1_vals) / min(d1_vals) if min(d1_vals) > 0 else float('inf')
        print(f"  {q_val:4d}  {len(d1_vals):8d}  {mean:12.6f}  {std:12.6f}  {cv:8.4f}  {maxmin:10.4f}")

# ─── §4 The Kruskal extension: do we see the white hole? ─────────

print(f"\n§4 Krein signature evolution through the horizon")
print(f"  Outside: (8+, 7-), index +1, Lorentzian")
print(f"  Inside: signature changes — the coordinate swap")
print(f"")
print(f"  {'q':>4s}  {'n+':>4s}  {'n-':>4s}  {'n0':>4s}  {'index':>6s}  {'region'}")
print(f"  {'-'*40}")

for q_val in hecke_primes:
    B_q = M.hecke_matrix(q_val)
    eigs = [RR(e) for e in B_q.eigenvalues()]
    np_ = sum(1 for e in eigs if e > 0.001)
    nn = sum(1 for e in eigs if e < -0.001)
    nz = sum(1 for e in eigs if abs(e) <= 0.001)
    idx = np_ - nn

    gap_q = float((sqrt(RR(q_val)) - 1)**2)
    g00 = 1 - gap_q / gap_H

    if g00 > 0.01: region = "OUTSIDE"
    elif abs(g00) < 0.01: region = "HORIZON"
    elif g00 < -0.01: region = "INSIDE"

    print(f"  {q_val:4d}  {np_:4d}  {nn:4d}  {nz:4d}  {idx:+6d}  {region}")

# ─── §5 The r² dΩ² component: angular area from the graph ────────

print(f"\n§5 Angular area (r² dΩ² analog) from the graph")
print(f"  The 'area' at each Hecke depth = number of vertices reachable")
print(f"  at distance exactly 1 (the coordination sphere).")
print(f"")
print(f"  {'q':>4s}  {'edges':>6s}  {'deg_mean':>10s}  {'r/r_s':>8s}  {'r²':>8s}  {'edges/r²':>10s}")
print(f"  {'-'*50}")

for q_val in hecke_primes:
    B_q = M.hecke_matrix(q_val)
    edges = sum(1 for i in range(15) for j in range(i+1, 15) if B_q[i,j] > 0 or B_q[j,i] > 0)
    reg = int(q_val + 1)
    deg_mean = float(2 * edges / 15)  # mean degree

    gap_q = float((sqrt(RR(q_val)) - 1)**2)
    r_over_rs = gap_H / gap_q if gap_q > 0 else float('inf')
    r_sq = r_over_rs**2
    ratio = edges / r_sq if r_sq > 0.01 else float('nan')

    r_sq_str = f"{r_sq:8.2f}" if r_sq < 10000 else "     inf"
    ratio_str = f"{ratio:10.4f}" if not np.isnan(ratio) else "       nan"

    print(f"  {q_val:4d}  {edges:6d}  {deg_mean:10.2f}  {r_over_rs:8.4f}  {r_sq_str}  {ratio_str}")

# ─── §6 The continuous interpolation ─────────────────────────────

print(f"\n§6 Continuous gap function Δ(q) = (√q - 1)² at non-prime q")
print(f"  Sampling the gap formula as a continuous function of q:")
print(f"")
print(f"  {'q':>6s}  {'Δ(q)':>8s}  {'r/r_s':>8s}  {'g₀₀':>10s}")
print(f"  {'-'*36}")

for q_val_10 in range(15, 135, 5):  # q from 1.5 to 13.5
    q_cont = float(q_val_10) / 10
    gap = float((sqrt(q_cont) - 1)**2)
    r_over_rs = gap_H / gap if gap > 0 else float('inf')
    g00 = 1 - gap / gap_H

    r_str = f"{r_over_rs:8.4f}" if r_over_rs < 1000 else "     inf"
    print(f"  {q_cont:6.1f}  {gap:8.4f}  {r_str}  {g00:+10.6f}")

print(f"\nDone.")
