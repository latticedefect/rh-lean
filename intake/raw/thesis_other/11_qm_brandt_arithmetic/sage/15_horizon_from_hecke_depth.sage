"""
15_horizon_from_hecke_depth.sage
The Schwarzschild profile from the Hecke frequency ladder.
Mass gap (√q-1)² vs the GR redshift factor g₀₀ = 1 - r_s/r.
Resolvent propagator decay at each q. Graph diameter collapse.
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

# ─── Hecke ladder: q = 2, 3, 5, 7, 11, 13 ────────────────────────
hecke_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47]

print("Hecke frequency ladder — approaching the horizon")
print(f"  {'q':>4s}  {'reg':>4s}  {'gap':>8s}  {'diam':>5s}  {'edges':>6s}  {'trace':>6s}  {'1-gap/gap_max':>14s}  {'Tr(K)':>12s}")
print(f"  {'-'*70}")

gap_max = (sqrt(RR(13)) - 1)**2  # the horizon gap

results = {}
for q_val in hecke_primes:
    B_q = M.hecke_matrix(q_val)
    reg = int(q_val + 1)
    tr = int(B_q.trace())
    gap = float((sqrt(RR(q_val)) - 1)**2)

    # Graph properties
    dm = [bfs(B_q, 15, s) for s in range(15)]
    diam = max(max(row) for row in dm)
    edges = sum(1 for i in range(15) for j in range(i+1, 15) if B_q[i,j] > 0 or B_q[j,i] > 0)

    # Resolvent at β = reg + 2 (just above the Perron eigenvalue)
    beta = RR(reg + 2)
    K = (beta * matrix.identity(RR, 15) - Matrix(RR, B_q)).inverse()
    tr_K = float(sum(K[i,i] for i in range(15)))

    # g₀₀ analog: fraction of max gap remaining
    g00 = float(1 - gap / gap_max)

    results[q_val] = {
        'reg': reg, 'gap': gap, 'diam': diam, 'edges': edges,
        'trace': tr, 'g00': g00, 'tr_K': tr_K, 'K': K, 'dm': dm, 'B': B_q
    }

    print(f"  {q_val:4d}  {reg:4d}  {gap:8.4f}  {diam:5d}  {edges:6d}  {tr:6d}  {g00:14.6f}  {tr_K:12.6f}")

# ─── Propagator decay at each q ──────────────────────────────────
print(f"\nPropagator decay: mean|K_ij| at graph distance d, normalized")
print(f"  {'q':>4s}  {'d=0':>10s}  {'d=1':>10s}  {'d=2':>10s}  {'d=3':>10s}  {'d=4':>10s}  {'d=5':>10s}")
print(f"  {'-'*66}")

for q_val in hecke_primes:
    r = results[q_val]
    K = r['K']
    dm = r['dm']
    d0 = float(np.mean([abs(K[i,i]) for i in range(15)]))
    row = f"  {q_val:4d}"
    for d in range(6):
        vals = [abs(K[i,j]) for i in range(15) for j in range(15) if dm[i][j] == d]
        if vals and d0 > 0:
            row += f"  {np.mean(vals)/d0:10.6f}"
        else:
            row += f"  {'—':>10s}"
    print(row)

# ─── Diameter collapse ───────────────────────────────────────────
print(f"\nDiameter collapse with Hecke depth:")
print(f"  {'q':>4s}  {'diameter':>9s}  {'reading'}")
print(f"  {'-'*40}")
for q_val in hecke_primes:
    r = results[q_val]
    reading = ""
    if r['diam'] == 5: reading = "far field — slow crawl"
    elif r['diam'] == 4: reading = "approaching"
    elif r['diam'] == 3: reading = "near horizon"
    elif r['diam'] == 2: reading = "at horizon — almost complete"
    elif r['diam'] == 1: reading = "INSIDE — fully connected"
    print(f"  {q_val:4d}  {r['diam']:9d}  {reading}")

# ─── Check: is q=13 graph almost complete? ───────────────────────
print(f"\nq=13 graph completeness:")
B13 = results[13]['B']
total_possible = 15 * 14 // 2  # complete graph edges
actual = results[13]['edges']
print(f"  edges: {actual} / {total_possible} = {float(100*actual/total_possible):.1f}%")

# How many vertex pairs at distance > 1?
dm13 = results[13]['dm']
d_gt_1 = sum(1 for i in range(15) for j in range(i+1, 15) if dm13[i][j] > 1)
print(f"  pairs at distance > 1: {d_gt_1}")

# ─── Eigenvalue spectra comparison ───────────────────────────────
print(f"\nEigenvalue spectra:")
print(f"  {'q':>4s}  {'Perron':>7s}  {'max|cusp|':>10s}  {'Ramanujan':>10s}  {'gap':>8s}  {'gap/Perron':>11s}")
print(f"  {'-'*55}")

for q_val in hecke_primes:
    B_q = results[q_val]['B']
    eigs = sorted([RR(e) for e in B_q.eigenvalues()], reverse=True)
    perron = float(eigs[0])
    max_cusp = float(max(abs(e) for e in eigs[1:]))
    ram = float(2*sqrt(RR(q_val)))
    gap = float(perron - max_cusp)
    ratio = gap / perron
    print(f"  {q_val:4d}  {perron:7.1f}  {max_cusp:10.4f}  {ram:10.4f}  {gap:8.4f}  {ratio:11.4f}")

# ─── The g₀₀ profile ─────────────────────────────────────────────
print(f"\nThe g₀₀ analog: 1 - gap(q)/gap(13)")
print(f"  This is the fraction of 'time flow' that survives at each Hecke depth.")
print(f"  At q=2 (far field): g₀₀ ≈ 1 (time flows freely)")
print(f"  At q=13 (horizon):  g₀₀ = 0 (time stops)")
print(f"")
print(f"  {'q':>4s}  {'gap':>8s}  {'g₀₀':>8s}")
print(f"  {'-'*24}")
for q_val in hecke_primes:
    gap = results[q_val]['gap']
    g00 = results[q_val]['g00']
    print(f"  {q_val:4d}  {gap:8.4f}  {g00:8.4f}")

# ─── Schwarzschild comparison ─────────────────────────────────────
print(f"\nSchwarzschild profile g₀₀ = 1 - r_s/r")
print(f"  Map q → r by r/r_s = gap(13)/gap(q):")
print(f"  {'q':>4s}  {'r/r_s':>8s}  {'g₀₀_framework':>15s}  {'g₀₀_Schwarz':>14s}  {'diff':>8s}")
print(f"  {'-'*55}")

for q_val in hecke_primes:
    gap_q = results[q_val]['gap']
    if gap_q > 0:
        r_over_rs = gap_max / gap_q
        g00_fw = results[q_val]['g00']
        g00_schw = float(1 - 1/r_over_rs)
        diff = abs(g00_fw - g00_schw)
        print(f"  {q_val:4d}  {r_over_rs:8.4f}  {g00_fw:15.6f}  {g00_schw:14.6f}  {diff:8.6f}")

# ─── Krein signature at each q ───────────────────────────────────
print(f"\nKrein signature at each Hecke depth:")
print(f"  {'q':>4s}  {'n+':>4s}  {'n-':>4s}  {'index':>6s}")
print(f"  {'-'*22}")

for q_val in hecke_primes:
    eigs = [RR(e) for e in results[q_val]['B'].eigenvalues()]
    np_ = sum(1 for e in eigs if e > 0.001)
    nn = sum(1 for e in eigs if e < -0.001)
    print(f"  {q_val:4d}  {np_:4d}  {nn:4d}  {np_-nn:+6d}")

print(f"\nDone.")
