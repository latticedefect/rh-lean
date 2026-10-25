# =============================================================================
# Receipt 236f: Total Ollivier curvature Σκ across many primes — FAST
# =============================================================================
# No LP. Classify edges by local structure (Tom's two-line proof):
#   double-triangle (2 common nbrs): κ = +2/3
#   triangle (1 common nbr): κ = +1/3
#   4-cycle (d_min = 1): κ = 0
#   d_min = 2: κ = -1/3
#   d_min = 3: κ = -2/3
#
# Then Σκ = (1/3)[-2·n₋₂ - n₋₁ + n₊₁ + 2·n₊₂]
#
# Question: is 3·Σκ always an integer? Always a framework integer?
# =============================================================================

from sage.all import *

def fast_total_curvature(p_val):
    """Compute Σκ for B_2(p) without LP — pure graph classification."""
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()

    # Build simple undirected graph + neighbor sets
    adj = [set() for _ in range(nn)]
    for i in range(nn):
        for j in range(nn):
            if i != j and (B[i,j] > 0 or B[j,i] > 0):
                adj[i].add(j)

    G = Graph(nn)
    for i in range(nn):
        for j in adj[i]:
            if j > i:
                G.add_edge(i, j)

    if not G.is_connected():
        return None

    edges = list(G.edges(labels=False))
    n_edges = len(edges)

    # Distance (only need up to 3)
    dist = G.distance_all_pairs()

    # Classify each edge
    n_dt = 0   # double-triangle (κ = +2/3)
    n_t = 0    # triangle (κ = +1/3)
    n_4c = 0   # 4-cycle / d_min=1 (κ = 0)
    n_d2 = 0   # d_min = 2 (κ = -1/3)
    n_d3 = 0   # d_min = 3 (κ = -2/3)

    # Also handle self-loops / multi-edges
    # Vertices with self-loops
    self_loop_verts = set()
    multi_edge_pairs = set()
    for i in range(nn):
        if B[i,i] > 0:
            self_loop_verts.add(i)
        for j in range(i+1, nn):
            if B[i,j] + B[j,i] > 2:
                multi_edge_pairs.add((i,j))

    for (u, v) in edges:
        # Common neighbors (in simple graph)
        common = adj[u] & adj[v] - {u, v}
        n_common = len(common)

        if n_common >= 2:
            n_dt += 1
        elif n_common == 1:
            # Check if this is really a triangle or if self-loops change things
            # For simple triangle edges on a 3-regular Hecke graph: κ = +1/3
            n_t += 1
        else:
            # No common neighbors — classify by d_min
            non_shared_u = adj[u] - {v} - common
            non_shared_v = adj[v] - {u} - common

            if not non_shared_u or not non_shared_v:
                # Degenerate (e.g., vertex with only self-loops)
                n_4c += 1
                continue

            d_min = min(dist[a][b] for a in non_shared_u for b in non_shared_v)

            if d_min <= 1:
                n_4c += 1
            elif d_min == 2:
                n_d2 += 1
            else:  # d_min >= 3
                n_d3 += 1

    # Total curvature
    # Σκ = (1/3) · [2·n_dt + n_t + 0·n_4c - n_d2 - 2·n_d3]
    three_sigma_kappa = 2*n_dt + n_t - n_d2 - 2*n_d3
    sigma_kappa = QQ(three_sigma_kappa) / QQ(3)

    # Triangle count
    n_triangles = 0
    for v in range(nn):
        for u in adj[v]:
            for w in adj[v]:
                if u < w and u < v and w in adj[u]:
                    n_triangles += 1

    return {
        'p': p_val, 'dim': nn, 'edges': n_edges,
        'n_dt': n_dt, 'n_t': n_t, 'n_4c': n_4c, 'n_d2': n_d2, 'n_d3': n_d3,
        'triangles': n_triangles,
        'three_Sk': three_sigma_kappa,
        'Sk': float(sigma_kappa),
        'Sk_exact': sigma_kappa,
        'is_integer_third': three_sigma_kappa == int(three_sigma_kappa),
    }


# ── Run across MANY primes ──────────────────────────────────────────────────

# All primes from 11 to 2000
all_primes = [p for p in range(11, 2001) if is_prime(p)]
# Filter: need dim ≥ 2
all_primes = [p for p in all_primes if BrandtModule(p).dimension() >= 2]

print("=" * 90)
print("RECEIPT 236f: TOTAL OLLIVIER CURVATURE Σκ — FAST CLASSIFICATION")
print("=" * 90)
print()
print(f"Testing {len(all_primes)} primes from {all_primes[0]} to {all_primes[-1]}")
print()

# Framework primes for tagging
framework = {23, 67, 107, 167, 197, 263, 349}
role_map = {23:'seed', 67:'space', 107:'e-rung', 167:'VACUUM',
            197:'electron', 263:'muon', 349:'tau'}

results = []
for p_val in all_primes:
    r = fast_total_curvature(p_val)
    if r:
        results.append(r)

# ── TABLE: All results ───────────────────────────────────────────────────────
print(f"{'p':>5} {'dim':>4} {'|E|':>4} {'△':>3} "
      f"{'n₊₂':>3} {'n₊₁':>3} {'n₀':>3} {'n₋₁':>3} {'n₋₂':>3} "
      f"{'3·Σκ':>5} {'Σκ':>8} {'int?':>4} {'role':>8}")
print("-" * 80)

for r in results:
    tag = role_map.get(r['p'], '')
    star = '★' if r['p'] in framework else ''
    print(f"{r['p']:5d} {r['dim']:4d} {r['edges']:4d} {r['triangles']:3d} "
          f"{r['n_dt']:3d} {r['n_t']:3d} {r['n_4c']:3d} {r['n_d2']:3d} {r['n_d3']:3d} "
          f"{r['three_Sk']:5d} {r['Sk']:8.4f} {'✓' if r['is_integer_third'] else '✗':>4} "
          f"{star}{tag:>7}")

# ── ANALYSIS: Is 3·Σκ always an integer? ─────────────────────────────────────
print()
print("=" * 90)
print("ANALYSIS")
print("=" * 90)
print()

all_int = all(r['is_integer_third'] for r in results)
print(f"3·Σκ is always an integer: {all_int} ({len(results)} primes tested)")
print()

# Collect 3·Σκ values
vals_3Sk = [r['three_Sk'] for r in results]
print(f"Range of 3·Σκ: [{min(vals_3Sk)}, {max(vals_3Sk)}]")
print(f"Distinct values: {len(set(vals_3Sk))}")
print()

# Framework primes specifically
print("Framework primes:")
for r in results:
    if r['p'] in framework:
        print(f"  p={r['p']:3d} ({role_map[r['p']]:>8}): 3·Σκ = {r['three_Sk']:4d}, "
              f"Σκ = {r['Sk']:+8.4f}")

# ── Does 3·Σκ have a formula? ────────────────────────────────────────────────
print()
print("=" * 90)
print("PATTERN: 3·Σκ vs graph invariants")
print("=" * 90)
print()

# Check: is 3·Σκ related to n_edges, n_triangles, dim?
print("Check: 3·Σκ = f(|E|, △, dim)?")
print()

# From the formula: 3·Σκ = 2·n_dt + n_t - n_d2 - 2·n_d3
# And n_dt + n_t + n_4c + n_d2 + n_d3 = |E|
# So: n_d2 + n_d3 = |E| - n_dt - n_t - n_4c
# 3·Σκ = 2·n_dt + n_t - n_d2 - 2·n_d3
#       = 2·n_dt + n_t - (|E| - n_dt - n_t - n_4c - n_d3) - 2·n_d3
#       = 3·n_dt + 2·n_t + n_4c - |E| - n_d3
# Hmm, not a clean closed form.

# Simpler: 3·Σκ = 3·(n_t + 2·n_dt) - 3·(n_d2 + 2·n_d3)  ... no
# 3·Σκ = (2·n_dt + n_t) - (n_d2 + 2·n_d3)
#       = (positive edges weighted) - (negative edges weighted)

# Check if 3·Σκ = 3·△ - 2·(|E| - 3·△ - n_4c)?
# i.e., if it relates to triangle count and 4-cycle count

# Let's check: 3·Σκ + 2·|E| = ?
for r in results[:20]:
    val = r['three_Sk'] + 2 * r['edges']
    val2 = r['three_Sk'] + 2 * r['edges'] - 3 * r['n_t']
    print(f"  p={r['p']:3d}: 3Σκ = {r['three_Sk']:4d}, |E|={r['edges']:3d}, "
          f"3Σκ+2|E|={val:4d}, n_t={r['n_t']:3d}, n_4c={r['n_4c']:3d}, "
          f"3Σκ+2|E|-3n_t={val2:4d}")

# ── Total curvature vs dim (the regression) ─────────────────────────────────
print()
print("=" * 90)
print("Σκ vs dim (does it scale?)")
print("=" * 90)
print()

# Linear regression: Σκ ≈ a·dim + b
dims = [r['dim'] for r in results]
sks = [r['Sk'] for r in results]
n_pts = len(dims)
mean_d = sum(dims) / n_pts
mean_s = sum(sks) / n_pts
cov = sum((dims[i]-mean_d)*(sks[i]-mean_s) for i in range(n_pts))
var_d = sum((dims[i]-mean_d)**2 for i in range(n_pts))
slope = cov / var_d if var_d > 0 else 0
intercept = mean_s - slope * mean_d

print(f"Linear fit: Σκ ≈ {slope:.4f} · dim + {intercept:.4f}")
print(f"  slope = {slope:.6f}")
print(f"  3·slope = {3*slope:.6f}")
from fractions import Fraction as PyFrac
frac = PyFrac(float(slope)).limit_denominator(20)
print(f"  Nearest fraction to slope: {frac} = {float(frac):.6f}")
print()

# Residuals at framework primes
print("Residuals at framework primes (Σκ - fit):")
for r in results:
    if r['p'] in framework:
        pred = slope * r['dim'] + intercept
        resid = r['Sk'] - pred
        print(f"  p={r['p']:3d}: Σκ={float(r['Sk']):+8.4f}, fit={float(pred):+8.4f}, residual={float(resid):+8.4f}")
