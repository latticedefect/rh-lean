# =============================================================================
# Ollivier-Ricci curvature strata across framework primes
# =============================================================================
# Question: does the number of distinct curvature values (8 at p=167)
# track the octonion structure, or vary with the prime?
#
# Framework primes:
#   Cascade:  23 (seed, dim 3), 67 (spacetime, dim 6),
#             107 (electron, dim 10), 167 (vacuum, dim 15)
#   Particles: 197 (e, dim 17), 263 (μ, dim 23), 349 (τ, dim 29)
#   Controls:  101 (non-framework), 131 (non-framework)
# =============================================================================

from sage.all import *

def ollivier_ricci(adj, i, j, dist_dict, nn):
    """Standard (α=1) Ollivier-Ricci curvature κ(i,j)."""
    d_ij = dist_dict.get((i,j), 0)
    if d_ij == 0:
        return None
    deg_i = sum(adj[i, k] for k in range(nn))
    deg_j = sum(adj[j, k] for k in range(nn))
    if deg_i == 0 or deg_j == 0:
        return None
    mu_i = [QQ(adj[i, k]) / QQ(deg_i) for k in range(nn)]
    mu_j = [QQ(adj[j, k]) / QQ(deg_j) for k in range(nn)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a, b] * dist_dict[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn):
        p.add_constraint(sum(f[a, b] for b in range(nn)) == mu_i[a])
    for b in range(nn):
        p.add_constraint(sum(f[a, b] for a in range(nn)) == mu_j[b])
    p.solve()
    W1 = p.get_objective_value()
    return 1 - QQ(W1) / QQ(d_ij)


def analyze_prime(p):
    """Compute Ollivier-Ricci curvature strata for B_2(p)."""
    B = BrandtModule(p).hecke_matrix(2)
    nn = B.nrows()

    # Build simple undirected graph
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)

    if not G.is_connected():
        return None

    n_edges = G.num_edges()
    diam = G.diameter()

    # Triangles
    triangles = []
    for v in G.vertices():
        for u in G.neighbors(v):
            for w in G.neighbors(v):
                if u < w and G.has_edge(u, w):
                    tri = tuple(sorted([v, u, w]))
                    if tri not in triangles:
                        triangles.append(tri)
    n_tri = len(triangles)

    # Distance cache
    dist = {}
    for i in range(nn):
        for j in range(nn):
            dist[(i,j)] = G.distance(i, j) if i != j else 0

    # Compute curvatures on all undirected edges
    edges = [(i, j) for i in range(nn) for j in range(i+1, nn) if B[i,j] > 0 or B[j,i] > 0]
    curvatures = []
    curv_exact = []
    for (i, j) in edges:
        k = ollivier_ricci(B, i, j, dist, nn)
        if k is not None:
            curvatures.append(float(k))
            curv_exact.append(k)

    if not curvatures:
        return None

    # Distinct values (exact rational)
    distinct = sorted(set(curv_exact))
    n_distinct = len(distinct)

    # Multiplicity table
    from collections import Counter
    mult = Counter(curv_exact)

    # Curvature sign counts
    n_pos = sum(1 for k in curvatures if k > 1e-10)
    n_zero = sum(1 for k in curvatures if abs(k) < 1e-10)
    n_neg = sum(1 for k in curvatures if k < -1e-10)

    beta1 = n_edges - nn + 1

    return {
        'p': p,
        'dim': nn,
        'edges': n_edges,
        'diam': diam,
        'triangles': n_tri,
        'beta1': beta1,
        'n_distinct': n_distinct,
        'distinct_vals': distinct,
        'multiplicities': mult,
        'kmin': min(curvatures),
        'kmax': max(curvatures),
        'kmean': sum(curvatures)/len(curvatures),
        'n_pos': n_pos,
        'n_zero': n_zero,
        'n_neg': n_neg,
    }


# ── Run across primes ────────────────────────────────────────────────────────

# Cascade primes
cascade = [23, 67, 107, 167]
# Particle levels
particles = [197, 263, 349]
# Controls (non-framework primes of similar size)
controls = [101, 131]

all_primes = cascade + particles + controls
all_primes.sort()

print("=" * 80)
print("OLLIVIER-RICCI CURVATURE STRATA ACROSS PRIMES")
print("=" * 80)
print()

results = {}
for p in all_primes:
    print(f"  Computing p = {p} (dim {BrandtModule(p).hecke_matrix(2).nrows()})...", end="", flush=True)
    try:
        r = analyze_prime(p)
        if r:
            results[p] = r
            print(f"  {r['n_distinct']} distinct κ values on {r['edges']} edges "
                  f"(△={r['triangles']}, β₁={r['beta1']})")
        else:
            print(f"  FAILED (disconnected?)")
    except Exception as e:
        print(f"  ERROR: {e}")

# ── Summary table ────────────────────────────────────────────────────────────
print()
print("=" * 80)
print("SUMMARY TABLE")
print("=" * 80)
print()
print(f"{'p':>5} {'role':>12} {'dim':>4} {'|E|':>4} {'△':>3} {'β₁':>3} "
      f"{'#κ':>3} {'neg':>3} {'0':>3} {'pos':>3} "
      f"{'min κ':>8} {'max κ':>8} {'mean κ':>8}")
print("-" * 85)

role_map = {
    23: 'cascade-1', 67: 'cascade-2', 101: 'control',
    107: 'cascade-3', 131: 'control', 167: 'VACUUM',
    197: 'electron', 263: 'muon', 349: 'tau'
}

for p in sorted(results.keys()):
    r = results[p]
    role = role_map.get(p, '?')
    print(f"{p:5d} {role:>12} {r['dim']:4d} {r['edges']:4d} {r['triangles']:3d} {r['beta1']:3d} "
          f"{r['n_distinct']:3d} {r['n_neg']:3d} {r['n_zero']:3d} {r['n_pos']:3d} "
          f"{r['kmin']:+8.4f} {r['kmax']:+8.4f} {r['kmean']:+8.4f}")

# ── Detailed curvature values per prime ──────────────────────────────────────
print()
print("=" * 80)
print("DISTINCT CURVATURE VALUES PER PRIME")
print("=" * 80)

for p in sorted(results.keys()):
    r = results[p]
    role = role_map.get(p, '?')
    print(f"\n  p = {p} ({role}, dim {r['dim']}, {r['n_distinct']} distinct values):")
    for k in r['distinct_vals']:
        count = r['multiplicities'][k]
        print(f"    κ = {str(k):>15s} = {float(k):+.6f}  (×{count})")

# ── Is 8 special? ────────────────────────────────────────────────────────────
print()
print("=" * 80)
print("IS THE COUNT 8 SPECIAL TO p = 167?")
print("=" * 80)
print()

counts = {p: results[p]['n_distinct'] for p in results}
print(f"  Distinct curvature counts: {counts}")
print()

if all(v == 8 for v in counts.values()):
    print("  ALL primes give exactly 8 distinct values → universal (octonion?)")
elif counts.get(167) == 8 and not all(v == 8 for v in counts.values()):
    print(f"  8 is SPECIFIC to p=167 (or a few primes), not universal.")
    # Which primes also give 8?
    eights = [p for p, c in counts.items() if c == 8]
    print(f"  Primes with exactly 8 strata: {eights}")

# Check if #κ correlates with dim, β₁, triangles, or anything else
print()
print("  Correlations:")
for p in sorted(results.keys()):
    r = results[p]
    print(f"    p={p:3d}: dim={r['dim']:2d}, #κ={r['n_distinct']:2d}, "
          f"β₁={r['beta1']:2d}, △={r['triangles']:2d}, "
          f"ratio #κ/dim={r['n_distinct']/r['dim']:.3f}")

# ── The cascade specifically ─────────────────────────────────────────────────
print()
print("=" * 80)
print("THE CASCADE: 23 → 67 → 107 → 167")
print("=" * 80)
print()

cascade_in_results = [p for p in cascade if p in results]
for p in cascade_in_results:
    r = results[p]
    print(f"  p = {p:3d} (dim {r['dim']:2d}): {r['n_distinct']} curvature strata, "
          f"β₁ = {r['beta1']}, △ = {r['triangles']}")
    print(f"    κ values: {[f'{float(k):+.4f}' for k in r['distinct_vals']]}")
    print()

# Check: does the number of strata grow as dim = T_k?
print("  Does #κ grow with the triangular-number dimension?")
for p in cascade_in_results:
    r = results[p]
    print(f"    T_k = {r['dim']}: #κ = {r['n_distinct']}")
