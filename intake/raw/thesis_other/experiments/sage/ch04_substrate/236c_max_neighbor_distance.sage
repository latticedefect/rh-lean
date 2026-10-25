# =============================================================================
# Receipt 236c: FAST test — max distance between non-shared neighbors
# =============================================================================
# If for every edge (u,v), all non-shared neighbors have distance ≤ 3,
# then |k| ≤ 2 is guaranteed (the W₁ cost can't exceed 5/3).
# This is O(V²) per prime — much faster than the LP computation.
# =============================================================================

from sage.all import *

def max_nonshared_neighbor_dist(p_val):
    """For each edge (u,v) of B_2(p), compute the max distance between
    a neighbor of u (not v) and a neighbor of v (not u)."""
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()
    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)
    if not G.is_connected():
        return None

    diam = G.diameter()
    dist = G.distance_all_pairs()

    max_d = 0
    worst_edge = None
    for u in range(nn):
        nbrs_u = set(G.neighbors(u))
        for v in nbrs_u:
            nbrs_v = set(G.neighbors(v))
            # Non-shared neighbors
            only_u = nbrs_u - {v} - nbrs_v  # neighbors of u, not v, not shared
            only_v = nbrs_v - {u} - nbrs_u
            for a in only_u:
                for b in only_v:
                    d_ab = dist[a][b]
                    if d_ab > max_d:
                        max_d = d_ab
                        worst_edge = (u, v, a, b)

    return {
        'p': p_val, 'dim': nn, 'diam': diam,
        'max_nonshared_dist': max_d,
        'worst': worst_edge,
        'bound_holds': max_d <= 3,
    }


# Test many primes quickly
test_primes = []
# All primes from 23 to ~3000
for p in range(23, 3001):
    if is_prime(p) and p % 12 in [7, 11]:  # focus on supersingular-rich primes
        test_primes.append(p)

# Also add the framework primes
for p in [23, 67, 107, 167, 197, 263, 349]:
    if p not in test_primes:
        test_primes.append(p)
test_primes.sort()

# Limit to reasonable sizes
test_primes = [p for p in test_primes if BrandtModule(p).hecke_matrix(2).nrows() <= 250]

print("=" * 75)
print("RECEIPT 236c: MAX NON-SHARED NEIGHBOR DISTANCE")
print("=" * 75)
print()
print(f"Testing {len(test_primes)} primes from {test_primes[0]} to {test_primes[-1]}")
print()

all_hold = True
max_seen = 0
results = []

for p_val in test_primes:
    r = max_nonshared_neighbor_dist(p_val)
    if r is None:
        continue
    results.append(r)
    if r['max_nonshared_dist'] > max_seen:
        max_seen = r['max_nonshared_dist']
    if not r['bound_holds']:
        all_hold = False
        print(f"  ✗ p={p_val}: max non-shared neighbor dist = {r['max_nonshared_dist']} > 3  "
              f"(dim={r['dim']}, diam={r['diam']})")

    if p_val in [23, 67, 107, 167, 197, 263, 349] or r['max_nonshared_dist'] > 3:
        print(f"  p={p_val:5d}: dim={r['dim']:3d}, diam={r['diam']:2d}, "
              f"max_d={r['max_nonshared_dist']:2d}  "
              f"{'✓' if r['bound_holds'] else '✗ BREACH'}")

print()
print(f"Tested {len(results)} primes.")
print(f"Max non-shared neighbor distance seen: {max_seen}")
print()

if all_hold:
    print(f"✓ ALL {len(results)} primes: max non-shared neighbor dist ≤ 3")
    print(f"  → |k| ≤ 2 is GUARANTEED for all tested primes")
    print(f"  → The curvature range [-2/3, +2/3] holds")
    print()
    print(f"  Diameter range: {min(r['diam'] for r in results)}–{max(r['diam'] for r in results)}")
    print(f"  Dimension range: {min(r['dim'] for r in results)}–{max(r['dim'] for r in results)}")
else:
    breach = [r for r in results if not r['bound_holds']]
    print(f"✗ {len(breach)} primes BREACH the bound:")
    for r in breach[:10]:
        print(f"  p={r['p']}: max_d={r['max_nonshared_dist']}, dim={r['dim']}, diam={r['diam']}")

# Distribution of max_d values
from collections import Counter
d_counts = Counter(r['max_nonshared_dist'] for r in results)
print(f"\nDistribution of max non-shared neighbor distances:")
for d in sorted(d_counts.keys()):
    bar = "█" * d_counts[d]
    print(f"  max_d = {d}: {d_counts[d]:4d} primes  {bar}")
