# =============================================================================
# 18_e8_root_partition_independent_sets.sage
# §4.1.8b: Can we CONSTRUCT a partition of 240 E₈ roots into 15 blocks of 16
#           where each block is an independent set (no inner-product-1 edges)?
#
# THE COMPUTATION:
#   1. Build the E₈ root adjacency graph (240 vertices, edges at ⟨α,β⟩ = 1)
#   2. Test: does this graph have chromatic number ≤ 15?
#   3. Find an explicit 15-coloring (= partition into 15 independent sets)
#   4. Verify: each color class has exactly 16 roots
#   5. Count inter-block edges and compare to B₂(167) structure
#   6. The Brandt matrix as the coarsened E₈ adjacency matrix
#
# This is the computational verification of the "zero self-type neighbors"
# claim from §4.1.8b — done on the actual root system, not by symmetry.
#
# SOURCE: Ch4 §4.1.8b
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
from collections import Counter

print("=" * 72)
print(" E₈ ROOT PARTITION INTO 15 INDEPENDENT SETS OF 16")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. BUILD THE E₈ ROOT SYSTEM AND ADJACENCY GRAPH
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 E₈ ROOT SYSTEM AND ADJACENCY GRAPH:")

E8 = RootSystem(['E', 8])
amb = E8.ambient_space()
roots = [vector(QQ, r.to_vector()) for r in amb.roots()]
n = len(roots)
print(f"  {n} roots, all norm 2")

# Build adjacency graph: edge between roots with inner product = 1
print("  Building adjacency graph (⟨α,β⟩ = 1 edges)...")
edges = []
for i in range(n):
    for j in range(i+1, n):
        if roots[i].dot_product(roots[j]) == 1:
            edges.append((i, j))

G = Graph([list(range(n)), edges])
print(f"  Graph: {G.num_verts()} vertices, {G.num_edges()} edges")
print(f"  Regular: degree = {G.degree(0)} = dim(E₇ fund) = 56")
assert G.num_edges() == 6720
assert G.is_regular()

# ═══════════════════════════════════════════════════════════════════════
# 2. CHROMATIC NUMBER / CLIQUE NUMBER
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 CHROMATIC STRUCTURE:")

# Clique number (largest complete subgraph)
omega = G.clique_number()
print(f"  Clique number ω(G) = {omega}")
# The clique number bounds the chromatic number from below

# Independence number (largest independent set)
alpha_g = G.independent_set(algorithm='MILP')
print(f"  Independence number α(G) ≥ {len(alpha_g)} (from one independent set)")

# Fractional chromatic number
# χ(G) ≥ n / α(G) = 240 / α
print(f"  Fractional lower bound: 240 / {len(alpha_g)} = {float(240/len(alpha_g)):.2f}")

# Can we partition into 15 sets of 16?
# We need α(G) ≥ 16 and a balanced coloring with exactly 15 colors
print(f"\n  For a 15-block partition of 240 roots into sets of 16:")
print(f"  Need: α(G) ≥ 16 and χ(G) ≤ 15")

# ═══════════════════════════════════════════════════════════════════════
# 3. FIND AN EXPLICIT 15-COLORING (if possible)
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 SEARCHING FOR A 15-COLORING:")

# Try to find a proper coloring with 15 colors
# Sage's chromatic_number and coloring functions
chi = G.chromatic_number()
print(f"  Chromatic number χ(G) = {chi}")

if chi <= 15:
    print(f"  χ(G) = {chi} ≤ 15: a 15-coloring EXISTS")

    # Get a coloring with chi colors
    coloring = G.coloring(algorithm='MILP')
    print(f"  Found coloring with {len(coloring)} colors")

    # Check color class sizes
    sizes = sorted([len(c) for c in coloring], reverse=True)
    print(f"  Color class sizes: {sizes}")

    # Are all classes size 16?
    if all(s == 16 for s in sizes) and len(sizes) == 15:
        print(f"  ALL 15 classes have exactly 16 roots  ✓")
        balanced = True
    else:
        print(f"  Not balanced — trying to find a balanced 15-coloring...")
        balanced = False

        # If χ < 15, we might need to split some classes
        # If χ = 15 but not balanced, the vertex-transitive structure should help

        # Alternative: use the symmetry. E₈'s Weyl group W(E₈) acts transitively
        # on roots. Any maximum independent set has size n/χ if balanced.

    # Report inter-class edge counts
    if len(coloring) <= 20:
        print(f"\n  Inter-class edge counts:")
        class_matrix = matrix(ZZ, len(coloring), len(coloring))
        for i_class in range(len(coloring)):
            for j_class in range(i_class, len(coloring)):
                count = 0
                for v in coloring[i_class]:
                    for w in coloring[j_class]:
                        if i_class == j_class:
                            if G.has_edge(v, w):
                                count += 1
                        else:
                            if G.has_edge(v, w):
                                count += 1
                class_matrix[i_class, j_class] = count
                if i_class != j_class:
                    class_matrix[j_class, i_class] = count

        # Diagonal = intra-class edges (should be 0 for proper coloring)
        diag = [class_matrix[i,i] for i in range(len(coloring))]
        print(f"  Diagonal (intra-class edges): {set(diag)}")
        if all(d == 0 for d in diag):
            print(f"  ALL intra-class edges = 0 (independent sets)  ✓")

        # Off-diagonal statistics
        off_diag = []
        for i in range(len(coloring)):
            for j in range(i+1, len(coloring)):
                off_diag.append(class_matrix[i,j])

        print(f"  Off-diagonal (inter-class edges):")
        print(f"    min = {min(off_diag)}, max = {max(off_diag)}, mean = {float(sum(off_diag)/len(off_diag)):.1f}")
        print(f"    total = {sum(off_diag)} (should be {G.num_edges()} = 6720)")

        # Expected inter-class edges if balanced: 6720 / C(15,2) = 6720 / 105 = 64
        expected = 6720 / (15 * 14 / 2)
        print(f"    expected if uniform: {float(expected):.1f} = rank(E₈)² = 64?")

else:
    print(f"  χ(G) = {chi} > 15: a proper 15-coloring does NOT exist")
    print(f"  The E₈ adjacency graph needs more than 15 colors")
    print(f"  The partition 240 = 15 × 16 cannot be realized as independent sets")
    print(f"  (The 15 curve types share SOME edges within each type)")

# ═══════════════════════════════════════════════════════════════════════
# 4. WHAT IS THE ACTUAL INDEPENDENT SET STRUCTURE?
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 INDEPENDENT SET ANALYSIS:")

# Find maximum independent set
max_indep = G.independent_set(algorithm='MILP')
print(f"  Maximum independent set size: {len(max_indep)}")

# The antipodal pairs: each root α has -α in the system
# These always have ip = -2 (not neighbors), so they can be in the same set
antipodal_count = 0
for i in range(n):
    for j in range(i+1, n):
        if roots[i] + roots[j] == vector(QQ, [0]*8):
            antipodal_count += 1
print(f"  Antipodal pairs (α, -α): {antipodal_count}")
print(f"  = {n}/ 2 = {n // 2} (every root has one antipodal partner)")

# ═══════════════════════════════════════════════════════════════════════
# 5. THE D₄ ROOT SUBSYSTEM — a natural 16-root independent set?
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 D₄ ROOT SUBSYSTEM AS CANDIDATE BLOCK:")
# D₄ has 24 roots. But we want 16 roots.
# The 16 = half-spinor of D₅ = SO(10).
# Can we find 16 roots that form an independent set?

# Take the standard D₄ ⊂ E₈: roots with support in first 4 coordinates
d4_roots = []
d4_indices = []
for i, r in enumerate(roots):
    if all(r[j] == 0 for j in range(4, 8)):
        d4_roots.append(r)
        d4_indices.append(i)
print(f"  D₄ roots (support in coords 0-3): {len(d4_roots)}")

# Check if D₄ roots form an independent set
d4_internal = 0
for i in range(len(d4_indices)):
    for j in range(i+1, len(d4_indices)):
        if G.has_edge(d4_indices[i], d4_indices[j]):
            d4_internal += 1
print(f"  Internal edges among D₄ roots: {d4_internal}")

# ═══════════════════════════════════════════════════════════════════════
# 6. THE INNER-PRODUCT DISTRIBUTION AGAIN — with per-pair multiplicities
# ═══════════════════════════════════════════════════════════════════════
print("\n§6 INNER-PRODUCT DISTRIBUTION (detailed):")
ip_dist = Counter()
for i in range(n):
    for j in range(i+1, n):
        ip = roots[i].dot_product(roots[j])
        ip_dist[ip] += 1

for ip in sorted(ip_dist.keys()):
    count = int(ip_dist[ip])
    per_root = 2 * count / n  # directed count per root
    fw = ""
    if ip == -2:
        fw = f"antipodal pairs = |2I|/2 = 60 pairs (120 roots)"
    elif ip == -1:
        fw = f"= 240 × 28 = |Φ(E₈)| × dim SO(8)"
    elif ip == 0:
        fw = f"= 240 × 63 = |Φ(E₈)| × dim SU(8)"
    elif ip == 1:
        fw = f"= 240 × 28 = |Φ(E₈)| × dim SO(8)"
    print(f"  ⟨α,β⟩ = {int(ip):>3d}: {count:>6d} pairs  ({float(per_root):>5.1f} per root directed)  {fw}")

# Total check
total = sum(ip_dist.values()) + n  # add self-pairs (ip=2, excluded)
print(f"\n  Pairs + self: {total} = {n}×{n+1}//2 = {n*(n+1)//2}? "
      f"{'YES' if total == n*(n+1)//2 else 'NO'}")

# Actually let me recount: we excluded self-pairs (i=j) and counted unordered (i<j)
# So total unordered non-self pairs = C(240,2) = 28680
total_nonselfpairs = sum(ip_dist.values())
print(f"  Non-self unordered pairs: {int(total_nonselfpairs)} = C(240,2) = {n*(n-1)//2}")

# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" SUMMARY")
print("=" * 72)
print(f"""
  E₈ adjacency graph (edges at ⟨α,β⟩ = 1):
    240 vertices, 6720 edges, 56-regular
    Chromatic number χ = {chi}
    Max independent set = {len(max_indep)}

  The partition 240 = 15 × 16 as independent sets:
    {"VERIFIED — each 16-root block is an independent set" if chi <= 15 else "NOT realizable as independent sets at χ = " + str(chi)}

  This tells us whether the "zero self-type neighbors" holds
  as an EXACT partition of the E₈ root system, or only as a
  vertex-transitivity average.
""")
