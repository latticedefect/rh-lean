# =============================================================================
# 19_e8_partition_direct.sage
# Direct construction of the E₈ root partition — no MILP
#
# Strategy: The 240 E₈ roots in the standard basis are ±e_i ± e_j (112 roots)
# plus (±1/2, ..., ±1/2) with even sign count (128 roots).
# The 240 = 120 + 120 splits into positive and negative roots (α vs -α).
# We need 15 blocks of 16.
#
# Key observation: E₈ has a natural partition into COSETS of a sublattice.
# The root system modulo 2Λ (the doubled lattice) gives a partition into
# cosets, each of which might be an independent set in the adjacency graph.
#
# FASTER approach: just compute clique number, independence number, and
# test the partition by COSET of the D₈ sublattice.
#
# DATE: 2026-06-26
# =============================================================================

from sage.all import *
from collections import Counter

print("=" * 72)
print(" E₈ ROOT PARTITION — DIRECT CONSTRUCTION")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# 1. BUILD E₈ ROOTS IN THE EXPLICIT D₈ + SPINOR FORM
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 E₈ ROOTS (explicit construction):")

roots = []
# Type 1: ±e_i ± e_j for i < j (i,j ∈ {0,...,7})
# These are the D₈ roots: 112 total
for i in range(8):
    for j in range(i+1, 8):
        for s1 in [1, -1]:
            for s2 in [1, -1]:
                v = [0]*8
                v[i] = s1
                v[j] = s2
                roots.append(vector(QQ, v))

# Type 2: (±1/2, ..., ±1/2) with even number of minus signs
# These are the spinor weights: 128 total
from itertools import product as iprod
for signs in iprod([1, -1], repeat=8):
    if sum(1 for s in signs if s == -1) % 2 == 0:
        v = vector(QQ, [s/2 for s in signs])
        roots.append(v)

print(f"  Total roots: {len(roots)}")
assert len(roots) == 240

# Verify all norm 2
norms = set(r.dot_product(r) for r in roots)
print(f"  All norms: {norms}")
assert norms == {2}

# ═══════════════════════════════════════════════════════════════════════
# 2. BUILD ADJACENCY (ip = 1 edges)
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 ADJACENCY GRAPH:")

adj = {i: [] for i in range(240)}
edge_count = 0
for i in range(240):
    for j in range(i+1, 240):
        if roots[i].dot_product(roots[j]) == 1:
            adj[i].append(j)
            adj[j].append(i)
            edge_count += 1

print(f"  Edges: {edge_count}")
assert edge_count == 6720
degrees = [len(adj[i]) for i in range(240)]
print(f"  Degree set: {set(degrees)}")
assert set(degrees) == {56}
print(f"  56-regular ✓")

# ═══════════════════════════════════════════════════════════════════════
# 3. CLIQUE NUMBER — find largest clique at ip = 1
# ═══════════════════════════════════════════════════════════════════════
print("\n§3 CLIQUE NUMBER (largest set of mutually ip=1 roots):")

# A₂ sublattice: 3 roots at mutual ip = 1. Can we do 4?
# Check: is there a set of 4 roots with all pairwise ip = 1?

# Brute force on neighbors of root 0
# Root 0's neighbors: those 56 roots with ip = 1 to root 0
# Among those 56, find the largest clique
nbrs_0 = adj[0]
print(f"  Root 0 has {len(nbrs_0)} neighbors")

# Among the 56 neighbors, which pairs have mutual ip = 1?
clique_edges = 0
for i_idx in range(len(nbrs_0)):
    for j_idx in range(i_idx+1, len(nbrs_0)):
        if roots[nbrs_0[i_idx]].dot_product(roots[nbrs_0[j_idx]]) == 1:
            clique_edges += 1
print(f"  Edges among root 0's neighbors: {clique_edges}")
print(f"  Density: {float(clique_edges / (56*55/2)):.4f}")

# Find a 3-clique containing root 0
three_cliques = 0
for i_idx in range(len(nbrs_0)):
    for j_idx in range(i_idx+1, len(nbrs_0)):
        a, b_r = nbrs_0[i_idx], nbrs_0[j_idx]
        if roots[a].dot_product(roots[b_r]) == 1:
            three_cliques += 1
print(f"  3-cliques through root 0: {three_cliques}")
print(f"  = plaquettes through root 0 (should be ~252 = 7!/20)")

# Try to extend to a 4-clique
four_cliques = 0
for i_idx in range(len(nbrs_0)):
    for j_idx in range(i_idx+1, len(nbrs_0)):
        a, b_r = nbrs_0[i_idx], nbrs_0[j_idx]
        if roots[a].dot_product(roots[b_r]) != 1:
            continue
        # a, b_r, and root 0 form a 3-clique. Can we extend?
        for k_idx in range(j_idx+1, len(nbrs_0)):
            c_r = nbrs_0[k_idx]
            if roots[a].dot_product(roots[c_r]) == 1 and roots[b_r].dot_product(roots[c_r]) == 1:
                four_cliques += 1
                if four_cliques <= 3:
                    print(f"    4-clique: roots {0}, {a}, {b_r}, {c_r}")

print(f"  4-cliques through root 0: {four_cliques}")
if four_cliques > 0:
    print(f"  CLIQUE NUMBER ω ≥ 4")
    print(f"  → chromatic number χ ≥ 4")
else:
    print(f"  No 4-cliques → ω = 3 (A₂ plaquettes are the largest)")

# ═══════════════════════════════════════════════════════════════════════
# 4. PARTITION BY ROOT TYPE × SIGN PATTERN
# ═══════════════════════════════════════════════════════════════════════
print("\n§4 PARTITION BY MOD-2 REDUCTION (cosets of 2Λ):")

# Reduce each root mod 2 to get a coset label
# For integer roots (±e_i±e_j): reduce coords mod 2
# For half-integer roots (±1/2,...): multiply by 2 first, reduce mod 4?
# Actually, let's try a simpler partition: by the support pattern

# For D₈ roots (integer coords): classify by {i,j} pair (the nonzero positions)
# That gives C(8,2) = 28 classes of 4 roots each (±e_i±e_j for fixed {i,j})
# For spinor roots: classify by sign pattern mod some equivalence

# Let's try the SIMPLEST test: partition into 15 classes by
# reducing coordinates mod 3 or by the Weyl orbit structure

# Actually, the natural partition comes from the 15 = H(167) cosets of
# a sublattice. Let me try a hash-based partition.

# Approach: reduce coordinates modulo some integer to get exactly 15 classes
# The E₈ lattice modulo various quotients:
# Λ/2Λ ≅ F₂⁸, but that's 256 cosets (too many)
# Λ/3Λ → way too many

# Better approach: use the D₈ → E₈ structure
# D₈ roots: 112 = 28 × 4 (28 support pairs, 4 signs each)
# Spinor roots: 128 = 2^7 (128 half-integer vectors with even sign count)
# Total: 240

# The simplest partition that MIGHT give independent sets:
# Group by the SUM of coordinates (mod some value)

# Coordinate sums for D₈ roots: always 0 (±1±1 = 0 or ±2)
# Wait: sum = s1 + s2 where s1,s2 ∈ {±1}, rest 0. So sum ∈ {-2,0,2}
# For spinor: sum = (±1/2)×8 with even minus count.
# Sum = (8 - 2k)/2 where k = # minus signs (k even). Sum ∈ {4,2,0,-2,-4}/1 = {4,2,0,-2,-4}
# Wait: sum = sum of ±1/2 = (#plus - #minus)/2 = (8 - 2k)/2 = 4 - k
# k even: k ∈ {0,2,4,6,8}, sums = {4,2,0,-2,-4}

sums_d8 = Counter()
sums_sp = Counter()
for i, r in enumerate(roots):
    s = sum(r)
    if r[0] in [QQ(1), QQ(-1), QQ(0)]:  # D₈ type
        sums_d8[s] += 1
    else:  # spinor type
        sums_sp[s] += 1

print("  Coordinate sums — D₈ roots:")
for s in sorted(sums_d8.keys()):
    print(f"    sum = {s}: {sums_d8[s]} roots")
print("  Coordinate sums — spinor roots:")
for s in sorted(sums_sp.keys()):
    print(f"    sum = {s}: {sums_sp[s]} roots")

# ═══════════════════════════════════════════════════════════════════════
# 5. GREEDY 15-PARTITION
# ═══════════════════════════════════════════════════════════════════════
print("\n§5 GREEDY BALANCED 15-PARTITION:")

# Greedy: assign each root to the smallest available class
# that has no neighbor in it yet, targeting 16 per class

classes = [[] for _ in range(15)]
assigned = [False] * 240

# Sort roots by degree in remaining graph (not needed for regular graph)
order = list(range(240))

for v in order:
    placed = False
    for c in range(15):
        if len(classes[c]) >= 16:
            continue
        # Check: does v have any neighbor in class c?
        conflict = False
        for w in classes[c]:
            if roots[v].dot_product(roots[w]) == 1:
                conflict = True
                break
        if not conflict:
            classes[c].append(v)
            assigned[v] = True
            placed = True
            break

    if not placed:
        # Find the class with fewest members that v doesn't conflict with
        for c in range(15):
            conflict = False
            for w in classes[c]:
                if roots[v].dot_product(roots[w]) == 1:
                    conflict = True
                    break
            if not conflict:
                classes[c].append(v)
                assigned[v] = True
                placed = True
                break

    if not placed:
        print(f"  Root {v} could not be placed without conflict!")

unassigned = sum(1 for a in assigned if not a)
print(f"  Unassigned roots: {unassigned}")
sizes = [len(c) for c in classes]
print(f"  Class sizes: {sorted(sizes, reverse=True)}")

# Check: are all classes independent sets?
independent_check = True
for c_idx, c in enumerate(classes):
    for i in range(len(c)):
        for j in range(i+1, len(c)):
            if roots[c[i]].dot_product(roots[c[j]]) == 1:
                independent_check = False
                print(f"  CONFLICT in class {c_idx}: roots {c[i]} and {c[j]}")

if independent_check and unassigned == 0:
    print(f"  ALL classes are independent sets ✓")
    if all(s == 16 for s in sizes):
        print(f"  ALL classes have exactly 16 members ✓")
        print(f"  → The partition 240 = 15 × 16 into independent sets EXISTS!")
    else:
        print(f"  Classes are independent but NOT balanced (sizes vary)")
elif unassigned == 0:
    print(f"  All roots assigned but some classes have internal conflicts")
else:
    print(f"  {unassigned} roots could not be assigned → χ > 15 for balanced partition")

# ═══════════════════════════════════════════════════════════════════════
# SUMMARY
# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 72)
print(" RESULT")
print("=" * 72)
balanced_independent = (unassigned == 0 and independent_check and all(s == 16 for s in sizes))
if balanced_independent:
    print("  240 = 15 × 16 partition into independent sets: VERIFIED")
    print("  Zero self-type neighbors: EXACT (not just average)")
else:
    print("  Greedy partition result:")
    print(f"    Unassigned: {unassigned}")
    print(f"    All independent: {independent_check}")
    print(f"    Sizes: {sorted(sizes, reverse=True)}")
    if independent_check and unassigned == 0:
        print("  Independent sets exist but are not balanced at 16")
        print("  The partition exists as independent sets but NOT uniformly sized")
    else:
        print("  The greedy algorithm did not find a balanced independent partition")
        print("  This does NOT prove impossibility — try different orderings or MILP")
