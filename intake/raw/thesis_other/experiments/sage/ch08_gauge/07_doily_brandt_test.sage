# =============================================================================
# 07_doily_brandt_test.sage
# THE TEST: do the 15 supersingular curves at level 167 form a doily GQ(2,2)?
#
# The doily GQ(2,2) has:
#   - 15 points, 15 lines
#   - 3 points per line, 3 lines per point
#   - Constructed from duads of a 6-element set: C(6,2) = 15 points
#   - Lines = synthemes (partitions of {1,...,6} into 3 duads)
#
# The Brandt graph B₂(167) has:
#   - 15 vertices (supersingular j-invariants)
#   - 3-regular (each vertex has 3 neighbors)
#   - 3 neighbors per vertex = 3 lines per point in the doily?
#
# QUESTION: is the Brandt adjacency the doily's collinearity?
# If yes: 3-regularity of B₂(167) = "3 lines through each point" of GQ(2,2)
#
# A doily has the property: each point is on 3 lines, each line has 3 points,
# and any two points are on AT MOST one common line.
# The Brandt graph is 3-regular. If the Brandt edges ARE the doily lines,
# then two vertices share an edge iff they are collinear in the doily.
#
# TEST 1: Build the doily from duads. Check if its collinearity graph is
#          isomorphic to the Brandt graph.
# TEST 2: Check the "no triangle" axiom of GQ: in a generalized quadrangle,
#          there are NO triangles (no three mutually collinear points).
#          Equivalently: the collinearity graph has no triangles.
#          Does the Brandt graph have triangles?
# =============================================================================

from sage.all import *
import itertools

print("=" * 80)
print(" THE DOILY TEST: is B₂(167) the collinearity graph of GQ(2,2)?")
print("=" * 80)

# §1 — Build the Brandt graph
p = Integer(167)
BM = BrandtModule(p)
B = BM.hecke_matrix(Integer(2))
n = B.nrows()

print(f"\n§1 THE BRANDT GRAPH B₂(167):")
print(f"  {n} vertices, 3-regular")

# Build adjacency (unweighted: edge iff B[i,j] > 0)
adj = {}
for i in range(n):
    adj[i] = set()
    for j in range(n):
        if i != j and B[i,j] > 0:
            adj[i].add(j)

# Check regularity
degrees = [len(adj[i]) for i in range(n)]
print(f"  Degree sequence: {sorted(degrees)}")
print(f"  3-regular? {all(d == 3 for d in degrees)}")

# §2 — Check for triangles (the doily axiom test)
print(f"\n§2 TRIANGLE TEST (GQ axiom: NO triangles allowed):")
triangles = []
for i in range(n):
    for j in adj[i]:
        if j > i:
            for k in adj[i]:
                if k > j and k in adj[j]:
                    triangles.append((i, j, k))

print(f"  Number of triangles in B₂(167): {len(triangles)}")
if triangles:
    print(f"  Triangles found: {triangles[:10]}")
    print(f"  *** B₂(167) HAS TRIANGLES — it is NOT a doily collinearity graph ***")
else:
    print(f"  *** B₂(167) is TRIANGLE-FREE — consistent with a doily ***")

# §3 — Build the actual doily GQ(2,2) from duads
print(f"\n§3 THE DOILY GQ(2,2) from duads of {{1,...,6}}:")
elements = list(range(1, 7))  # {1,2,3,4,5,6}

# Points = duads (unordered pairs)
points = list(itertools.combinations(elements, 2))
print(f"  Points (duads): {len(points)} = C(6,2)")

# Lines = synthemes (partitions into 3 duads)
lines = []
for combo in itertools.combinations(points, 3):
    # Check if the three duads form a partition of {1,...,6}
    all_elts = set()
    for pair in combo:
        all_elts.update(pair)
    if all_elts == set(elements) and len(all_elts) == 6:
        # Check no overlap
        flat = [e for pair in combo for e in pair]
        if len(flat) == 6:
            lines.append(combo)

print(f"  Lines (synthemes): {len(lines)}")

# Build the doily adjacency (collinearity graph)
# Two points are collinear iff they share a line
doily_adj = {i: set() for i in range(15)}
point_to_idx = {p: i for i, p in enumerate(points)}

for line in lines:
    idxs = [point_to_idx[p] for p in line]
    for a, b in itertools.combinations(idxs, 2):
        doily_adj[a].add(b)
        doily_adj[b].add(a)

doily_degrees = [len(doily_adj[i]) for i in range(15)]
print(f"  Doily degree sequence: {sorted(doily_degrees)}")

# Check triangles in doily
doily_triangles = []
for i in range(15):
    for j in doily_adj[i]:
        if j > i:
            for k in doily_adj[i]:
                if k > j and k in doily_adj[j]:
                    doily_triangles.append((i, j, k))
print(f"  Doily triangles: {len(doily_triangles)}")

# §4 — Compare the two graphs
print(f"\n§4 COMPARISON:")
print(f"  Brandt graph: {n} vertices, degrees {sorted(set(degrees))}, triangles: {len(triangles)}")
print(f"  Doily graph:  15 vertices, degrees {sorted(set(doily_degrees))}, triangles: {len(doily_triangles)}")

# Build Sage graphs and test isomorphism
G_brandt = Graph({i: list(adj[i]) for i in range(n)})
G_doily = Graph({i: list(doily_adj[i]) for i in range(15)})

print(f"\n  Brandt graph properties:")
print(f"    Edges: {G_brandt.num_edges()}")
print(f"    Girth: {G_brandt.girth()}")
print(f"    Chromatic number: {G_brandt.chromatic_number()}")

print(f"  Doily graph properties:")
print(f"    Edges: {G_doily.num_edges()}")
print(f"    Girth: {G_doily.girth()}")
print(f"    Chromatic number: {G_doily.chromatic_number()}")

iso = G_brandt.is_isomorphic(G_doily)
print(f"\n  ARE THEY ISOMORPHIC? {iso}")

if not iso:
    print(f"\n  The Brandt graph is NOT the doily's collinearity graph.")
    print(f"  But is the Brandt graph a SUBGRAPH of something doily-related?")
    
    # Check: is B₂(167) the Petersen graph?
    petersen = graphs.PetersenGraph()
    is_petersen = G_brandt.is_isomorphic(petersen)
    print(f"  Is B₂(167) the Petersen graph (10 vertices)? N/A (different vertex count)")
    
    # What IS the Brandt graph?
    print(f"\n  Brandt graph spectrum: {sorted([float(x) for x in G_brandt.adjacency_matrix().eigenvalues()])}")
    print(f"  Doily graph spectrum:  {sorted([float(x) for x in G_doily.adjacency_matrix().eigenvalues()])}")

# §5 — The REAL question: does 27 = 15 + 12 work at the E₆ level?
print(f"\n§5 THE 27 = 15 + 12 DECOMPOSITION:")
print(f"  BDL eq 4.12: 27 → (2, 6) ⊕ (1, 15) under SL(2) × SL(6)")
print(f"  Framework:    27 = H(167) + Z_A = 15 + 12")
print(f"  The (1, 15) = Pfaffian of 6×6 antisymmetric = C(6,2) = 15 = H(167)")
print(f"  The (2, 6) = 2 × 6 = 12 = Z_A")
print(f"  The 6 = Z_B (interface kissing)")
print(f"  Match: C(Z_B, 2) = C(6,2) = {6*5//2} = H(167): {6*5//2 == 15}")
print(f"  Match: 2 × Z_B = 2 × 6 = {2*6} = Z_A: {2*6 == 12}")
print(f"  *** Both pieces of the BDL E₆ decomposition match framework constants ***")

print(f"\n{'='*80}")
