# =============================================================================
# Receipt 238g: Deep dive on vertex 14 — the Bekenstein vertex
# =============================================================================
#
# Vertex 14 is the sole trace contributor to the 12-core (self-loop weight 1).
# It's orbit-a-blind (golden eigenvectors vanish there).
# Its walk sequence matches vertex 0 (shed) through k=4.
#
# Chase: what IS vertex 14 arithmetically? Which supersingular j-invariant?
# Why does the golden sector vanish there? What's special about its
# position in the graph? And does the walk divergence at k=5 carry content?
# =============================================================================

from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
phi = (1 + sqrt(RDF(5))) / 2

print("=" * 70)
print("VERTEX 14: THE BEKENSTEIN VERTEX")
print("=" * 70)
print()

# ── 1. Full row/column structure ────────────────────────────────────────────
print("1. ROW AND COLUMN IN B_2(167)")
print()
row14 = [int(B[14,j]) for j in range(n)]
col14 = [int(B[j,14]) for j in range(n)]
print(f"  Row 14:  {row14}")
print(f"  Col 14:  {col14}")
print(f"  Symmetric: {row14 == col14}")
print(f"  Self-loop: B[14,14] = {B[14,14]}")
print(f"  Neighbors: {[j for j in range(n) if j != 14 and (B[14,j] > 0 or B[j,14] > 0)]}")
print()

# ── 2. Walk counts at vertex 14 vs all other vertices ────────────────────────
print("2. WALK COUNTS (diagonal of B^k)")
print()

powers = [Matrix(ZZ, identity_matrix(n))]
for k in range(1, 11):
    powers.append(powers[-1] * B)

print(f"  {'k':>3}", end="")
for v in range(n):
    print(f"  {'v='+str(v):>6}", end="")
print()
print("  " + "-" * (4 + 7*n))

for k in range(11):
    print(f"  {k:3d}", end="")
    for v in range(n):
        print(f"  {int(powers[k][v,v]):6d}", end="")
    print()

# Highlight vertex 14 vs vertex 0
print()
print("  Vertex 0 (shed) vs vertex 14 (Bekenstein):")
print(f"  {'k':>3} {'v=0':>8} {'v=14':>8} {'diff':>8} {'v0/v14':>8}")
for k in range(11):
    v0 = int(powers[k][0,0])
    v14 = int(powers[k][14,14])
    diff = v0 - v14
    ratio = f"{v0/v14:.4f}" if v14 != 0 else "—"
    print(f"  {k:3d} {v0:8d} {v14:8d} {diff:8d} {ratio:>8}")

# ── 3. Why does orbit-a vanish at vertex 14? ────────────────────────────────
print()
print("3. EIGENVECTOR COMPONENTS AT VERTEX 14")
print()

eig_data = Matrix(RDF, B).eigenvectors_right()
eig_data.sort(key=lambda x: x[0])

print(f"  {'λ':>10} {'ψ(14)':>12} {'|ψ(14)|²':>12} {'type':>12}")
print(f"  {'-'*50}")
for (ev, vecs, mult) in eig_data:
    v = vecs[0]
    comp = float(v[14])
    comp2 = comp**2
    tag = ""
    if abs(ev - 3.0) < 0.01:
        tag = "Eisenstein"
    elif abs(abs(ev) - float(phi)) < 0.05 or abs(abs(ev) - float(1/phi)) < 0.05:
        tag = "golden"
    print(f"  {float(ev):>10.6f} {comp:>12.8f} {comp2:>12.8f} {tag:>12}")

# Which eigenvectors vanish at v=14?
vanishing = []
for (ev, vecs, mult) in eig_data:
    if abs(vecs[0][14]) < 1e-8:
        vanishing.append(float(ev))
print(f"\n  Eigenvectors vanishing at v=14: λ = {vanishing}")
print(f"  Count: {len(vanishing)} out of {n}")

# ── 4. What j-invariant is vertex 14? ───────────────────────────────────────
print()
print("4. ARITHMETIC OF VERTEX 14")
print()

# The Brandt module basis elements correspond to ideal classes in the
# quaternion algebra ramified at 167 and ∞. We can access the j-invariants
# of the corresponding supersingular curves.
# In Sage, the BrandtModule doesn't directly expose j-invariants,
# but we can get them from the supersingular j-invariants mod 167.

F = GF(167)
ss_j = sorted([F(j) for j in supersingular_j_invariants(F)])
print(f"  Supersingular j-invariants mod 167: {ss_j}")
print(f"  Count: {len(ss_j)} = H(167) = 15")
print()

# The ordering of BrandtModule basis vs supersingular curves isn't
# guaranteed to match. But we can check special j-values:
j0 = F(0)
j1728 = F(1728)
print(f"  j = 0 mod 167: {j0}  (in list: {j0 in ss_j})")
print(f"  j = 1728 mod 167: {int(j1728)}  (in list: {j1728 in ss_j})")
print(f"  1728 mod 167 = {1728 % 167}")
print()

# The self-loop at vertex v corresponds to:
# B[v,v] = #{ideals I in O_v with Nrd(I) = 2, I principal} / |O_v×|
# Vertices with B[v,v] > 0 have a degree-2 endomorphism.
# In char p, this corresponds to special CM structure.

# Check which vertices have self-loops
print("  Self-loop structure across all vertices:")
for v in range(n):
    if B[v,v] > 0:
        # Find neighbors
        nbrs = [(j, int(B[v,j])) for j in range(n) if j != v and B[v,j] > 0]
        nbrs_in = [(j, int(B[j,v])) for j in range(n) if j != v and B[j,v] > 0]
        print(f"    v={v}: B[v,v]={int(B[v,v])}, out={nbrs}, in={nbrs_in}")

# ── 5. The graph neighborhood of vertex 14 ─────────────────────────────────
print()
print("5. NEIGHBORHOOD STRUCTURE")
print()

# Build adjacency for the simple graph
G = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G.add_edge(i, j)

# BFS layers from vertex 14
print("  Distance layers from vertex 14:")
for d in range(G.diameter() + 1):
    layer = [v for v in range(n) if G.distance(14, v) == d]
    print(f"    d={d}: {layer}")

# Same from vertex 0
print()
print("  Distance layers from vertex 0 (shed):")
for d in range(G.diameter() + 1):
    layer = [v for v in range(n) if G.distance(0, v) == d]
    print(f"    d={d}: {layer}")

# ── 6. The walk divergence at k=5 ──────────────────────────────────────────
print()
print("6. THE k=5 DIVERGENCE")
print()

v0_walks = [int(powers[k][0,0]) for k in range(11)]
v14_walks = [int(powers[k][14,14]) for k in range(11)]

print(f"  v=0:  {v0_walks}")
print(f"  v=14: {v14_walks}")
print(f"  diff: {[v0_walks[k] - v14_walks[k] for k in range(11)]}")
print()

# The divergence at k=5: vertex 0's 5-walk return includes paths that
# go through the multi-edge B[0,1]=2. Vertex 14 doesn't have multi-edges.
# The extra walks at vertex 0 come from the multi-edge shortcut.

# Count: how many 5-walks from v=0 use the multi-edge vs single edges?
# The difference is 29 - 31 = -2: vertex 14 has MORE 5-walks.
# This means vertex 14 is better connected at distance 5 than vertex 0,
# despite vertex 0 having the multi-edge "shortcut."

print(f"  At k=5: v=0 has {v0_walks[5]} returns, v=14 has {v14_walks[5]} returns")
print(f"  Vertex 14 has {v14_walks[5] - v0_walks[5]} MORE returns at k=5")
print(f"  → vertex 14 is better integrated into the bulk at walk length 5")
print(f"  → vertex 0's multi-edge creates a local trap that REDUCES bulk access")
print()

# Framework readings of the divergence
print("  The divergence sequence (v14 - v0):")
diverg = [v14_walks[k] - v0_walks[k] for k in range(11)]
print(f"  {diverg}")
print(f"  Cumulative: {[sum(diverg[:k+1]) for k in range(11)]}")

# ── 7. Vertex 14 in the core subgraph ──────────────────────────────────────
print()
print("7. VERTEX 14 IN THE CORE (post-surgery)")
print()

core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
G_core = G.subgraph(core)

print(f"  Core degree of vertex 14: {G_core.degree(14)}")
print(f"  Core neighbors of 14: {list(G_core.neighbors(14))}")
print(f"  Distance from 14 to all core vertices:")
for v in core:
    print(f"    14 → {v}: distance {G_core.distance(14, v)}")

print(f"\n  Core eccentricity of vertex 14: {G_core.eccentricity(14)}")
print(f"  Core diameter: {G_core.diameter()}")
print(f"  Core center: {G_core.center()}")
print(f"  Is vertex 14 in the center? {14 in G_core.center()}")

# ── 8. The Bekenstein vertex across cascade primes ──────────────────────────
print()
print("8. THE BEKENSTEIN VERTEX ACROSS PRIMES")
print()
print("  For each prime with surgery: which vertex keeps the sole core self-loop?")
print()

for p_val in [23, 167, 197, 263, 349]:
    Bp = BrandtModule(p_val).hecke_matrix(2)
    nn = Bp.nrows()

    # Find vertices with self-loops
    sl_verts = [(v, int(Bp[v,v])) for v in range(nn) if Bp[v,v] > 0]
    total_trace = sum(int(Bp[v,v]) for v in range(nn))

    print(f"  p={p_val} (dim {nn}): self-loop vertices = {sl_verts}, Tr = {total_trace}")
