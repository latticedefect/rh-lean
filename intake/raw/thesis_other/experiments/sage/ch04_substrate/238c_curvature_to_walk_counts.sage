# =============================================================================
# Receipt 238c: Curvature multiplicities → walk counts (Newton identity bridge)
# =============================================================================
#
# §4.6.6 notes: "the curvature distribution (multiplicities at each κ value)
# is arithmetic content that reduces to the walk counts σ_k (Chapter 14)."
#
# This script verifies: can we express the curvature power sums
#   C_m = Σ_e κ(e)^m   (sum over edges)
# in terms of σ₁, σ₂, σ₃, ...?
#
# The point: if curvature multiplicities encode the same information as walk
# counts (via Newton identities), then the Ricci flow dynamics (which uses κ)
# is algebraically equivalent to the Lagrangian's Taylor coefficients (which
# use σ_k). The two descriptions — dynamic and kinematic — are related by a
# linear transformation.
# =============================================================================

from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()  # 15

print("=" * 80)
print("RECEIPT 238c: CURVATURE-TO-WALK-COUNT BRIDGE")
print("=" * 80)
print()

# ── Part 1: Compute Ollivier-Ricci curvatures ────────────────────────────────
print("Part 1: Ollivier-Ricci curvatures on B₂(167)")
print("-" * 60)
print()

# Build the graph
G = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G.add_edge(i, j)

edges_list = list(G.edges(labels=False))
print(f"  {len(edges_list)} undirected edges")

# Distance cache
dist_cache = {}
for i in range(n):
    for j in range(n):
        dist_cache[(i,j)] = G.distance(i,j) if i != j else 0

# Compute curvatures via LP
def ollivier_curvature(i, j):
    """Compute κ(i,j) via Wasserstein-1 optimal transport."""
    mu_i = [0.0] * n
    mu_j = [0.0] * n
    # Uniform random walk measure at i: 1/3 on each neighbor
    for k in range(n):
        if B[i,k] > 0 and k != i:
            mu_i[k] = float(B[i,k]) / 3.0
        elif k == i and B[i,i] > 0:
            mu_i[k] = float(B[i,i]) / 3.0
    for k in range(n):
        if B[j,k] > 0 and k != j:
            mu_j[k] = float(B[j,k]) / 3.0
        elif k == j and B[j,j] > 0:
            mu_j[k] = float(B[j,j]) / 3.0

    # Wasserstein-1 via LP
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b] * dist_cache[(a,b)]
                        for a in range(n) for b in range(n)))
    for a in range(n):
        p.add_constraint(sum(f[a,b] for b in range(n)) == mu_i[a])
    for b in range(n):
        p.add_constraint(sum(f[a,b] for a in range(n)) == mu_j[b])
    try:
        p.solve()
        W1 = p.get_objective_value()
        return 1.0 - W1 / dist_cache[(i,j)]
    except:
        return 0.0

# Compute all curvatures
kappas = {}
for (i, j) in edges_list:
    kappas[(i,j)] = ollivier_curvature(i, j)

# Display
kappa_values = sorted(set(round(k, 6) for k in kappas.values()))
print(f"  Curvature values: {kappa_values}")
print()

# Count multiplicities
from collections import Counter
kappa_rounded = Counter(round(k*3)/3 for k in kappas.values())
print("  Multiplicities:")
for k_val in sorted(kappa_rounded.keys()):
    print(f"    κ = {k_val:+.4f} ({k_val*3:+.0f}/3): {kappa_rounded[k_val]} edges")
print()

# ── Part 2: Curvature power sums C_m = Σ κ^m ─────────────────────────────────
print("Part 2: Curvature power sums C_m = Σ_e κ(e)^m")
print("-" * 60)
print()

kappa_list = [round(k*3)/3 for k in kappas.values()]  # exact thirds
print("  Using exact 1/3-quantized values:")
print()

# Compute power sums
C = {}
for m in range(0, 7):
    C[m] = sum(Rational(k)**m for k in [Rational(round(kv*3), 3) for kv in kappas.values()])
    print(f"  C_{m} = Σ κ^{m} = {C[m]} = {float(C[m]):.10f}")

print()

# ── Part 3: Walk counts σ_k ──────────────────────────────────────────────────
print("Part 3: Walk counts σ_k = Tr(B^k)")
print("-" * 60)
print()

sigma = {}
Bk = Matrix(ZZ, identity_matrix(n))
for k in range(1, 8):
    Bk = Bk * B
    sigma[k] = int(Bk.trace())
    print(f"  σ_{k} = {sigma[k]}")

print()

# ── Part 4: Looking for relations C_m = f(σ₁, σ₂, ...) ──────────────────────
print("Part 4: Searching for algebraic relations")
print("-" * 60)
print()

print("  C_0 = 19 = number of edges")
print(f"  C_1 = Σ κ = {C[1]} = total curvature")
print(f"  C_2 = Σ κ² = {C[2]}")
print()

# C_1 = total curvature. On a 3-regular graph:
# The total curvature relates to the number of triangles and short cycles.
# For Ollivier curvature on d-regular graphs:
#   κ(u,v) = (triangles through uv) / d + (4-cycles through uv) / (d(d-1)) - ...
# (Jost-Liu 2014)
#
# Number of triangles in B₂(167):
triangles = sum(1 for c in G.cliques_maximum() if len(c) == 3)
# Actually count properly:
tri_count = 0
for (i, j) in edges_list:
    common = set(G.neighbors(i)) & set(G.neighbors(j))
    tri_count += len(common)
tri_count //= 3  # each triangle counted 3 times

print(f"  Number of triangles in B₂(167): {tri_count}")
print(f"  For 3-regular graphs, each triangle contributes +1/3 to each of its edges' κ")
print()

# Check: total curvature vs triangles
# On a 3-regular graph: Σ κ = (2/3) × (number of triangles) + (correction from 4-cycles)
print(f"  (2/3) × triangles = {2*tri_count/3}")
print(f"  C_1 = {float(C[1]):.6f}")
print(f"  Difference = {float(C[1]) - 2*tri_count/3:.6f} (= contribution from squares/pentagons)")
print()

# ── Part 5: Curvature vs adjacency eigenvalues ────────────────────────────────
print("Part 5: Curvature moments vs eigenvalue moments")
print("-" * 60)
print()

# The eigenvalues of B
B_eigs = sorted([float(e) for e in B.change_ring(RDF).eigenvalues()], reverse=True)
print("  B₂(167) eigenvalues:")
for i, e in enumerate(B_eigs):
    print(f"    λ_{i} = {e:.10f}")
print()

# Eigenvalue power sums (= σ_k / n ... no, σ_k = Σ λ_i^k directly)
print("  Eigenvalue power sums e_m = Σ λ_i^m (= σ_m):")
for m in range(1, 5):
    e_m = sum(e**m for e in B_eigs)
    print(f"    e_{m} = {e_m:.10f} (vs σ_{m} = {sigma[m]})")
print()

# Can we express C_m in terms of e_m?
# C_m are sums over EDGES (19 terms), e_m are sums over VERTICES (15 terms)
# They live in different spaces. But via the Ihara/Hashimoto relation, the
# edge spectrum (Hashimoto eigenvalues) relates to vertex spectrum.
#
# The Hashimoto matrix has eigenvalues μ solving μ² - λμ + q = 0
# (where q=2 for 3-regular). So μ = (λ ± √(λ²-8))/2

print("  Hashimoto eigenvalues (μ² - λμ + 2 = 0):")
hash_eigs = []
for lam in B_eigs:
    disc = lam**2 - 8
    if disc >= 0:
        mu_plus = (lam + sqrt(RDF(disc))) / 2
        mu_minus = (lam - sqrt(RDF(disc))) / 2
        hash_eigs.extend([mu_plus, mu_minus])
        print(f"    λ={lam:.6f}: μ = {mu_plus:.6f}, {mu_minus:.6f} (real)")
    else:
        mu_re = lam / 2
        mu_im = sqrt(RDF(-disc)) / 2
        hash_eigs.extend([complex(mu_re, mu_im), complex(mu_re, -mu_im)])
        print(f"    λ={lam:.6f}: μ = {mu_re:.6f} ± {mu_im:.6f}i (|μ|={sqrt(RDF(mu_re**2 + mu_im**2)):.6f})")
print()

# Hashimoto power sums
print("  Hashimoto power sums H_m = Σ μ^m (30 terms, paired):")
for m in range(1, 5):
    H_m = sum(mu**m for mu in hash_eigs)
    if isinstance(H_m, complex):
        H_m = H_m.real  # imaginary parts should cancel
    print(f"    H_{m} = {float(H_m):.10f}")
print()

# The curvatures live on edges (= directed pairs / Hashimoto). The relationship
# between κ(e) at each edge and the Hashimoto spectrum might factor through the
# Newton identities of the Hashimoto characteristic polynomial.
print("  Relationship C_m ↔ H_m ↔ σ_m:")
print("  C_m lives on 19 edges (curvature moments)")
print("  H_m lives on 30 directed edges (Hashimoto moments)")
print("  σ_m lives on 15 vertices (adjacency moments)")
print()
print("  The bridge: the Ihara formula log ζ(u) = -Σ_k Tr(Hash^k)/k · u^k")
print("  relates Hash power sums to the Ihara zeta (= Γ_eff). The curvature")
print("  moments C_m encode how the flow uses this spectral information.")
print()

# ── Part 6: Direct ratios ─────────────────────────────────────────────────────
print("Part 6: Testing specific ratio hypotheses")
print("-" * 60)
print()

# Test: C_1 / (number of edges) = average curvature
avg_kappa = float(C[1]) / 19
print(f"  Average curvature <κ> = C_1/19 = {avg_kappa:.10f}")
print(f"  Framework test: <κ> × 3 = {3*avg_kappa:.10f} (integer? {abs(3*avg_kappa - round(3*avg_kappa)) < 0.01})")
print(f"  Framework test: <κ> × 19 = {19*avg_kappa:.10f} = C_1 = {float(C[1]):.10f}")
print()

# Test: C_2 (total curvature²) vs σ₁/something
print(f"  C_2 = {float(C[2]):.10f}")
print(f"  C_2 × 9 = {9*float(C[2]):.10f} (9C₂ = integer? testing 1/3 quantization)")
print(f"  C_2 × 9 = {9*C[2]} (exact)")
print(f"  σ₁/C_2 = {sigma[1]/float(C[2]):.10f}")
print(f"  σ₂/(19·C_2) = {sigma[2]/(19*float(C[2])):.10f}")
print()

# The total curvature C_1 and the number of positive/negative edges
n_pos = sum(1 for k in kappa_list if k > 0)
n_neg = sum(1 for k in kappa_list if k < 0)
n_zero = sum(1 for k in kappa_list if k == 0)
print(f"  Positive edges: {n_pos}")
print(f"  Negative edges: {n_neg}")
print(f"  Zero edges: {n_zero}")
print(f"  n_pos - n_neg = {n_pos - n_neg} = ?")
print(f"  n_neg - n_pos = {n_neg - n_pos} = S = 5? or b-n_c = 4? or...")
print()

print("=" * 80)
print("SUMMARY")
print("=" * 80)
print()
print("The curvature power sums C_m encode the flow's dynamics in a basis of")
print("moment statistics. The walk counts σ_k encode the Lagrangian's kinematics")
print("in a basis of closed-walk statistics. If these are related by a linear")
print("transformation (Newton identities of the Hashimoto matrix), then the")
print("dynamics (Ricci flow) and kinematics (SM Lagrangian) are DUAL descriptions")
print("of the same spectral information on B₂(167).")
