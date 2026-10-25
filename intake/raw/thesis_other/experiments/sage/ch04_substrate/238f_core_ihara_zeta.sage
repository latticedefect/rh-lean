# =============================================================================
# Receipt 238f: The Ihara zeta of the 12-core — the IR particle spectrum
# =============================================================================
#
# The Ihara zeta of the FULL B₂(167) is the SM effective action (ch10 §10.1.4):
#   ζ_Ihara(B₂(167), u) = (1-u²)^{−χ} / det(I - uA + qu²I)
# where A = adjacency, q = 2, χ = Euler characteristic of the graph.
#
# The poles of ζ_Ihara (equivalently, the zeros of det(I - uA + qu²I)) give
# the Hashimoto spectrum → which maps to the mass spectrum via ch7.
#
# QUESTION: what is the Ihara zeta of the 12-CORE? Its poles would be the
# "IR particle spectrum" — what masses survive after the Ricci flow integrates
# out the UV kinematic structure.
#
# If the core's Ihara spectrum differs from the full spectrum in a framework-
# meaningful way, that tells us which particles are "UV" (kinematic, shed by
# the flow) and which are "IR" (geometric, surviving in the cuboctahedron).
# =============================================================================

from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()  # 15

core = sorted([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14])
shed = sorted([0, 11, 12])

print("=" * 80)
print("RECEIPT 238f: THE IHARA ZETA OF THE 12-CORE")
print("=" * 80)
print()

# ── Part 1: The full B₂(167) Ihara zeta ─────────────────────────────────────
print("Part 1: Ihara zeta of full B₂(167)")
print("-" * 60)
print()

# Build the graph
G_full = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G_full.add_edge(i, j)

# Ihara formula: det(I - u*A + q*u²*I) where A is adjacency, q = valence - 1
# For a (q+1)-regular graph: ζ(u)⁻¹ = (1-u²)^{E-V} * det(I - u*A + q*u²*I)
# The interesting zeros come from det(I - u*A + q*u²*I) = 0
# i.e., the Hashimoto eigenvalues: solutions of u² - λu + q = 0 for each λ

q = 2  # regularity q+1 = 3
A_full = G_full.adjacency_matrix().change_ring(QQ)

# Note: A_full may differ from B (since B has self-loops and may not be symmetric)
# Use the symmetrized version for the Ihara zeta
print(f"  Full graph: {G_full.num_verts()} vertices, {G_full.num_edges()} edges")
print(f"  Regular: {G_full.is_regular()}")
if G_full.is_regular():
    print(f"  Degree: {G_full.degree()[0] if G_full.degree() else 'N/A'}")
print()

# Eigenvalues of the adjacency matrix
A_eigs_full = sorted([float(e) for e in A_full.change_ring(RDF).eigenvalues()], reverse=True)
print("  Adjacency eigenvalues of full graph:")
for i, e in enumerate(A_eigs_full):
    print(f"    λ_{i} = {e:.10f}")
print()

# Hashimoto roots for each eigenvalue: u = (λ ± √(λ²-4q)) / 2
print("  Hashimoto spectrum (roots of u² - λu + q = 0, q=2):")
phi = (1 + sqrt(RDF(5))) / 2
hash_full = []
for i, lam in enumerate(A_eigs_full):
    disc = lam**2 - 4*q
    if disc >= 0:
        u_plus = (lam + sqrt(RDF(disc))) / 2
        u_minus = (lam - sqrt(RDF(disc))) / 2
        hash_full.append((u_plus, 'real'))
        hash_full.append((u_minus, 'real'))
        print(f"    λ={lam:8.5f}: u = {u_plus:.8f}, {u_minus:.8f} (real, |u| = {abs(u_plus):.5f}, {abs(u_minus):.5f})")
    else:
        mod = sqrt(RDF(q))  # |u| = √q for Ramanujan eigenvalues
        arg = RDF(lam / (2*mod))
        hash_full.append((complex(lam/2, sqrt(RDF(-disc))/2), 'complex'))
        hash_full.append((complex(lam/2, -sqrt(RDF(-disc))/2), 'complex'))
        print(f"    λ={lam:8.5f}: |u| = √{q} = {mod:.5f}, arg = arccos({arg:.5f}) (on Ramanujan circle)")
print()

# ── Part 2: Build the 12-core as a standalone graph ──────────────────────────
print("Part 2: The 12-core graph")
print("-" * 60)
print()

# Build core graph from B₂(167) restricted to core vertices
G_core = Graph(12)
for i_idx, i in enumerate(core):
    for j_idx, j in enumerate(core):
        if i_idx < j_idx and (B[i,j] > 0 or B[j,i] > 0):
            G_core.add_edge(i_idx, j_idx)

print(f"  Core graph: {G_core.num_verts()} vertices, {G_core.num_edges()} edges")
print(f"  Connected: {G_core.is_connected()}")
print(f"  Regular: {G_core.is_regular()}")
print(f"  Degree sequence: {sorted(G_core.degree_sequence(), reverse=True)}")
print(f"  Triangles: {G_core.triangles_count()}")
print(f"  Diameter: {G_core.diameter() if G_core.is_connected() else 'N/A'}")
print(f"  Girth: {G_core.girth()}")
print()

# ── Part 3: Ihara zeta of the core ──────────────────────────────────────────
print("Part 3: Ihara zeta of the 12-core")
print("-" * 60)
print()

A_core = G_core.adjacency_matrix().change_ring(RDF)
A_core_eigs = sorted([float(e) for e in A_core.eigenvalues()], reverse=True)

print("  Adjacency eigenvalues of core graph:")
for i, e in enumerate(A_core_eigs):
    print(f"    λ_{i}^core = {e:.10f}")
print()

# For non-regular graphs, the Ihara formula is:
# ζ(u)⁻¹ = (1-u²)^{m-n} * det(I - u*A + u²*(D-I))
# where D = diagonal degree matrix, m = edges, n = vertices
# But for analysis, we look at det(I - u*A + u²*(D-I)) = 0

D_core = diagonal_matrix(RDF, [float(G_core.degree(v)) for v in range(12)])
I12 = identity_matrix(RDF, 12)

print("  Degree matrix diagonal: ", [int(G_core.degree(v)) for v in range(12)])
print()

# Compute the "Bass-Ihara" matrix polynomial det(I - u*A + u²*(D-I))
# This is a polynomial in u of degree 2n = 24
# Its roots are the Ihara poles

# For numerical roots, we use the Hashimoto matrix approach
# H = [[0, D-I], [-I, A]] (2n × 2n matrix)
# Then det(uI_{2n} - H) = det(u²I_n - u*A + (D-I))
# So eigenvalues of H are the Ihara roots.

H_core = block_matrix(RDF, [[zero_matrix(RDF, 12, 12), D_core - I12],
                              [-I12, A_core]], subdivide=False)

print("  Hashimoto matrix H_core (24×24) eigenvalues:")
H_core_eigs = sorted(H_core.eigenvalues(), key=lambda x: -abs(x))

# Separate real and complex
real_h = [float(e) for e in H_core_eigs if abs(e.imag()) < 1e-10]
complex_h = [(float(e.real()), float(e.imag())) for e in H_core_eigs if abs(e.imag()) >= 1e-10]

print(f"  Real Hashimoto eigenvalues ({len(real_h)}):")
for e in sorted(real_h, reverse=True):
    print(f"    μ = {e:.10f}")

print(f"\n  Complex Hashimoto eigenvalues ({len(complex_h)} = {len(complex_h)//2} conjugate pairs):")
seen = set()
for re, im in sorted(complex_h, key=lambda x: -abs(complex(*x))):
    key = (round(re, 6), abs(round(im, 6)))
    if key not in seen:
        seen.add(key)
        mod = sqrt(RDF(re**2 + im**2))
        print(f"    μ = {re:.8f} ± {abs(im):.8f}i  (|μ| = {mod:.8f})")

print()

# ── Part 4: Compare spectra — what's lost? ──────────────────────────────────
print("Part 4: Full spectrum vs core spectrum — what the flow removes")
print("-" * 60)
print()

print("  Full B₂(167) adjacency eigenvalues:")
print(f"    {[f'{e:.6f}' for e in A_eigs_full]}")
print()
print("  Core graph adjacency eigenvalues:")
print(f"    {[f'{e:.6f}' for e in A_core_eigs]}")
print()

# Key question: does the core still have the golden eigenvalue?
print("  Golden ratio check:")
print(f"    φ = {float(phi):.10f}")
print(f"    1/φ = {float(1/phi):.10f}")
print(f"    -φ = {float(-phi):.10f}")
print(f"    -1/φ = {float(-1/phi):.10f}")
print()
for i, e in enumerate(A_core_eigs):
    if abs(e - float(phi)) < 0.01:
        print(f"    *** Core has eigenvalue ≈ φ: λ_{i} = {e:.10f}")
    if abs(e + float(phi)) < 0.01:
        print(f"    *** Core has eigenvalue ≈ -φ: λ_{i} = {e:.10f}")
    if abs(e - float(1/phi)) < 0.01:
        print(f"    *** Core has eigenvalue ≈ 1/φ: λ_{i} = {e:.10f}")
    if abs(e + float(1/phi)) < 0.01:
        print(f"    *** Core has eigenvalue ≈ -1/φ: λ_{i} = {e:.10f}")

print()

# ── Part 5: The Perron eigenvalue of the core ─────────────────────────────────
print("Part 5: Perron eigenvalue (largest) of the core")
print("-" * 60)
print()
perron_core = max(A_core_eigs)
perron_full = max(A_eigs_full)
print(f"  Full graph Perron: {perron_full:.10f} (should be q+1 = 3)")
print(f"  Core graph Perron: {perron_core:.10f}")
print(f"  Ratio: {perron_core / perron_full:.10f}")
print(f"  Core Perron / q = {perron_core / 2:.10f}")
print(f"  Core Perron - 2 = {perron_core - 2:.10f}")
print()

# ── Part 6: Characteristic polynomial of the core adjacency ──────────────────
print("Part 6: Characteristic polynomial of core adjacency matrix")
print("-" * 60)
print()
A_core_ZZ = G_core.adjacency_matrix()
charpoly_core = A_core_ZZ.charpoly()
print(f"  χ_core(T) = {charpoly_core}")
print()

# Factor over QQ
R = QQ['T']
T_var = R.gen()
try:
    factors = charpoly_core.factor()
    print(f"  Factored: {factors}")
except:
    print(f"  (Could not factor over QQ)")
print()

# Check if T²+T-1 (the golden minimal polynomial) divides it
golden_poly = T_var**2 + T_var - 1
print(f"  Golden minimal polynomial T²+T-1:")
print(f"    divides χ_core? {charpoly_core % golden_poly == 0}")
print()

print("=" * 80)
print("SUMMARY")
print("=" * 80)
print()
print("The Ihara zeta of the 12-core gives the 'IR particle spectrum' — the")
print("mass content that survives after the Ricci flow integrates out the UV")
print("kinematic vertices {0, 11, 12}.")
print()
print("Key questions answered:")
print("  1. Does the core retain the golden eigenvalues (orbit-a)?")
print("     → If yes: chirality is geometric (IR), confirming the 100% weight result")
print("  2. What is the core's Perron eigenvalue?")
print("     → This sets the 'IR coupling' scale")
print("  3. Does T²+T-1 still divide the core's charpoly?")
print("     → If yes: the α derivation survives into the IR")
print("  4. How many Hashimoto poles does the core have?")
print("     → 24 = 2×12 poles vs 30 = 2×15 for the full graph")
print("     → 6 poles lost = 3 shed vertices × 2 (the UV particle content)")
