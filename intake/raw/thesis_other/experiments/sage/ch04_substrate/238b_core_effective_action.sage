# =============================================================================
# Receipt 238b: The 12-core's own effective action
# =============================================================================
#
# The Ricci flow produces a 12-vertex core from B₂(167). This core is a graph
# in its own right. What are its spectral properties? Does it carry its own
# effective action whose saddle is a framework constant?
#
# Specifically:
#   1. Restrict B₂(167) to the 12×12 submatrix on core vertices
#   2. Compute its characteristic polynomial
#   3. Find its eigenvalues — do they include φ, −1/φ, framework constants?
#   4. Compute its Ihara zeta function (= the core's effective action)
#   5. Find the saddle of the core's Γ_eff — is it α_s or α_G related?
#   6. Compare the core's adjacency spectrum to Z_A = 12 coordination structures
# =============================================================================

from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()  # 15

# The 12-core vertices (from receipt 236i)
core = sorted([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14])
shed = sorted([0, 11, 12])

print("=" * 80)
print("RECEIPT 238b: THE 12-CORE'S OWN EFFECTIVE ACTION")
print("=" * 80)
print()

# ── Part 1: The core submatrix ────────────────────────────────────────────────
print("Part 1: Core submatrix B_core (12×12 restriction)")
print("-" * 60)
print()

# Extract the 12×12 submatrix
B_core = Matrix(ZZ, 12, 12)
for i_idx, i in enumerate(core):
    for j_idx, j in enumerate(core):
        B_core[i_idx, j_idx] = B[i, j]

print("B_core =")
for i in range(12):
    row = [int(B_core[i, j]) for j in range(12)]
    print(f"  {row}")
print()

# Basic properties
print(f"  Row sums: {[sum(int(B_core[i,j]) for j in range(12)) for i in range(12)]}")
print(f"  Trace: {int(B_core.trace())}")
print(f"  Determinant: {int(B_core.det())}")
print(f"  Rank: {B_core.rank()}")
print()

# Note: the core is NOT 3-regular anymore (edges to shed vertices are gone)
# The row sums tell us the effective degree of each core vertex
print("  Effective degrees (row sums within core):")
for i_idx, v in enumerate(core):
    full_row_sum = sum(int(B[v, j]) for j in range(n))
    core_row_sum = sum(int(B_core[i_idx, j]) for j in range(12))
    lost = full_row_sum - core_row_sum
    print(f"    v={v:2d}: full_deg={full_row_sum}, core_deg={core_row_sum}, lost={lost}")
print()

# ── Part 2: Characteristic polynomial and eigenvalues ─────────────────────────
print("Part 2: Spectral properties of B_core")
print("-" * 60)
print()

T = var('T')
charpoly = B_core.charpoly()
print(f"  Characteristic polynomial: {charpoly}")
print()

# Eigenvalues (numerical)
eigs = sorted(B_core.eigenvalues(), key=lambda x: -abs(x))
print("  Eigenvalues (algebraic over QQbar):")
eigs_numerical = [(complex(e).real, complex(e).imag) for e in B_core.change_ring(RDF).eigenvalues()]
eigs_numerical.sort(key=lambda x: -abs(x[0] + 1j*x[1]))
for i, (re, im) in enumerate(eigs_numerical):
    if abs(im) < 1e-10:
        print(f"    λ_{i} = {re:.10f}")
    else:
        print(f"    λ_{i} = {re:.10f} + {im:.10f}i")
print()

# Check for golden ratio
phi = (1 + sqrt(RDF(5))) / 2
print(f"  Golden ratio φ = {float(phi):.10f}")
print(f"  −1/φ = {float(-1/phi):.10f}")
print()
print("  Checking if φ or −1/φ appears as eigenvalue of B_core:")
for i, (re, im) in enumerate(eigs_numerical):
    if abs(im) < 1e-10:
        if abs(re - float(phi)) < 1e-6:
            print(f"    λ_{i} = {re:.10f} ≈ φ = {float(phi):.10f}  *** MATCH ***")
        if abs(re - float(-1/phi)) < 1e-6:
            print(f"    λ_{i} = {re:.10f} ≈ −1/φ = {float(-1/phi):.10f}  *** MATCH ***")
        if abs(re + float(phi)) < 1e-6:
            print(f"    λ_{i} = {re:.10f} ≈ −φ = {float(-phi):.10f}  *** MATCH ***")
        if abs(re - float(1/phi)) < 1e-6:
            print(f"    λ_{i} = {re:.10f} ≈ 1/φ = {float(1/phi):.10f}  *** MATCH ***")
print()

# ── Part 3: Walk counts on the core ──────────────────────────────────────────
print("Part 3: Walk counts on B_core (σ_k^core = Tr(B_core^k))")
print("-" * 60)
print()

B_core_powers = [Matrix(ZZ, identity_matrix(12))]
for k in range(1, 11):
    B_core_powers.append(B_core_powers[-1] * B_core)

print("  k | σ_k^core = Tr(B_core^k) | σ_k^full = Tr(B^k) | ratio")
print("  --|--------------------------|---------------------|------")
B_full_powers = [Matrix(ZZ, identity_matrix(n))]
for k in range(1, 11):
    B_full_powers.append(B_full_powers[-1] * B)

for k in range(1, 11):
    sigma_core = int(B_core_powers[k].trace())
    sigma_full = int(B_full_powers[k].trace())
    ratio = float(sigma_core) / float(sigma_full) if sigma_full != 0 else 0
    print(f"  {k} | {sigma_core:24d} | {sigma_full:19d} | {ratio:.6f}")
print()

# ── Part 4: The core's NB walk counts ────────────────────────────────────────
print("Part 4: Non-backtracking walks on the core graph")
print("-" * 60)
print()
print("  The core graph (as a simple graph, ignoring weights):")

# Build the core as a simple graph
G_core = Graph(12)
for i in range(12):
    for j in range(i+1, 12):
        if B_core[i, j] > 0 or B_core[j, i] > 0:
            G_core.add_edge(i, j)

print(f"  Vertices: {G_core.num_verts()}")
print(f"  Edges: {G_core.num_edges()}")
print(f"  Connected: {G_core.is_connected()}")
print(f"  Diameter: {G_core.diameter() if G_core.is_connected() else 'disconnected'}")
print(f"  Girth: {G_core.girth() if G_core.num_edges() > 0 else 'N/A'}")
print(f"  Degree sequence: {sorted(G_core.degree_sequence(), reverse=True)}")
print()

# ── Part 5: Resolvent / effective action at the core level ────────────────────
print("Part 5: Resolvent of B_core — searching for a saddle")
print("-" * 60)
print()

# The effective action would be Γ_core(z) = -z + log det(zI - B_core)
# Its saddle is where Γ'(z) = 0, i.e., -1 + Tr[(zI - B_core)⁻¹] = 0
# i.e., Tr[(zI - B_core)⁻¹] = 1

# Scan for the saddle numerically
print("  Scanning Tr[(zI - B_core)⁻¹] for z in [1, 200]:")
print()

B_core_RDF = B_core.change_ring(RDF)
saddle_found = None
prev_val = None

scan_points = [float(z) for z in range(2, 200)]
# Add finer scan near expected saddles
scan_points += [float(z)/10 for z in range(30, 200)]
scan_points = sorted(set(scan_points))

for z in scan_points:
    try:
        resolvent = (z * identity_matrix(RDF, 12) - B_core_RDF).inverse()
        tr_val = resolvent.trace()
        if prev_val is not None and prev_val > 1 and tr_val < 1:
            # Crossed the value 1 — the saddle is between prev_z and z
            if saddle_found is None:
                saddle_found = (prev_z + z) / 2.0
        prev_val = tr_val
        prev_z = z
    except Exception:
        prev_val = None
        prev_z = z

if saddle_found:
    print(f"  Found approximate saddle at z ≈ {saddle_found:.4f}")
    # Refine with bisection
    lo, hi = saddle_found - 1.0, saddle_found + 1.0
    for _ in range(60):
        mid = (lo + hi) / 2.0
        try:
            resolvent = (mid * identity_matrix(RDF, 12) - B_core_RDF).inverse()
            tr_val = resolvent.trace()
            if tr_val > 1:
                lo = mid
            else:
                hi = mid
        except:
            lo = mid
    saddle_refined = (lo + hi) / 2.0
    print(f"  Refined saddle at z* = {saddle_refined:.12f}")
    print()
    # Check framework connections
    print(f"  Framework connections:")
    print(f"    z* / α⁻¹ = {saddle_refined / 137.035999084:.10f}")
    print(f"    z* / σ₂ = {saddle_refined / 50.0:.10f}")
    print(f"    z* / Z_A = {saddle_refined / 12.0:.10f}")
    print(f"    z* / Z_A² = {saddle_refined / 144.0:.10f}")
    print(f"    z* − σ₁ = {saddle_refined - 4:.10f}")
    print(f"    z* / (n_c·b) = {saddle_refined / 21.0:.10f}")
    print(f"    √(z*) = {sqrt(RDF(saddle_refined)):.10f}")
    print(f"    α_s⁻² candidate (σ₂(T₃)=72): z*/72 = {saddle_refined/72:.10f}")
else:
    print("  No saddle found in scan range [2, 200]")
    print("  Printing Tr[(zI - B_core)⁻¹] at selected points:")
    for z in [3, 4, 5, 6, 8, 10, 12, 15, 20, 50, 100, 137]:
        try:
            resolvent = (float(z) * identity_matrix(RDF, 12) - B_core_RDF).inverse()
            print(f"    z={z:4d}: Tr = {resolvent.trace():.10f}")
        except:
            print(f"    z={z:4d}: singular")

print()
print("=" * 80)
print("SUMMARY")
print("=" * 80)
print()
print("The 12-core submatrix of B₂(167) is NOT 3-regular (it lost edges to shed")
print("vertices). Its spectrum and walk counts carry the 'IR' content of the")
print("framework. If its resolvent has a saddle at a framework constant, that's")
print("the strong-sector or gravitational coupling derived from the flow's output.")
