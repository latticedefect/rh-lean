# =============================================================================
# Receipt 236j: Gravity from the Ricci flow — the cascade surgery
# =============================================================================
#
# If gravity = Ricci flow compressing B_2(p) to the cuboctahedron,
# does the flow data at each cascade rung produce gravitational content?
#
# Run surgery on EVERY cascade prime and extract:
#   - Core size (does it always give Z_A-related?)
#   - Core determinant
#   - Core spectral gap vs full spectral gap (the compression ratio)
#   - The golden sector localization
#   - The shed-vertex count and trace
#
# Then: the ratio between cascade rungs = the RG flow between scales.
# =============================================================================

from sage.all import *

phi = (1 + sqrt(RDF(5))) / 2

def ollivier_curvature(W_mat, i, j, dist_cache):
    nn = W_mat.nrows()
    d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0:
        return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn))
    deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15:
        return 0.0
    mu_i = [float(W_mat[i,k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j,k]) / float(deg_j) for k in range(nn)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b] * dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn):
        p.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn):
        p.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        p.solve()
        return 1.0 - p.get_objective_value() / d_ij
    except Exception:
        return 0.0


def ricci_surgery(p_val, dt=0.05, max_steps=1500, recompute_every=50):
    """Run Ricci flow to surgery on B_2(p). Return the decomposition."""
    B = BrandtModule(p_val).hecke_matrix(2)
    nn = B.nrows()

    G = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if B[i,j] > 0 or B[j,i] > 0:
                G.add_edge(i, j)
    if not G.is_connected():
        return None

    edges_list = list(G.edges(labels=False))
    dist_cache = {}
    for i in range(nn):
        for j in range(nn):
            dist_cache[(i,j)] = G.distance(i,j) if i != j else 0

    W = Matrix(RDF, B)

    # Initial curvatures
    kappas = {}
    for (i,j) in edges_list:
        kappas[(i,j)] = ollivier_curvature(W, i, j, dist_cache)

    # Run flow
    for step in range(1, max_steps + 1):
        total_before = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        for (ii,jj), kap in kappas.items():
            factor = max(1e-10, 1.0 - dt * kap)
            W[ii,jj] *= factor
            W[jj,ii] *= factor
        total_after = sum(W[i,j] for (i,j) in edges_list if W[i,j] > 1e-30)
        if total_after > 1e-15:
            s = total_before / total_after
            for ii in range(nn):
                for jj in range(nn):
                    W[ii,jj] *= s

        if step % recompute_every == 0:
            new_kappas = {}
            for (i,j) in edges_list:
                if W[i,j] > 1e-15:
                    new_kappas[(i,j)] = ollivier_curvature(W, i, j, dist_cache)
            kappas = new_kappas

    # Identify dead edges (weight < threshold relative to max)
    max_w = max(W[i,j] for (i,j) in edges_list)
    threshold = max_w * 1e-6
    dead = [(i,j) for (i,j) in edges_list if W[i,j] < threshold]
    alive = [(i,j) for (i,j) in edges_list if W[i,j] >= threshold]

    # Surgery: remove dead edges
    G_cut = Graph(nn)
    for (i,j) in alive:
        G_cut.add_edge(i, j)

    components = G_cut.connected_components()
    # Sort by size descending
    components.sort(key=lambda c: -len(c))

    # Core = largest component
    core = sorted(components[0])
    shed = sorted([v for c in components[1:] for v in c])

    # Core submatrix of original B
    B_core = Matrix(ZZ, len(core), len(core))
    for i_idx, i in enumerate(core):
        for j_idx, j in enumerate(core):
            B_core[i_idx, j_idx] = B[i, j]

    core_det = B_core.det()
    core_trace = B_core.trace()

    # Spectral gaps
    # Full graph
    P_full = Matrix(RDF, B) / 3.0
    L_full = identity_matrix(RDF, nn) - P_full
    L_full_eigs = sorted([float(e.real()) for e in L_full.eigenvalues()])
    gap_full = L_full_eigs[1] if len(L_full_eigs) > 1 else 0

    # Core Laplacian
    core_row_sums = [sum(B_core[i,j] for j in range(len(core))) for i in range(len(core))]
    if all(s > 0 for s in core_row_sums):
        P_core = Matrix(RDF, len(core), len(core))
        for i in range(len(core)):
            for j in range(len(core)):
                P_core[i,j] = float(B_core[i,j]) / float(core_row_sums[i])
        L_core = identity_matrix(RDF, len(core)) - P_core
        L_core_eigs = sorted([float(e.real()) for e in L_core.eigenvalues()])
        gap_core = L_core_eigs[1] if len(L_core_eigs) > 1 else 0
    else:
        gap_core = 0

    # Core eigenvalues of B submatrix
    core_eigs = sorted([float(e.real()) for e in Matrix(RDF, B_core).eigenvalues()])

    # Golden sector check
    has_golden = any(abs(abs(e) - float(phi)) < 0.05 or
                     abs(abs(e) - float(1/phi)) < 0.05 for e in core_eigs)

    # Shed self-loop trace
    shed_trace = sum(B[v,v] for v in shed)

    # Full eigenvector golden localization
    B_full_eigs = Matrix(RDF, B).eigenvectors_right()
    golden_on_core = 0.0
    golden_count = 0
    for (ev, vecs, mult) in B_full_eigs:
        if abs(abs(ev) - float(phi)) < 0.05 or abs(abs(ev) - float(1/phi)) < 0.05:
            v = vecs[0]
            total_sq = sum(v[i]^2 for i in range(nn))
            core_sq = sum(v[i]^2 for i in core)
            golden_on_core += float(core_sq / total_sq)
            golden_count += 1
    if golden_count > 0:
        golden_on_core /= golden_count

    return {
        'p': p_val, 'dim': nn,
        'n_dead': len(dead), 'dead_edges': dead,
        'core_size': len(core), 'core_verts': core,
        'shed_size': len(shed), 'shed_verts': shed,
        'n_components': len(components),
        'core_det': core_det, 'core_trace': core_trace,
        'shed_trace': shed_trace,
        'gap_full': gap_full, 'gap_core': gap_core,
        'gap_ratio': gap_core / gap_full if gap_full > 0 else 0,
        'core_eigs': core_eigs,
        'has_golden': has_golden,
        'golden_on_core': golden_on_core,
    }


# ── Run across cascade + particle primes ─────────────────────────────────────
primes = [23, 67, 107, 167, 197, 263, 349]
role_map = {23:'seed', 67:'space', 107:'e-rung', 167:'VACUUM',
            197:'electron', 263:'muon', 349:'tau'}

print("=" * 80)
print("RECEIPT 236j: RICCI FLOW SURGERY ACROSS THE CASCADE")
print("=" * 80)
print()

results = {}
for p_val in primes:
    print(f"  p = {p_val} ({role_map[p_val]}, dim {BrandtModule(p_val).hecke_matrix(2).nrows()})...",
          end="", flush=True)
    r = ricci_surgery(p_val)
    if r:
        results[p_val] = r
        print(f"  {r['dim']} → {r['core_size']}+{r['shed_size']} "
              f"(det={r['core_det']}, gap ratio={r['gap_ratio']:.4f}, "
              f"golden={r['golden_on_core']:.2f})")

# ── Summary table ────────────────────────────────────────────────────────────
print()
print("=" * 80)
print("SURGERY DECOMPOSITION TABLE")
print("=" * 80)
print()
print(f"{'p':>5} {'role':>8} {'dim':>4} {'core':>4} {'shed':>4} "
      f"{'core det':>8} {'shed tr':>7} {'λ₁ full':>8} {'λ₁ core':>8} {'ratio':>6} "
      f"{'φ on core':>9}")
print("-" * 85)
for p_val in primes:
    if p_val not in results:
        continue
    r = results[p_val]
    print(f"{p_val:5d} {role_map[p_val]:>8} {r['dim']:4d} {r['core_size']:4d} {r['shed_size']:4d} "
          f"{int(r['core_det']):8d} {int(r['shed_trace']):7d} {float(r['gap_full']):8.5f} {float(r['gap_core']):8.5f} "
          f"{float(r['gap_ratio']):6.3f} {float(r['golden_on_core']):9.4f}")

# ── The core sizes: are they framework numbers? ─────────────────────────────
print()
print("=" * 80)
print("CORE SIZES ACROSS THE CASCADE")
print("=" * 80)
print()

for p_val in primes:
    if p_val not in results:
        continue
    r = results[p_val]
    dim = r['dim']
    core = r['core_size']
    shed = r['shed_size']
    tags = {1:'unit', 2:'q', 3:'n_c', 4:'σ₁', 5:'S', 6:'Z_B', 7:'b',
            8:'rank(E₈)', 9:'n_c²', 10:'T₄', 11:'β₀', 12:'Z_A', 13:'N₊',
            14:'dim G₂', 15:'H(167)'}
    core_tag = tags.get(core, '?')
    shed_tag = tags.get(shed, '?')
    print(f"  p={p_val:3d}: {dim} = {core} + {shed} = {core_tag} + {shed_tag}")
    print(f"    Core vertices: {r['core_verts']}")
    print(f"    Shed vertices: {r['shed_verts']}")
    print(f"    Core det: {r['core_det']}")
    print(f"    Shed self-loop trace: {r['shed_trace']}")
    print()

# ── The spectral gap ratio: the compression factor ──────────────────────────
print()
print("=" * 80)
print("SPECTRAL GAP RATIO: THE COMPRESSION FACTOR")
print("=" * 80)
print()
print("  λ₁(core) / λ₁(full) = how much faster the core mixes than the full graph")
print("  = the compression ratio = the 'gravitational amplification'")
print()

for p_val in primes:
    if p_val not in results:
        continue
    r = results[p_val]
    print(f"  p={p_val:3d}: λ₁(core)/λ₁(full) = {float(r['gap_ratio']):.6f}")

ratios = [results[p]['gap_ratio'] for p in primes if p in results and results[p]['gap_ratio'] > 0]
if ratios:
    print(f"\n  Mean ratio: {sum(ratios)/len(ratios):.6f}")
    print(f"  Compare: φ = {float(phi):.6f}")
    print(f"  Compare: 1/φ = {float(1/phi):.6f}")
    print(f"  Compare: √2 = {float(sqrt(RDF(2))):.6f}")

# ── Core determinants: the compression signature ────────────────────────────
print()
print("=" * 80)
print("CORE DETERMINANTS")
print("=" * 80)
print()
print("  Full B_2(167) det = -27 = -n_c³")
print("  Core det after surgery:")
for p_val in primes:
    if p_val not in results:
        continue
    r = results[p_val]
    d = r['core_det']
    # Factor
    if d != 0:
        fac = factor(abs(d)) if abs(d) > 1 else str(abs(d))
    else:
        fac = "0"
    print(f"  p={p_val:3d}: det(core) = {int(d)}, |det| = {int(abs(d))} = {fac}")

# ── The double copy: core gap squared? ───────────────────────────────────────
print()
print("=" * 80)
print("THE DOUBLE COPY: GAUGE → GRAVITY")
print("=" * 80)
print()
print("  Gauge coupling ∝ λ₁(full).  Gravity ∝ λ₁(full)² (double copy)?")
print("  Or: gravity ∝ λ₁(core)?  What's the relationship?")
print()

for p_val in [167]:
    if p_val not in results:
        continue
    r = results[p_val]
    g_full = r['gap_full']
    g_core = r['gap_core']
    gf = float(g_full)
    gc = float(g_core)
    print(f"  p={p_val}:")
    print(f"    λ₁(full) = {gf:.8f}")
    print(f"    λ₁(core) = {gc:.8f}")
    print(f"    λ₁(full)² = {gf**2:.8f}")
    print(f"    λ₁(core)/λ₁(full) = {gc/gf:.8f}")
    print(f"    λ₁(core)/λ₁(full)² = {gc/gf**2:.6f}")
    print()
    print(f"    In φ-depth:")
    print(f"      -log(λ₁(full))/log(φ) = {-float(log(RDF(g_full)))/float(log(phi)):.4f}")
    print(f"      -log(λ₁(core))/log(φ) = {-float(log(RDF(g_core)))/float(log(phi)):.4f}")
    print(f"      -log(λ₁(full)²)/log(φ) = {-2*float(log(RDF(g_full)))/float(log(phi)):.4f}")
    print(f"    Framework: gauge depth = n_e = 107, gravity depth = 2n_e = 214")
