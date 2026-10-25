"""
EXPERIMENT 254: Correct Ricci flow surgery across framework primes
=================================================================
Uses the ACTUAL Ollivier-Ricci curvature (Wasserstein-1 optimal transport)
from script 236h, not the simplified triangle approximation.

Goal: Run the correct flow at each framework prime and compare surgery results.
What is 167-specific? Does det(core) = +21 = n_c·b only at 167?

Tom Blackburn, 2026-06-22
"""
import time
start = time.time()

from sage.all import *

print("="*72)
print("  EXPERIMENT 254: Correct Ricci Surgery Across Framework Primes")
print("="*72)

def ollivier_curvature_W1(W_mat, G_simple, dist_cache, i, j):
    """Full Ollivier-Ricci curvature via Wasserstein-1 optimal transport."""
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
    except:
        return 0.0

def run_correct_ricci_flow(B_mat, dt=0.05, max_steps=1500, recompute_every=50):
    """Run the correct normalized Ollivier-Ricci flow as in 236h."""
    n = B_mat.nrows()

    # Build simple graph and distance cache
    G_simple = Graph(n)
    for i in range(n):
        for j in range(i+1, n):
            if B_mat[i,j] > 0 or B_mat[j,i] > 0:
                G_simple.add_edge(i, j)

    edges_list = list(G_simple.edges(labels=False))
    if not edges_list:
        return None

    dist_cache = {}
    for i in range(n):
        for j in range(n):
            dist_cache[(i,j)] = G_simple.distance(i,j) if i != j else 0

    # Initialize weighted adjacency
    W = Matrix(RDF, B_mat)

    # Flow
    step = 0
    while step < max_steps:
        # Compute curvatures
        kappas = {}
        for (i,j) in edges_list:
            kappas[(i,j)] = ollivier_curvature_W1(W, G_simple, dist_cache, i, j)

        # Run sub-steps without recomputing curvature
        for sub in range(min(recompute_every, max_steps - step)):
            step += 1
            total_before = sum(W[i,j] for (i,j) in edges_list)

            for (i,j) in edges_list:
                k = kappas[(i,j)]
                dw = -k * W[i,j] * dt
                W[i,j] += dw
                W[j,i] += dw
                if W[i,j] < 0:
                    W[i,j] = 0
                    W[j,i] = 0

            # Normalize
            total_after = sum(W[i,j] for (i,j) in edges_list)
            if total_after > 1e-15:
                factor = total_before / total_after
                for (i,j) in edges_list:
                    W[i,j] *= factor
                    W[j,i] *= factor

    # Identify dead edges (weight < 1e-6)
    dead_edges = [(i,j) for (i,j) in edges_list if W[i,j] < 1e-6]

    # Surgery: cut dead edges, find components
    G_cut = Graph(G_simple)
    for (i,j) in dead_edges:
        if G_cut.has_edge(i,j):
            G_cut.delete_edge(i,j)

    components = G_cut.connected_components()
    components.sort(key=len, reverse=True)

    core_verts = sorted(components[0])
    shed_verts = sorted(set(range(n)) - set(core_verts))

    # Core submatrix
    core_mat = B_mat[core_verts, core_verts]
    core_det = core_mat.det()
    core_trace = sum(B_mat[v,v] for v in core_verts)
    shed_trace = sum(B_mat[v,v] for v in shed_verts)

    # Edge weight stats
    live_weights = [float(W[i,j]) for (i,j) in edges_list if W[i,j] > 1e-6]
    max_w = max(live_weights) if live_weights else 0
    min_w = min(live_weights) if live_weights else 0

    # Check golden eigenvalues in core
    if len(core_verts) > 1:
        core_eigs = sorted(Matrix(RDF, core_mat).eigenvalues())
        phi = (1 + sqrt(5)) / 2
        has_golden = any(abs(abs(e) - float(phi)) < 0.05 or abs(abs(e) - float(1/phi)) < 0.05
                        for e in core_eigs)
    else:
        has_golden = False

    return {
        'core': len(core_verts), 'shed': len(shed_verts),
        'core_det': int(core_det), 'core_trace': int(core_trace),
        'shed_trace': int(shed_trace),
        'dead_edges': dead_edges, 'n_dead': len(dead_edges),
        'comp_sizes': [len(c) for c in components],
        'has_golden': has_golden,
        'max_w': max_w, 'min_w': min_w
    }


# ═══════════════════════════════════════════════════════════════════
# Run at framework primes
# ═══════════════════════════════════════════════════════════════════

framework = {23: 'seed', 67: 'spacetime', 107: 'e-rung',
             167: 'VACUUM', 197: 'electron', 263: 'muon', 349: 'tau'}

print(f"\n{'─'*72}")
print("  Framework primes — full W₁ optimal-transport Ricci flow")
print(f"{'─'*72}")

for p in sorted(framework.keys()):
    t0 = time.time()
    BM = BrandtModule(p)
    B = BM.hecke_matrix(2)
    H_p = B.nrows()

    print(f"\n  p = {p} ({framework[p]}), H(p) = {H_p} ... ", end="", flush=True)

    result = run_correct_ricci_flow(B, dt=0.05, max_steps=1500, recompute_every=50)
    elapsed = time.time() - t0

    if result is None:
        print(f"SKIPPED")
        continue

    comp_str = '+'.join(str(c) for c in sorted(result['comp_sizes'], reverse=True))
    golden_str = "★ GOLDEN IN CORE" if result['has_golden'] else ""
    det_sign = "+" if result['core_det'] > 0 else ""

    print(f"done ({elapsed:.1f}s)")
    print(f"    Surgery: {H_p} → {comp_str}")
    print(f"    Core: {result['core']}, Shed: {result['shed']}")
    print(f"    Dead edges: {result['n_dead']} — {result['dead_edges']}")
    print(f"    det(core) = {det_sign}{result['core_det']}")
    print(f"    Tr(core) = {result['core_trace']}, Tr(shed) = {result['shed_trace']}")
    print(f"    {golden_str}")

# ═══════════════════════════════════════════════════════════════════
# Now scan a range of non-framework primes for comparison
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  Non-framework primes (selected) — comparison")
print(f"{'─'*72}")

comparison_primes = [41, 59, 71, 83, 97, 113, 131, 149, 163, 173, 181,
                     191, 199, 211, 227, 239, 251, 269, 277, 293, 311, 331]

print(f"\n{'p':>5} | {'H':>4} | {'decomp':>15} | {'det(core)':>10} | {'Tr_c':>4}+{'Tr_s':>4} | {'dead':>4} | {'golden':>7}")
print("-"*72)

for p in comparison_primes:
    try:
        t0 = time.time()
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        H_p = B.nrows()
        if H_p < 3:
            continue

        result = run_correct_ricci_flow(B, dt=0.05, max_steps=1000, recompute_every=50)
        if result is None:
            continue

        comp_str = '+'.join(str(c) for c in sorted(result['comp_sizes'], reverse=True))
        golden_str = "YES" if result['has_golden'] else "no"
        elapsed = time.time() - t0

        print(f"{p:5d} | {H_p:4d} | {comp_str:>15} | {result['core_det']:10d} | {result['core_trace']:4d}+{result['shed_trace']:4d} | {result['n_dead']:4d} | {golden_str:>7} ({elapsed:.1f}s)")
    except Exception as e:
        print(f"{p:5d} | ERROR: {e}")


# ═══════════════════════════════════════════════════════════════════
# Summary
# ═══════════════════════════════════════════════════════════════════

total_elapsed = time.time() - start
print(f"\n{'='*72}")
print(f"  Total elapsed: {total_elapsed:.1f}s")
print(f"{'='*72}")
