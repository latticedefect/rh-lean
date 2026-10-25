"""
EXPERIMENT 252: Deep Ricci flow surgery — run until edges actually collapse
==========================================================================
Goal: Find the REAL surgery decomposition at each prime by running the
Ollivier-Ricci flow adaptively until bridge edges die, then cut.

Key question: Does p=167 uniquely decompose as 12+3 = Z_A + n_c?

Tom Blackburn, 2026-06-22
"""
import time
start = time.time()

print("="*72)
print("  EXPERIMENT 252: Deep Ricci Flow Surgery")
print("="*72)

RR = RealField(100)

def compute_ollivier_curvature(B_mat):
    """Compute Ollivier-Ricci curvature for each directed edge of a 3-regular multigraph."""
    n = B_mat.nrows()
    curvatures = {}

    for i in range(n):
        for j in range(n):
            if B_mat[i,j] > 0 and i != j:
                # Neighbors of i and j (with multiplicity from B)
                Ni = set(k for k in range(n) if B_mat[i,k] > 0 or (k == i and B_mat[i,i] > 0))
                Nj = set(k for k in range(n) if B_mat[j,k] > 0 or (k == j and B_mat[j,j] > 0))

                # Common neighbors (excluding i,j themselves for the triangle count)
                common = (Ni & Nj) - {i, j}
                triangles = len(common)

                # For 3-regular: κ(i,j) ≈ triangles/3 - 2/3
                kappa = triangles / 3 - 2/3
                curvatures[(i,j)] = kappa

    # Also handle self-loops
    for i in range(n):
        if B_mat[i,i] > 0:
            Ni = set(k for k in range(n) if B_mat[i,k] > 0) - {i}
            common_with_self = len(Ni)  # neighbors that form "triangles" via self-loop
            kappa = (common_with_self - 1) / 3 - 1/3
            curvatures[(i,i)] = kappa

    return curvatures

def deep_ricci_surgery(B_mat, dt=0.005, max_steps=5000, collapse_threshold=0.001):
    """Run Ricci flow until edges collapse, then perform surgery."""
    n = B_mat.nrows()
    curvatures = compute_ollivier_curvature(B_mat)

    if not curvatures:
        return {'core': n, 'shed': 0, 'core_det': B_mat.det(),
                'steps': 0, 'collapsed_edges': 0, 'components': [n]}

    # Undirected edges with weights
    edges = {}
    for (i,j), k in curvatures.items():
        key = (min(i,j), max(i,j)) if i != j else (i,i)
        if key not in edges:
            edges[key] = {'weight': 1.0, 'kappa': k}
        else:
            # Average curvature for directed edges
            edges[key]['kappa'] = (edges[key]['kappa'] + k) / 2

    total_weight = sum(e['weight'] for e in edges.values())
    initial_edges = len(edges)

    # Run flow
    collapsed = set()
    for step in range(max_steps):
        any_collapsed = False
        for key in list(edges.keys()):
            if key in collapsed:
                continue
            e = edges[key]
            # dw/dt = -kappa * w (positive curvature shrinks)
            e['weight'] *= (1 - dt * e['kappa'])
            if e['weight'] < collapse_threshold:
                collapsed.add(key)
                any_collapsed = True

        # Check if enough has collapsed to do surgery
        if len(collapsed) > 0 and step > 100:
            # Check connectivity without collapsed edges
            surviving = {k: v for k, v in edges.items() if k not in collapsed and k[0] != k[1]}
            adj = {i: set() for i in range(n)}
            for (i,j) in surviving:
                adj[i].add(j)
                adj[j].add(i)

            # Find components
            visited = set()
            components = []
            for node in range(n):
                if node not in visited:
                    comp = set()
                    stack = [node]
                    while stack:
                        x = stack.pop()
                        if x not in visited:
                            visited.add(x)
                            comp.add(x)
                            stack.extend(adj[x] - visited)
                    components.append(comp)

            if len(components) > 1:
                # Surgery happened!
                components.sort(key=len, reverse=True)
                core_verts = sorted(components[0])
                core_size = len(core_verts)
                shed_size = n - core_size

                # Core properties
                core_mat = B_mat[core_verts, core_verts]
                try:
                    core_det = core_mat.det()
                except:
                    core_det = "?"

                core_trace = sum(B_mat[v,v] for v in core_verts)
                shed_verts = sorted(set(range(n)) - set(core_verts))
                shed_trace = sum(B_mat[v,v] for v in shed_verts)

                comp_sizes = sorted([len(c) for c in components], reverse=True)

                return {
                    'core': core_size, 'shed': shed_size,
                    'core_det': core_det, 'core_trace': core_trace,
                    'shed_trace': shed_trace,
                    'steps': step, 'collapsed_edges': len(collapsed),
                    'components': comp_sizes,
                    'core_verts': core_verts, 'shed_verts': shed_verts
                }

    # No surgery happened even after max_steps
    return {
        'core': n, 'shed': 0, 'core_det': B_mat.det(),
        'core_trace': sum(B_mat[i,i] for i in range(n)),
        'shed_trace': 0,
        'steps': max_steps, 'collapsed_edges': len(collapsed),
        'components': [n]
    }


# ═══════════════════════════════════════════════════════════════════
# Run deep surgery at framework primes first
# ═══════════════════════════════════════════════════════════════════

framework_primes = [23, 67, 107, 167, 197, 263, 349]
framework_names = {23: 'seed', 67: 'spacetime', 107: 'e-rung',
                   167: 'VACUUM', 197: 'electron', 263: 'muon', 349: 'tau'}

print(f"\n{'─'*72}")
print("  FRAMEWORK PRIMES — deep surgery")
print(f"{'─'*72}")

fw_results = {}
for p in framework_primes:
    BM = BrandtModule(p)
    B = BM.hecke_matrix(2)
    H_p = B.nrows()

    result = deep_ricci_surgery(B, dt=0.005, max_steps=8000, collapse_threshold=0.0005)
    fw_results[p] = result
    result['H_p'] = H_p

    name = framework_names[p]
    comp_str = '+'.join(str(c) for c in result['components'])

    print(f"\n  p = {p} ({name}), H(p) = {H_p}")
    print(f"    Surgery: {H_p} → {comp_str}")
    print(f"    Core: {result['core']}, Shed: {result['shed']}")
    print(f"    Core det: {result['core_det']}")
    if 'core_trace' in result:
        print(f"    Core trace: {result['core_trace']}, Shed trace: {result['shed_trace']}")
    print(f"    Steps to surgery: {result['steps']}, Collapsed edges: {result['collapsed_edges']}")


# ═══════════════════════════════════════════════════════════════════
# Run across a wider range
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  ALL PRIMES 11-349 — deep surgery summary")
print(f"{'─'*72}")

print(f"\n{'p':>5} | {'H(p)':>5} | {'decomp':>20} | {'core':>5} | {'shed':>5} | {'det(core)':>10} | {'Tr_c':>4} {'Tr_s':>4} | {'steps':>6}")
print("-"*85)

all_results = []
for p in prime_range(11, 350):
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        H_p = B.nrows()
        if H_p < 2:
            continue

        result = deep_ricci_surgery(B, dt=0.005, max_steps=5000, collapse_threshold=0.001)
        result['p'] = p
        result['H_p'] = H_p

        comp_str = '+'.join(str(c) for c in result['components'])
        tag = f" ★ {framework_names[p]}" if p in framework_names else ""

        core_tr = result.get('core_trace', '?')
        shed_tr = result.get('shed_trace', '?')

        print(f"{p:5d} | {H_p:5d} | {comp_str:>20} | {result['core']:5d} | {result['shed']:5d} | {str(result['core_det']):>10} | {str(core_tr):>4} {str(shed_tr):>4} | {result['steps']:6d}{tag}")

        all_results.append(result)
    except Exception as e:
        pass


# ═══════════════════════════════════════════════════════════════════
# Analysis: what surgeries happened?
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'='*72}")
print("  SURGERY ANALYSIS")
print(f"{'='*72}")

surgeries = [r for r in all_results if r['shed'] > 0]
no_surgery = [r for r in all_results if r['shed'] == 0]

print(f"\n  Primes with surgery (shed > 0): {len(surgeries)}")
for r in surgeries:
    comp_str = '+'.join(str(c) for c in r['components'])
    tag = f" ★ {framework_names[r['p']]}" if r['p'] in framework_names else ""
    print(f"    p={r['p']:4d}: {r['H_p']} → {comp_str}, det(core)={r['core_det']}, Tr(core)={r.get('core_trace','?')}, Tr(shed)={r.get('shed_trace','?')}{tag}")

print(f"\n  Primes without surgery: {len(no_surgery)}")

# Check for 12+3 specifically
decomp_12_3 = [r for r in surgeries if r['core'] == 12 and r['shed'] == 3]
if decomp_12_3:
    print(f"\n  ★★★ Primes with the 12+3 = Z_A + n_c decomposition:")
    for r in decomp_12_3:
        print(f"    p = {r['p']}: {r['H_p']} → 12+3, det(core) = {r['core_det']}")
else:
    print(f"\n  No prime produced the 12+3 decomposition at this flow resolution.")
    print(f"  (May need longer flow / finer threshold for p=167)")

# Framework constant core determinants
fw_constants = {
    -27: '-n_c³ = det B₂(167)', -768: 'det A', 48: '|Φ(F₄)|',
    156: 'Z_A·N₊ = #E₁₉₇(F₁₆₇)', 57: 'n_c·m₆', -3: '-n_c',
    -6: '-Z_B', -24: '-2Z_A', 21: 'n_c·b', 12: 'Z_A',
    24: '2Z_A', -9: '-n_c²', 0: 'zero', 3: 'n_c',
    -12: '-Z_A', 9: 'n_c²', -21: '-n_c·b', 120: '|2I|'
}

print(f"\n  Framework-constant core determinants:")
for r in all_results:
    d = r['core_det']
    if isinstance(d, (int, Integer)) and d in fw_constants:
        tag = f" ★ {framework_names[r['p']]}" if r['p'] in framework_names else ""
        print(f"    p={r['p']:4d}: det(core) = {d:6d} = {fw_constants[d]}{tag}")

elapsed = time.time() - start
print(f"\n  Elapsed: {elapsed:.1f}s")
