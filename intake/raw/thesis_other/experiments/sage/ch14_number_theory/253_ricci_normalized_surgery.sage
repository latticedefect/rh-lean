"""
EXPERIMENT 253: Normalized Ricci flow — weight redistribution surgery
=====================================================================
The correct mechanism: on a graph with mixed curvature, the NORMALIZED
flow preserves total weight. Negatively-curved edges grow, draining
weight from less-negative edges. Surgery happens when the weight RATIO
between the most-negative and least-negative edges exceeds a threshold
— the bottleneck edges become the bridges, the bulk edges become the core.

The surgery criterion is the edge-weight RATIO, not absolute collapse.

Tom Blackburn, 2026-06-22
"""
import time
start = time.time()

print("="*72)
print("  EXPERIMENT 253: Normalized Ricci Flow — Ratio Surgery")
print("="*72)

RR = RealField(100)

def get_edge_curvatures(B_mat):
    """Get undirected edge list with Ollivier-Ricci curvatures."""
    n = B_mat.nrows()
    edges = {}

    for i in range(n):
        for j in range(i, n):
            w = B_mat[i,j] + B_mat[j,i] if i != j else B_mat[i,i]
            if w > 0:
                # Neighbor sets
                Ni = set(k for k in range(n) if (B_mat[i,k] + B_mat[k,i]) > 0 and k != i)
                Nj = set(k for k in range(n) if (B_mat[j,k] + B_mat[k,j]) > 0 and k != j)
                if i == j:
                    # Self-loop: curvature based on local clustering
                    kappa = (len(Ni) - 2) / 3
                else:
                    common = Ni & Nj - {i, j}
                    kappa = len(common) / 3 - 2/3
                edges[(i,j)] = {'weight': 1.0, 'kappa': float(kappa), 'brandt_weight': int(w)}

    return edges

def normalized_ricci_surgery(B_mat, dt=0.01, steps=2000, ratio_threshold=100.0):
    """Normalized Ricci flow: preserve total weight, surgery by weight ratio."""
    n = B_mat.nrows()
    edges = get_edge_curvatures(B_mat)

    if len(edges) < 2:
        return {'core': n, 'shed': 0, 'core_det': B_mat.det(),
                'ratio': 1.0, 'components': [n], 'edge_weights': {}}

    total_w = sum(e['weight'] for e in edges.values())

    for step in range(steps):
        # Update weights: dw/dt = -kappa * w
        for key, e in edges.items():
            e['weight'] *= (1 - dt * e['kappa'])

        # Normalize to preserve total weight
        current_total = sum(e['weight'] for e in edges.values())
        if current_total > 0:
            factor = total_w / current_total
            for e in edges.values():
                e['weight'] *= factor

    # Compute weight ratio (max/min among non-self-loop edges)
    non_self = {k: v for k, v in edges.items() if k[0] != k[1]}
    if non_self:
        weights = [e['weight'] for e in non_self.values()]
        max_w = max(weights)
        min_w = min(weights)
        ratio = max_w / min_w if min_w > 1e-15 else float('inf')
    else:
        ratio = 1.0

    # Surgery: identify bridge edges (weight < mean/ratio_threshold)
    mean_w = sum(e['weight'] for e in non_self.values()) / len(non_self) if non_self else 1
    bridge_threshold = mean_w / ratio_threshold

    bridge_edges = set()
    for key, e in non_self.items():
        if e['weight'] < bridge_threshold:
            bridge_edges.add(key)

    # Find components without bridge edges
    surviving = {k for k in non_self if k not in bridge_edges}
    adj = {i: set() for i in range(n)}
    for (i,j) in surviving:
        adj[i].add(j)
        adj[j].add(i)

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

    components.sort(key=len, reverse=True)
    core_verts = sorted(components[0])
    core_size = len(core_verts)
    shed_size = n - core_size
    shed_verts = sorted(set(range(n)) - set(core_verts))

    # Core properties
    core_mat = B_mat[core_verts, core_verts]
    core_det = core_mat.det()
    core_trace = sum(B_mat[v,v] for v in core_verts)
    shed_trace = sum(B_mat[v,v] for v in shed_verts)

    comp_sizes = sorted([len(c) for c in components], reverse=True)

    # Edge weight distribution
    curvature_weight_map = {}
    for key, e in non_self.items():
        k_round = round(e['kappa'] * 3) / 3
        if k_round not in curvature_weight_map:
            curvature_weight_map[k_round] = []
        curvature_weight_map[k_round].append(e['weight'])

    return {
        'core': core_size, 'shed': shed_size,
        'core_det': core_det, 'core_trace': int(core_trace),
        'shed_trace': int(shed_trace),
        'ratio': ratio, 'components': comp_sizes,
        'core_verts': core_verts, 'shed_verts': shed_verts,
        'n_bridges': len(bridge_edges),
        'curvature_weight_map': curvature_weight_map
    }


# ═══════════════════════════════════════════════════════════════════
# Run at framework primes with detailed output
# ═══════════════════════════════════════════════════════════════════

framework = {23: 'seed', 67: 'spacetime', 107: 'e-rung',
             167: 'VACUUM', 197: 'electron', 263: 'muon', 349: 'tau'}

print(f"\n{'─'*72}")
print("  FRAMEWORK PRIMES — normalized flow, ratio surgery")
print(f"{'─'*72}")

for p in sorted(framework.keys()):
    BM = BrandtModule(p)
    B = BM.hecke_matrix(2)
    H_p = B.nrows()

    # Try multiple ratio thresholds
    for thresh in [5.0, 10.0, 20.0, 50.0]:
        result = normalized_ricci_surgery(B, dt=0.01, steps=3000, ratio_threshold=thresh)

        if result['shed'] > 0 or thresh == 50.0:
            name = framework[p]
            comp_str = '+'.join(str(c) for c in result['components'])

            print(f"\n  p = {p} ({name}), H(p) = {H_p}, threshold = {thresh}")
            print(f"    Decomposition: {H_p} → {comp_str}")
            print(f"    Core: {result['core']}, Shed: {result['shed']}")
            print(f"    det(core) = {result['core_det']}")
            print(f"    Tr(core) = {result['core_trace']}, Tr(shed) = {result['shed_trace']}")
            print(f"    Weight ratio (max/min): {result['ratio']:.2f}")
            print(f"    Bridge edges cut: {result['n_bridges']}")

            # Weight distribution by curvature class
            if result['curvature_weight_map']:
                print(f"    Edge weights by curvature class:")
                for kval in sorted(result['curvature_weight_map'].keys()):
                    ws = result['curvature_weight_map'][kval]
                    mean_w = sum(ws) / len(ws)
                    print(f"      κ = {kval:+.4f}: {len(ws)} edges, mean weight = {mean_w:.4f}")

            if result['shed'] > 0:
                break


# ═══════════════════════════════════════════════════════════════════
# Scan ALL primes — find who sheds at threshold=10
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  ALL PRIMES 11-349 — ratio surgery at threshold = 10")
print(f"{'─'*72}")

print(f"\n{'p':>5} | {'H':>4} | {'core':>4}+{'shed':>4} | {'det(core)':>10} | {'Tr_c':>4}+{'Tr_s':>4} | {'ratio':>8} | {'bridges':>7}")
print("-"*72)

all_results = []
for p in prime_range(11, 350):
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        H_p = B.nrows()
        if H_p < 3:
            continue

        result = normalized_ricci_surgery(B, dt=0.01, steps=3000, ratio_threshold=10.0)
        result['p'] = p
        result['H_p'] = H_p

        tag = f" ★ {framework[p]}" if p in framework else ""
        shed_str = f"{result['shed']}" if result['shed'] > 0 else "0"

        print(f"{p:5d} | {H_p:4d} | {result['core']:4d}+{shed_str:>4} | {str(result['core_det']):>10} | {result['core_trace']:4d}+{result['shed_trace']:4d} | {result['ratio']:8.1f} | {result['n_bridges']:7d}{tag}")

        all_results.append(result)
    except:
        pass


# ═══════════════════════════════════════════════════════════════════
# Analysis
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'='*72}")
print("  RESULTS")
print(f"{'='*72}")

surgeries = [r for r in all_results if r['shed'] > 0]
print(f"\n  Primes with nontrivial surgery: {len(surgeries)}/{len(all_results)}")
for r in surgeries:
    comp_str = '+'.join(str(c) for c in r['components'])
    tag = f" ★ {framework[r['p']]}" if r['p'] in framework else ""
    print(f"    p={r['p']:4d}: {r['H_p']} → {comp_str}, det(core)={r['core_det']}, Tr(core)={r['core_trace']}, Tr(shed)={r['shed_trace']}{tag}")

# Weight ratio statistics
ratios = [r['ratio'] for r in all_results]
print(f"\n  Weight ratio (max/min edge weight after flow):")
print(f"    Mean:   {sum(ratios)/len(ratios):.1f}")
print(f"    Median: {sorted(ratios)[len(ratios)//2]:.1f}")
print(f"    Max:    {max(ratios):.1f} at p={all_results[[r['ratio'] for r in all_results].index(max(ratios))]['p']}")

# The 12+3 question
decomp_12_3 = [r for r in surgeries if r['core'] == 12 and r['shed'] == 3]
if decomp_12_3:
    print(f"\n  ★★★ THE 12+3 DECOMPOSITION:")
    for r in decomp_12_3:
        tag = f" ★ {framework[r['p']]}" if r['p'] in framework else ""
        print(f"    p={r['p']}: det(core)={r['core_det']}, Tr(core)={r['core_trace']}, Tr(shed)={r['shed_trace']}{tag}")

elapsed = time.time() - start
print(f"\n  Elapsed: {elapsed:.1f}s")
