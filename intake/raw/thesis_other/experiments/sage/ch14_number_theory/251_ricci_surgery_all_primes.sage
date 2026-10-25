"""
EXPERIMENT 251: Ricci flow surgery across ALL primes 11-397
============================================================
Goal: Tabulate what the Ricci flow does at every prime.
What is 167-specific vs generic?
Does the surgery core size follow a pattern?

Tom Blackburn, 2026-06-22
"""
import time
start = time.time()

print("="*72)
print("  EXPERIMENT 251: Ricci Flow Surgery Across All Primes")
print("="*72)

RR = RealField(100)

def ollivier_curvatures_3reg(B_mat):
    """Compute Ollivier-Ricci curvatures for a graph from its adjacency matrix."""
    n = B_mat.nrows()
    G = Graph(B_mat + B_mat.transpose(), format='weighted_adjacency_matrix')
    edges = G.edges(labels=False)
    curvatures = {}
    for u, v in edges:
        Nu = set(G.neighbors(u)) - {v}
        Nv = set(G.neighbors(v)) - {u}
        common = Nu & Nv
        kappa = len(common) / 3 - 2/3
        curvatures[(u,v)] = kappa
    return curvatures, G

def run_ricci_surgery(B_mat, dt=0.01, steps=500):
    """Run normalized Ollivier-Ricci flow and identify surgery decomposition."""
    n = B_mat.nrows()
    curvatures, G = ollivier_curvatures_3reg(B_mat)
    edges = list(curvatures.keys())

    if not edges:
        return n, 0, n, 0

    # Initialize edge weights
    weights = {e: 1.0 for e in edges}
    total_weight = sum(weights.values())

    # Run flow: dw/dt = -kappa * w (positive curvature edges shrink)
    for step in range(steps):
        new_weights = {}
        for e in edges:
            k = curvatures[e]
            new_weights[e] = weights[e] * (1 - dt * k)
        # Normalize to preserve total weight
        new_total = sum(new_weights.values())
        if new_total > 0:
            factor = total_weight / new_total
            for e in edges:
                new_weights[e] *= factor
        weights = new_weights

    # Surgery: cut edges below threshold (1% of mean weight)
    mean_w = sum(weights.values()) / len(weights) if weights else 1
    threshold = 0.01 * mean_w
    surviving_edges = [(u,v) for (u,v) in edges if weights[(u,v)] > threshold]

    # Find connected components of surviving graph
    from collections import defaultdict
    adj = defaultdict(set)
    for u, v in surviving_edges:
        adj[u].add(v)
        adj[v].add(u)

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
    core_size = len(components[0]) if components else 0
    shed_size = n - core_size

    # Core determinant
    core_verts = sorted(components[0])
    core_mat = B_mat[core_verts, core_verts]
    try:
        core_det = core_mat.det()
    except:
        core_det = "?"

    # Curvature distribution
    from collections import Counter
    kappa_counts = Counter()
    for e, k in curvatures.items():
        kappa_counts[round(float(k*3))/3] += 1

    pos_curv = sum(1 for k in curvatures.values() if k > 0.01)
    neg_curv = sum(1 for k in curvatures.values() if k < -0.01)
    zero_curv = sum(1 for k in curvatures.values() if abs(k) <= 0.01)

    return core_size, shed_size, core_det, (pos_curv, zero_curv, neg_curv)

# Run across all primes
framework_primes = {23: 'seed', 67: 'space', 107: 'e-rng', 167: 'VACUÜ',
                    197: 'e⁻', 263: 'μ', 349: 'τ'}

print(f"\n{'p':>5} | {'H(p)':>5} | {'p%12':>4} | {'core':>5} | {'shed':>5} | {'det(core)':>10} | {'κ>0':>4} {'κ=0':>4} {'κ<0':>4} | tag")
print("-"*85)

results = []
for p in prime_range(11, 400):
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        H_p = B.nrows()
        if H_p < 2:
            continue

        core_sz, shed_sz, core_det, (pos, zero, neg) = run_ricci_surgery(B)

        tag = framework_primes.get(p, '')
        marker = '★' if p in {167, 197, 263, 349} else ('●' if p in {23, 67, 107} else ' ')

        print(f"{p:5d} | {H_p:5d} | {p%12:4d} | {core_sz:5d} | {shed_sz:5d} | {str(core_det):>10} | {pos:4d} {zero:4d} {neg:4d} | {marker} {tag}")

        results.append({
            'p': p, 'H_p': H_p, 'mod12': p % 12,
            'core': core_sz, 'shed': shed_sz, 'core_det': core_det,
            'pos': pos, 'zero': zero, 'neg': neg
        })
    except Exception as e:
        pass

# Analysis
print(f"\n{'='*72}")
print("  SURGERY ANALYSIS")
print(f"{'='*72}")

# What fraction of vertices survive?
print(f"\n  Core/H(p) ratios:")
for r in results:
    ratio = r['core'] / r['H_p']
    tag = framework_primes.get(r['p'], '')
    if tag or ratio < 0.9:
        print(f"    p={r['p']:4d}: core/H = {r['core']}/{r['H_p']} = {ratio:.3f}  {tag}")

# How many primes have positive core determinant?
pos_det = [r for r in results if isinstance(r['core_det'], (int, Integer)) and r['core_det'] > 0]
print(f"\n  Primes with POSITIVE core determinant: {len(pos_det)}")
for r in pos_det:
    tag = framework_primes.get(r['p'], '')
    print(f"    p={r['p']}: det(core) = +{r['core_det']}  {tag}")

# Shed = q=2 pattern for particle primes?
particle_results = [r for r in results if r['p'] in {197, 263, 349}]
if particle_results:
    print(f"\n  Particle primes shed count:")
    for r in particle_results:
        tag = framework_primes.get(r['p'], '')
        print(f"    p={r['p']} ({tag}): shed = {r['shed']}")

# Core sizes that are framework constants
print(f"\n  Core sizes that are framework constants:")
fw_constants = {2: 'q', 3: 'n_c', 4: 'σ₁', 5: 'S', 6: 'Z_B', 7: 'b', 8: 'rank E₈',
                11: 'β₀', 12: 'Z_A', 13: 'N₊', 14: 'dim G₂', 15: 'H(167)',
                17: 'H(197)', 21: 'n_c·b', 23: 'H(263)', 27: 'n_c³', 29: 'H(349)'}
for r in results:
    if r['core'] in fw_constants:
        tag = framework_primes.get(r['p'], '')
        print(f"    p={r['p']:4d}: core = {r['core']:3d} = {fw_constants[r['core']]}  {tag}")

elapsed = time.time() - start
print(f"\n  Elapsed: {elapsed:.1f}s")
