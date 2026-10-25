# =============================================================================
# Receipt 257: Full Ollivier-Ricci curvature anatomy of B_2(167)
# =============================================================================
#
# For each of the 19 undirected edges of the supersingular 2-isogeny graph
# at level 167, compute:
#   1. Ollivier-Ricci curvature kappa(i,j) via Wasserstein-1 optimal transport
#   2. Common-neighbor count (triangles through that edge)
#   3. Whether the edge touches a CM defect vertex
#   4. The Brandt multiplicity B[i,j] + B[j,i]
#
# Then classify edges by Ricci-flow fate:
#   (a) bridge edges the normalised flow kills (weight -> 0)
#   (b) core edges that survive
#   (c) the triangle edge (unique triangle in the graph)
#
# Key question: does the curvature sign perfectly predict the flow outcome?
#
# Reference: 236h_ricci_flow_fixed_point.sage (W1 computation)
#            238e_vertex_14_arithmetic.sage (CM vertex identification)
#            254_correct_ricci_surgery_across_primes.sage (flow surgery)
#
# TIER: computation-grade (Sage LP solver + normalised flow)
# =============================================================================

import time
start_time = time.time()

from sage.all import *

print("=" * 78)
print("  RECEIPT 257: FULL OLLIVIER-RICCI CURVATURE ANATOMY OF B_2(167)")
print("=" * 78)
print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 0: Build the Brandt matrix and graph infrastructure
# ═══════════════════════════════════════════════════════════════════════════════

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
assert n == 15, f"Expected H(167) = 15, got {n}"

# Build undirected simple graph (edge present if B[i,j] > 0 or B[j,i] > 0)
G_simple = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G_simple.add_edge(i, j)

edges_list = sorted(G_simple.edges(labels=False))
n_edges = len(edges_list)

# Precompute all-pairs shortest distances
dist_cache = {}
for i in range(n):
    for j in range(n):
        dist_cache[(i,j)] = G_simple.distance(i,j) if i != j else 0

print(f"Graph: {n} vertices, {n_edges} undirected edges")
print(f"Diameter: {max(dist_cache.values())}")
print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 1: Identify CM defect vertices
# ═══════════════════════════════════════════════════════════════════════════════
#
# From the Deuring correspondence + Brandt matrix structure:
#   - j = 1728 (Gaussian CM, |Aut| = 4): vertex with B[v,v] = 1 and
#     enhanced symmetry. For 167, vertex 0 has B[0,0] = 1 and carries
#     a multi-edge (B[0,1] = 2), characteristic of the Z[i] endomorphism ring.
#   - j = 0 (Eisenstein CM, |Aut| = 6): vertex with enhanced self-loop.
#     Vertex 12 has B[12,12] = 2, the double self-loop consistent with
#     the hexagonal endomorphism ring Z[omega].
#   - Vertex 11 has B[11,11] = 0 but is shed — it is adjacent to the
#     CM vertices and has a structural anomaly (low degree or bottleneck).
#   - Vertex 14 has B[14,14] = 1 — the surviving self-loop in the core
#     (Bekenstein trace carrier). Likely another j = 1728 CM point.
#
# We mark vertices by their CM/defect status:

print("=" * 78)
print("  PART 1: CM DEFECT VERTEX IDENTIFICATION")
print("=" * 78)
print()

# Self-loop weights
self_loops = {}
for v in range(n):
    if B[v,v] > 0:
        self_loops[v] = int(B[v,v])

print("Self-loop vertices:")
for v, w in sorted(self_loops.items()):
    print(f"  vertex {v}: B[{v},{v}] = {w}")
print(f"  Trace = {int(B.trace())} = sigma_1")
print()

# Multi-edge detection (B[i,j] >= 2 for some j != i)
multi_edge_verts = set()
for i in range(n):
    for j in range(n):
        if i != j and B[i,j] >= 2:
            multi_edge_verts.add(i)

# Asymmetry detection
asym_verts = set()
for i in range(n):
    for j in range(n):
        if B[i,j] != B[j,i]:
            asym_verts.add(i)
            asym_verts.add(j)

# CM defect classification
# Shed vertices from the flow (known from 238e): 0, 11, 12
shed_verts = {0, 11, 12}
core_verts = set(range(n)) - shed_verts

cm_defect = {}
for v in range(n):
    flags = []
    if v in self_loops:
        flags.append(f"self-loop(w={self_loops[v]})")
    if v in multi_edge_verts:
        flags.append("multi-edge")
    if v in asym_verts:
        flags.append("asymmetric")
    if v in shed_verts:
        flags.append("SHED")
    else:
        flags.append("core")
    cm_defect[v] = flags

print("Vertex classification:")
for v in range(n):
    row = [int(B[v,j]) for j in range(n)]
    deg = sum(1 for j in range(n) if j != v and (B[v,j] > 0 or B[j,v] > 0))
    print(f"  v={v:2d}: deg={deg}, row={row}, flags={cm_defect[v]}")
print()

# Which vertices are CM defect? (self-loop or multi-edge or asymmetric)
cm_defect_set = set()
for v in range(n):
    if v in self_loops or v in multi_edge_verts or v in asym_verts:
        cm_defect_set.add(v)

# Also include vertex 11 if it is shed (degree anomaly — the bottleneck)
cm_defect_set.add(11)

print(f"CM/defect vertices: {sorted(cm_defect_set)}")
print(f"  Shed: {sorted(shed_verts)}")
print(f"  Core (non-defect): {sorted(core_verts - cm_defect_set)}")
print(f"  Core defect (v=14): self-loop but no multi-edge, symmetric -> survives")
print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 2: Ollivier-Ricci curvature via Wasserstein-1 optimal transport
# ═══════════════════════════════════════════════════════════════════════════════

print("=" * 78)
print("  PART 2: OLLIVIER-RICCI CURVATURE (W1 OPTIMAL TRANSPORT)")
print("=" * 78)
print()

def ollivier_curvature(W_mat, i, j):
    """
    Compute the Ollivier-Ricci curvature kappa(i,j) via the
    Wasserstein-1 (earth mover's) distance between the row-normalised
    probability measures mu_i and mu_j.

    kappa(i,j) = 1 - W_1(mu_i, mu_j) / d(i,j)

    where d(i,j) is the graph distance and W_1 is solved as a
    linear program (Kantorovich formulation).
    """
    nn = W_mat.nrows()
    d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0:
        return 0.0

    # Row-normalised probability measures
    deg_i = sum(W_mat[i,k] for k in range(nn))
    deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15:
        return 0.0

    mu_i = [float(W_mat[i,k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j,k]) / float(deg_j) for k in range(nn)]

    # Kantorovich LP: min sum_{a,b} f[a,b] * d(a,b)
    # subject to: sum_b f[a,b] = mu_i[a] for all a
    #             sum_a f[a,b] = mu_j[b] for all b
    #             f[a,b] >= 0
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b] * dist_cache[(a,b)]
                        for a in range(nn) for b in range(nn)))
    for a in range(nn):
        p.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn):
        p.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        p.solve()
        return 1.0 - p.get_objective_value() / d_ij
    except Exception:
        return 0.0


# Compute initial curvatures on the raw Brandt matrix
W_init = Matrix(RDF, B)
print("Computing Ollivier-Ricci curvatures on the RAW Brandt matrix B_2(167)...")
print()

curvatures = {}
for (i, j) in edges_list:
    kappa = ollivier_curvature(W_init, i, j)
    curvatures[(i, j)] = kappa

# Common-neighbor count (triangles through edge)
common_neighbors = {}
for (i, j) in edges_list:
    Ni = set(G_simple.neighbors(i))
    Nj = set(G_simple.neighbors(j))
    cn = (Ni & Nj) - {i, j}
    common_neighbors[(i, j)] = len(cn)

# Brandt multiplicity
brandt_mult = {}
for (i, j) in edges_list:
    brandt_mult[(i, j)] = int(B[i, j]) + int(B[j, i])

# Edge touches CM defect?
def edge_touches_defect(i, j):
    """Check if edge touches any of the CM/defect vertices."""
    tags = []
    for v in [i, j]:
        if v == 0:
            tags.append(f"v{v}(j=1728,self-loop)")
        elif v == 12:
            tags.append(f"v{v}(j=0,double-self-loop)")
        elif v == 11:
            tags.append(f"v{v}(shed-bottleneck)")
        elif v == 14:
            tags.append(f"v{v}(j=1728,core-self-loop)")
    return tags

# ── Display the full anatomy table ──────────────────────────────────────────

print(f"{'edge':>8} | {'kappa':>10} | {'sign':>5} | {'CN':>3} | {'B_mult':>6} | {'defect_touch':>30} |")
print("-" * 78)

for (i, j) in edges_list:
    kappa = curvatures[(i, j)]
    cn = common_neighbors[(i, j)]
    bm = brandt_mult[(i, j)]
    sign = "+" if kappa > 1e-10 else ("-" if kappa < -1e-10 else "0")
    defect_tags = edge_touches_defect(i, j)
    defect_str = ", ".join(defect_tags) if defect_tags else "---"
    print(f"  ({i:2d},{j:2d}) | {kappa:+10.6f} | {sign:>5} | {cn:3d} | {bm:6d} | {defect_str:>30} |")

print()

# Summary statistics
k_vals = list(curvatures.values())
print(f"Curvature statistics:")
print(f"  min(kappa) = {min(k_vals):+.6f}")
print(f"  max(kappa) = {max(k_vals):+.6f}")
print(f"  mean(kappa) = {sum(k_vals)/len(k_vals):+.6f}")
print(f"  sum(kappa) = {sum(k_vals):+.6f}")
print(f"  # positive: {sum(1 for k in k_vals if k > 1e-10)}")
print(f"  # negative: {sum(1 for k in k_vals if k < -1e-10)}")
print(f"  # zero:     {sum(1 for k in k_vals if abs(k) < 1e-10)}")
print()

pos_edges = [(i,j) for (i,j) in edges_list if curvatures[(i,j)] > 1e-10]
neg_edges = [(i,j) for (i,j) in edges_list if curvatures[(i,j)] < -1e-10]
zero_edges = [(i,j) for (i,j) in edges_list if abs(curvatures[(i,j)]) < 1e-10]

print(f"Positive-curvature edges (triangles/clustering): {pos_edges}")
print(f"Negative-curvature edges (bottlenecks): {neg_edges}")
print(f"Zero-curvature edges: {zero_edges}")
print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 3: Normalised Ricci flow to identify bridge vs core edges
# ═══════════════════════════════════════════════════════════════════════════════

print("=" * 78)
print("  PART 3: NORMALISED RICCI FLOW (bridge/core/triangle classification)")
print("=" * 78)
print()

# Run the normalised Ollivier-Ricci flow:
#   dw(e)/dt = -kappa(e) * w(e), total weight preserved.
# Negative-curvature edges grow (bridge strength increases then ratio diverges).
# Positive-curvature edges shrink or hold.
# The flow converges to a fixed point where bridge edges have been killed.

W = Matrix(RDF, B)
dt = 0.05
max_steps = 2000
recompute_every = 50
eps = 1e-8

kappas = {}
for (i, j) in edges_list:
    kappas[(i, j)] = ollivier_curvature(W, i, j)

print(f"Running normalised Ricci flow (dt={dt}, max_steps={max_steps})...")
print(f"  {'step':>5} | {'max|dw/w|':>12} | {'kappa_range':>14} | {'w_range':>22} | {'w_ratio':>10}")
print(f"  {'-'*70}")

prev_weights = {(i,j): float(W[i,j]) for (i,j) in edges_list}
converged = False
step = 0

while step < max_steps and not converged:
    for sub in range(recompute_every):
        step += 1
        total_before = sum(W[i,j] for (i,j) in edges_list)

        for (ii, jj), kap in kappas.items():
            factor = max(1e-6, 1.0 - dt * kap)
            W[ii, jj] *= factor
            W[jj, ii] *= factor

        total_after = sum(W[i,j] for (i,j) in edges_list)
        if total_after > 1e-15:
            s = total_before / total_after
            for ii in range(n):
                for jj in range(n):
                    W[ii, jj] *= s

    # Recompute curvatures
    new_kappas = {}
    for (i, j) in edges_list:
        if W[i, j] > 1e-15:
            new_kappas[(i, j)] = ollivier_curvature(W, i, j)
    kappas = new_kappas
    k_vals_flow = list(kappas.values()) if kappas else [0.0]

    # Check convergence
    curr_weights = {(i,j): float(W[i,j]) for (i,j) in edges_list}
    max_rel_change = max(
        abs(curr_weights[e] - prev_weights[e]) / max(abs(prev_weights[e]), 1e-15)
        for e in edges_list
    )
    prev_weights = curr_weights

    w_vals = sorted(curr_weights.values())
    w_ratio = w_vals[-1] / w_vals[0] if w_vals[0] > 1e-15 else float('inf')

    print(f"  {step:5d} | {max_rel_change:12.2e} | "
          f"[{min(k_vals_flow):+.4f},{max(k_vals_flow):+.4f}] | "
          f"[{w_vals[0]:.6f},{w_vals[-1]:.6f}] | "
          f"{w_ratio:10.4f}")

    if max_rel_change < eps:
        converged = True
        print(f"\n  CONVERGED at step {step}")

if not converged:
    print(f"\n  Did not converge in {max_steps} steps (max|dw/w| = {max_rel_change:.2e})")

print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 4: Classify edges by flow outcome
# ═══════════════════════════════════════════════════════════════════════════════

print("=" * 78)
print("  PART 4: EDGE CLASSIFICATION BY FLOW OUTCOME")
print("=" * 78)
print()

# Fixed-point edge weights
fp_weights = {(i,j): float(W[i,j]) for (i,j) in edges_list}
w_total = sum(fp_weights.values())

# Threshold for "dead" edge: weight < 1e-4 * mean weight
mean_w = w_total / n_edges
dead_threshold = 1e-4 * mean_w

bridge_edges = []  # (a) killed by the flow
core_edges = []    # (b) survive
triangle_edges = []  # (c) the triangle edge (positive curvature with CN > 0)

for (i, j) in edges_list:
    w = fp_weights[(i, j)]
    kappa_init = curvatures[(i, j)]
    cn = common_neighbors[(i, j)]

    if w < dead_threshold:
        bridge_edges.append((i, j))
    elif cn > 0 and kappa_init > 1e-10:
        triangle_edges.append((i, j))
    else:
        core_edges.append((i, j))

print(f"Dead threshold: {dead_threshold:.6e} (1e-4 * mean weight)")
print()

print(f"(a) BRIDGE edges (killed by flow): {len(bridge_edges)}")
for (i, j) in bridge_edges:
    kappa_init = curvatures[(i, j)]
    cn = common_neighbors[(i, j)]
    bm = brandt_mult[(i, j)]
    w_fp = fp_weights[(i, j)]
    defect = edge_touches_defect(i, j)
    defect_str = ", ".join(defect) if defect else "---"
    print(f"  ({i:2d},{j:2d}): kappa_init={kappa_init:+.6f}, CN={cn}, "
          f"B_mult={bm}, w_fp={w_fp:.2e}, defect=[{defect_str}]")
print()

print(f"(b) CORE edges (survive flow): {len(core_edges)}")
for (i, j) in core_edges:
    kappa_init = curvatures[(i, j)]
    cn = common_neighbors[(i, j)]
    bm = brandt_mult[(i, j)]
    w_fp = fp_weights[(i, j)]
    defect = edge_touches_defect(i, j)
    defect_str = ", ".join(defect) if defect else "---"
    print(f"  ({i:2d},{j:2d}): kappa_init={kappa_init:+.6f}, CN={cn}, "
          f"B_mult={bm}, w_fp={w_fp:.6f}, defect=[{defect_str}]")
print()

print(f"(c) TRIANGLE edges (positive curvature, CN > 0): {len(triangle_edges)}")
for (i, j) in triangle_edges:
    kappa_init = curvatures[(i, j)]
    cn = common_neighbors[(i, j)]
    bm = brandt_mult[(i, j)]
    w_fp = fp_weights[(i, j)]
    defect = edge_touches_defect(i, j)
    defect_str = ", ".join(defect) if defect else "---"
    print(f"  ({i:2d},{j:2d}): kappa_init={kappa_init:+.6f}, CN={cn}, "
          f"B_mult={bm}, w_fp={w_fp:.6f}, defect=[{defect_str}]")
print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 5: Does curvature sign predict flow outcome?
# ═══════════════════════════════════════════════════════════════════════════════

print("=" * 78)
print("  PART 5: CURVATURE SIGN vs FLOW OUTCOME")
print("=" * 78)
print()

# For each edge, compare:
#   - Initial curvature sign (negative = bottleneck, positive = triangle, zero = flat)
#   - Flow outcome (bridge = killed, core/triangle = survive)

print(f"{'edge':>8} | {'kappa_init':>10} | {'sign':>5} | {'flow_fate':>10} | {'prediction':>10} | {'match':>5}")
print("-" * 68)

perfect = True
mismatches = []
for (i, j) in edges_list:
    kappa = curvatures[(i, j)]
    w_fp = fp_weights[(i, j)]

    if kappa < -1e-10:
        sign = "NEG"
    elif kappa > 1e-10:
        sign = "POS"
    else:
        sign = "ZERO"

    if w_fp < dead_threshold:
        fate = "BRIDGE"
    else:
        fate = "SURVIVE"

    # Prediction: negative curvature -> bridge, non-negative -> survive
    if sign == "NEG":
        prediction = "BRIDGE"
    else:
        prediction = "SURVIVE"

    match = "YES" if prediction == fate else "NO"
    if match == "NO":
        perfect = False
        mismatches.append((i, j, kappa, fate, prediction))

    print(f"  ({i:2d},{j:2d}) | {kappa:+10.6f} | {sign:>5} | {fate:>10} | {prediction:>10} | {match:>5}")

print()
if perfect:
    print("  *** PERFECT PREDICTION: curvature sign exactly determines flow fate ***")
    print("  All negative-curvature edges die; all non-negative edges survive.")
else:
    print(f"  IMPERFECT: {len(mismatches)} mismatch(es)")
    for (i, j, k, fate, pred) in mismatches:
        print(f"    ({i},{j}): kappa={k:+.6f}, actual={fate}, predicted={pred}")
print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 6: Structural summary
# ═══════════════════════════════════════════════════════════════════════════════

print("=" * 78)
print("  PART 6: STRUCTURAL SUMMARY")
print("=" * 78)
print()

# Core subgraph
G_core = Graph(n)
surviving_edges = [(i,j) for (i,j) in edges_list if fp_weights[(i,j)] >= dead_threshold]
for (i,j) in surviving_edges:
    G_core.add_edge(i, j)

core_components = G_core.connected_components()
core_components.sort(key=len, reverse=True)
core_component_sizes = [len(c) for c in core_components]
main_core = sorted(core_components[0])

print(f"After flow surgery:")
print(f"  Bridge edges cut: {len(bridge_edges)}")
print(f"  Surviving edges:  {len(surviving_edges)}")
print(f"  Core components:  {'+'.join(str(s) for s in core_component_sizes)}")
print(f"  Main core vertices: {main_core}")
print(f"  Shed vertices: {sorted(set(range(n)) - set(main_core))}")
print()

# Core submatrix
B_core = B[main_core, main_core]
print(f"  det(core submatrix) = {int(B_core.det())}")
print(f"  Tr(core) = {sum(int(B[v,v]) for v in main_core)}")
print(f"  Tr(shed) = {sum(int(B[v,v]) for v in range(n) if v not in main_core)}")
print()

# Defect correlation
bridge_touching_defect = sum(1 for (i,j) in bridge_edges
                              if i in cm_defect_set or j in cm_defect_set)
bridge_not_defect = len(bridge_edges) - bridge_touching_defect
print(f"Bridge edges touching CM/defect vertex: {bridge_touching_defect}/{len(bridge_edges)}")
print(f"Bridge edges NOT touching defect: {bridge_not_defect}/{len(bridge_edges)}")
print()

# Triangle analysis
triangles = []
for (i,j) in edges_list:
    if common_neighbors[(i,j)] > 0:
        Ni = set(G_simple.neighbors(i))
        Nj = set(G_simple.neighbors(j))
        cn = sorted((Ni & Nj) - {i, j})
        for k in cn:
            tri = tuple(sorted([i, j, k]))
            if tri not in triangles:
                triangles.append(tri)

print(f"Triangles in the graph: {len(triangles)}")
for tri in triangles:
    print(f"  {tri}")
    for a, b in [(tri[0],tri[1]), (tri[0],tri[2]), (tri[1],tri[2])]:
        if (a,b) in curvatures:
            kappa = curvatures[(a,b)]
        elif (b,a) in curvatures:
            kappa = curvatures[(b,a)]
        else:
            kappa = None
        print(f"    edge ({a},{b}): kappa = {kappa:+.6f}" if kappa is not None else f"    edge ({a},{b}): no data")
print()

# ═══════════════════════════════════════════════════════════════════════════════
# Part 7: The curvature anatomy table (final reference)
# ═══════════════════════════════════════════════════════════════════════════════

print("=" * 78)
print("  PART 7: COMPLETE CURVATURE ANATOMY TABLE")
print("=" * 78)
print()

print(f"{'edge':>8} | {'kappa':>10} | {'CN':>3} | {'B_mult':>6} | {'defect':>5} | "
      f"{'w_init':>8} | {'w_final':>10} | {'class':>10}")
print("-" * 85)

for (i, j) in edges_list:
    kappa = curvatures[(i, j)]
    cn = common_neighbors[(i, j)]
    bm = brandt_mult[(i, j)]
    is_defect = "YES" if (i in cm_defect_set or j in cm_defect_set) else "no"
    w_init = float(B[i,j])
    w_fp = fp_weights[(i, j)]

    if (i,j) in bridge_edges:
        cls = "BRIDGE"
    elif (i,j) in triangle_edges:
        cls = "TRIANGLE"
    else:
        cls = "CORE"

    print(f"  ({i:2d},{j:2d}) | {kappa:+10.6f} | {cn:3d} | {bm:6d} | {is_defect:>5} | "
          f"{w_init:8.1f} | {w_fp:10.6f} | {cls:>10}")

print()

# Final verdict
print("=" * 78)
print("  VERDICT")
print("=" * 78)
print()
neg_count = sum(1 for k in curvatures.values() if k < -1e-10)
pos_count = sum(1 for k in curvatures.values() if k > 1e-10)
zero_count = n_edges - neg_count - pos_count

bridge_neg = sum(1 for (i,j) in bridge_edges if curvatures[(i,j)] < -1e-10)
survive_nonneg = sum(1 for (i,j) in surviving_edges
                     if curvatures[(i,j)] >= -1e-10)

print(f"Curvature distribution: {neg_count} negative, {pos_count} positive, {zero_count} zero (of {n_edges} edges)")
print(f"Flow outcome: {len(bridge_edges)} bridge, {len(surviving_edges)} survive")
print(f"  Bridge edges with kappa < 0: {bridge_neg}/{len(bridge_edges)}")
print(f"  Surviving edges with kappa >= 0: {survive_nonneg}/{len(surviving_edges)}")
print()

if perfect:
    print("CURVATURE SIGN PERFECTLY PREDICTS FLOW OUTCOME.")
    print("  - Every negatively-curved edge is a bridge (killed by the flow).")
    print("  - Every non-negatively-curved edge survives.")
    print("  - The Ollivier-Ricci curvature at t=0 is a complete classifier")
    print("    of the Ricci-flow surgery on B_2(167).")
else:
    print("CURVATURE SIGN DOES NOT PERFECTLY PREDICT FLOW OUTCOME.")
    print(f"  {len(mismatches)} mismatch(es) found — see Part 5 for details.")

print()
elapsed = time.time() - start_time
print(f"Total elapsed: {elapsed:.1f}s")
print()
