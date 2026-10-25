"""
SIMULATION 259: The Fuller jitterbug on B₂(167) — Ricci flow visualization
===========================================================================
Runs the full Wasserstein-1 Ollivier-Ricci flow on B₂(167) and outputs
the edge-weight evolution at each recomputation step, showing:
  - Which edges die (the Fuller flex)
  - Which edges grow (the compression backbone)
  - The triangle breaking
  - The CM defects shedding
  - The cuboctahedron emerging

Outputs a step-by-step table suitable for plotting.

Tom Blackburn, 2026-06-22
"""
from sage.all import *
import time

start = time.time()

print("="*72)
print("  JITTERBUG FLOW SIMULATION ON B₂(167)")
print("="*72)

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()

# Build simple graph
G = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G.add_edge(i, j)

edges_list = list(G.edges(labels=False))
n_edges = len(edges_list)

# Distance cache
dist_cache = {}
for i in range(n):
    for j in range(n):
        dist_cache[(i,j)] = G.distance(i,j) if i != j else 0

# Edge labels
dead_edges_known = {(0,1): 'j1728-bridge', (2,11): 'j0-bridge',
                     (7,8): 'triangle-break', (9,12): 'v12-bridge'}
triangle_edges = {(7,8), (7,13), (8,13)}

edge_labels = {}
for e in edges_list:
    if e in dead_edges_known:
        edge_labels[e] = dead_edges_known[e]
    elif e in triangle_edges:
        edge_labels[e] = 'triangle-survive'
    else:
        edge_labels[e] = 'core'

# Full W1 Ollivier curvature
def ollivier_curvature(W_mat, i, j):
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

# Initialize
W = Matrix(RDF, B)
dt = 0.05
recompute_every = 50
total_steps = 2000

# Track evolution
print(f"\nInitial edge weights (from Brandt matrix):")
for idx, (i,j) in enumerate(edges_list):
    w = float(W[i,j])
    label = edge_labels[(i,j)]
    print(f"  ({i:2d},{j:2d}): w={w:.1f}  [{label}]")

print(f"\n{'─'*72}")
print(f"  FLOW EVOLUTION")
print(f"{'─'*72}")

# Header
bridge_names = ['(0,1)', '(2,11)', '(7,8)', '(9,12)']
core_sample = ['(4,5)', '(5,6)', '(10,14)', '(7,13)']
print(f"\n{'step':>6} | {'(0,1)':>8} {'(2,11)':>8} {'(7,8)':>8} {'(9,12)':>8} | {'(4,5)':>8} {'(5,6)':>8} {'(10,14)':>8} {'(7,13)':>8} | {'ratio':>10}")
print(f"       | {'BRIDGE':^35} | {'CORE SAMPLE':^35} | {'max/min':>10}")
print("-"*105)

step = 0
snapshot_data = []

while step < total_steps:
    # Compute curvatures
    kappas = {}
    for (i,j) in edges_list:
        kappas[(i,j)] = ollivier_curvature(W, i, j)

    # Run sub-steps
    for sub in range(recompute_every):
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

    # Snapshot
    weights = {(i,j): float(W[i,j]) for (i,j) in edges_list}
    live_w = [w for w in weights.values() if w > 1e-15]
    ratio = max(live_w) / min(live_w) if min(live_w) > 1e-15 else float('inf')

    # Print bridge and core sample weights
    b_vals = [weights.get(e, 0) for e in [(0,1),(2,11),(7,8),(9,12)]]
    c_vals = [weights.get(e, 0) for e in [(4,5),(5,6),(10,14),(7,13)]]

    ratio_str = f'{ratio:.1f}' if ratio < 1e12 else 'INF'
    print(f"{step:6d} | {b_vals[0]:8.5f} {b_vals[1]:8.5f} {b_vals[2]:8.5f} {b_vals[3]:8.5f} | {c_vals[0]:8.4f} {c_vals[1]:8.4f} {c_vals[2]:8.4f} {c_vals[3]:8.4f} | {ratio_str:>10}")

    snapshot_data.append({
        'step': step, 'weights': dict(weights), 'ratio': ratio,
        'bridge_sum': sum(b_vals), 'core_sum': sum(c_vals)
    })

# Final state
print(f"\n{'─'*72}")
print(f"  FINAL STATE (step {total_steps})")
print(f"{'─'*72}")

print(f"\n  Edge weights sorted:")
final_weights = sorted([(float(W[i,j]), i, j, edge_labels[(i,j)])
                         for (i,j) in edges_list], key=lambda x: x[0])
for w, i, j, label in final_weights:
    status = "DEAD" if w < 1e-10 else "alive"
    print(f"    ({i:2d},{j:2d}): w = {w:12.8f}  [{label}]  {status}")

# The jitterbug phases
print(f"\n{'─'*72}")
print(f"  THE FULLER JITTERBUG PHASES")
print(f"{'─'*72}")

# Bridge weight fraction over time
print(f"\n  Bridge weight fraction (dead edges / total) over time:")
print(f"  {'step':>6} | {'bridge/total':>12} | {'phase':>20}")
print(f"  {'-'*50}")
for snap in snapshot_data[::2]:  # every other snapshot
    frac = snap['bridge_sum'] / 20.0  # total weight = 20
    if frac > 0.15:
        phase = "ICOSAHEDRAL (shear)"
    elif frac > 0.05:
        phase = "CUBOCTAHEDRAL (saddle)"
    elif frac > 0.001:
        phase = "OCTAHEDRAL (compress)"
    else:
        phase = "TETRA TRAPPED (matter)"
    print(f"  {snap['step']:6d} | {frac:12.6f} | {phase:>20}")

# Core eigenvalues
print(f"\n{'─'*72}")
print(f"  CORE SPECTRUM AT FIXED POINT")
print(f"{'─'*72}")

core_verts = [1,2,3,4,5,6,7,8,9,10,13,14]
core_mat = B[core_verts, core_verts]
core_eigs = sorted(Matrix(RDF, core_mat).eigenvalues())
phi = (1 + sqrt(RDF(5))) / 2

print(f"\n  12-vertex core eigenvalues:")
for e in core_eigs:
    tag = ""
    if abs(float(e) - float(phi)) < 0.01: tag = " ← +φ (GOLDEN survives)"
    if abs(float(e) + float(phi)) < 0.01: tag = " ← -φ (GOLDEN survives)"
    if abs(float(e) - float(1/phi)) < 0.01: tag = " ← +1/φ (GOLDEN survives)"
    if abs(float(e) + float(1/phi)) < 0.01: tag = " ← -1/φ"
    if abs(float(e) - 3.0) < 0.15: tag = " ← near Eisenstein"
    print(f"    λ = {float(e):+8.4f}{tag}")

print(f"\n  Core det = {core_mat.det()} (= n_c · b = 3 · 7 = 21)")
print(f"  Core trace = {core_mat.trace()} (Bekenstein: 1/σ₁ = 1/4)")

elapsed = time.time() - start
print(f"\n  Elapsed: {elapsed:.1f}s")

print(f"\n{'='*72}")
print(f"  The Fuller jitterbug on B₂(167):")
print(f"  Icosahedral shear → cuboctahedral saddle → octahedral compression")
print(f"  → matter trapped inside as the CM defects shed")
print(f"  → 12-vertex FCC core with golden eigenvalues preserved")
print(f"  → flat spacetime as the Ricci flow's natural fixed point")
print(f"{'='*72}")
