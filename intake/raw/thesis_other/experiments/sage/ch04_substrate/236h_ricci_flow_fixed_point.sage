# =============================================================================
# Receipt 236h: The IR fixed point of Ricci flow on B_2(167)
# =============================================================================
#
# The monotonicity is generic (graph theorem). What's OURS is what the
# flow converges TO. Run the normalised Ricci flow to convergence and
# extract the fixed-point geometry:
#   - The fixed-point edge weights
#   - The fixed-point curvature distribution
#   - The fixed-point entropy (W, Nash, spectral)
#   - The eigenvalues of the fixed-point weight matrix
#
# Does the fixed point carry the golden sector or the thermal depth?
# =============================================================================

from sage.all import *

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
phi = (1 + sqrt(RDF(5))) / 2

# ── Build graph infrastructure ───────────────────────────────────────────────
G_simple = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G_simple.add_edge(i, j)

edges_list = list(G_simple.edges(labels=False))
n_edges = len(edges_list)

dist_cache = {}
for i in range(n):
    for j in range(n):
        dist_cache[(i,j)] = G_simple.distance(i,j) if i != j else 0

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
    except Exception:
        return 0.0

print("=" * 70)
print("RECEIPT 236h: IR FIXED POINT OF RICCI FLOW ON B_2(167)")
print("=" * 70)
print()

# ── The flow ─────────────────────────────────────────────────────────────────
# Normalised Ollivier-Ricci flow:
#   dw(e)/dt = -κ(e)·w(e), total weight preserved.
# Run to convergence: stop when max|Δw/w| < ε per step.

W = Matrix(RDF, B)  # start from Hecke matrix
dt = 0.05
max_steps = 2000
eps = 1e-8

# Initial curvatures
kappas = {}
for (i,j) in edges_list:
    kappas[(i,j)] = ollivier_curvature(W, i, j)

print(f"Initial state:")
k_vals = list(kappas.values())
print(f"  κ range: [{min(k_vals):.6f}, {max(k_vals):.6f}]")
print(f"  Edge weights: {sorted([float(W[i,j]) for (i,j) in edges_list])}")
print()

recompute_every = 50
converged = False
step = 0
prev_weights = {(i,j): float(W[i,j]) for (i,j) in edges_list}

print(f"Running flow (dt={dt}, recompute κ every {recompute_every} steps)...")
print(f"  {'step':>5} {'max|Δw/w|':>12} {'κ_range':>10} {'w_range':>16} {'w_ratio':>8}")
print(f"  {'-'*60}")

while step < max_steps and not converged:
    for sub in range(recompute_every):
        step += 1
        total_before = sum(W[i,j] for (i,j) in edges_list)

        for (ii,jj), kap in kappas.items():
            factor = max(1e-6, 1.0 - dt * kap)
            W[ii,jj] *= factor
            W[jj,ii] *= factor

        total_after = sum(W[i,j] for (i,j) in edges_list)
        if total_after > 1e-15:
            s = total_before / total_after
            for ii in range(n):
                for jj in range(n):
                    W[ii,jj] *= s

    # Recompute curvatures
    new_kappas = {}
    for (i,j) in edges_list:
        if W[i,j] > 1e-15:
            new_kappas[(i,j)] = ollivier_curvature(W, i, j)
    kappas = new_kappas
    k_vals = list(kappas.values())

    # Check convergence
    curr_weights = {(i,j): float(W[i,j]) for (i,j) in edges_list}
    max_rel_change = max(abs(curr_weights[e] - prev_weights[e]) / max(abs(prev_weights[e]), 1e-15)
                         for e in edges_list)
    prev_weights = curr_weights

    w_vals = sorted(curr_weights.values())
    w_ratio = w_vals[-1] / w_vals[0] if w_vals[0] > 1e-15 else float('inf')

    print(f"  {step:5d} {max_rel_change:12.2e} "
          f"{max(k_vals)-min(k_vals):10.6f} "
          f"[{w_vals[0]:.4f},{w_vals[-1]:.4f}] "
          f"{w_ratio:8.4f}")

    if max_rel_change < eps:
        converged = True
        print(f"\n  ✓ CONVERGED at step {step}")

if not converged:
    print(f"\n  Did not converge in {max_steps} steps (max|Δw/w| = {max_rel_change:.2e})")

# ── Extract fixed-point geometry ─────────────────────────────────────────────
print()
print("=" * 70)
print("FIXED-POINT GEOMETRY")
print("=" * 70)
print()

# Fixed-point edge weights
fp_weights = {}
for (i,j) in edges_list:
    fp_weights[(i,j)] = float(W[i,j])

w_sorted = sorted(fp_weights.values())
total_w = sum(w_sorted)
print(f"Edge weights at fixed point ({len(w_sorted)} edges):")
for (i,j) in sorted(edges_list):
    print(f"  ({i:2d},{j:2d}): w = {fp_weights[(i,j)]:.8f}")

print(f"\n  Total weight: {total_w:.8f}")
print(f"  Min: {w_sorted[0]:.8f}")
print(f"  Max: {w_sorted[-1]:.8f}")
print(f"  Ratio max/min: {w_sorted[-1]/w_sorted[0]:.8f}")

# Normalised weights (fractions of total)
print(f"\n  Normalised weights (w/Σw):")
for (i,j) in sorted(edges_list):
    print(f"    ({i:2d},{j:2d}): {fp_weights[(i,j)]/total_w:.8f}")

# Fixed-point curvatures
print(f"\n  Fixed-point curvatures:")
fp_curvs = {}
for (i,j) in edges_list:
    k = ollivier_curvature(W, i, j)
    fp_curvs[(i,j)] = k
    print(f"    ({i:2d},{j:2d}): κ = {k:+.6f}")

k_fp = list(fp_curvs.values())
print(f"\n  κ range: [{min(k_fp):.6f}, {max(k_fp):.6f}]")
print(f"  Mean κ: {sum(k_fp)/len(k_fp):.6f}")
print(f"  Σκ: {sum(k_fp):.6f}")

# ── Fixed-point weight matrix eigenvalues ────────────────────────────────────
print()
print("=" * 70)
print("FIXED-POINT SPECTRAL DATA")
print("=" * 70)
print()

# Eigenvalues of the fixed-point weight matrix
W_eigs = sorted([float(e.real()) for e in W.eigenvalues()])
print(f"Eigenvalues of fixed-point weight matrix:")
for idx, e in enumerate(W_eigs):
    tag = ""
    if abs(e - max(W_eigs)) < 0.01:
        tag = " ← Perron-Frobenius"
    elif abs(abs(e) - phi) < 0.05 or abs(abs(e) - 1/phi) < 0.05:
        tag = f" ← golden (φ={float(phi):.4f}, 1/φ={float(1/phi):.4f})"
    print(f"  λ_{idx:2d} = {e:+12.8f}{tag}")

# Normalised eigenvalues (divide by PF eigenvalue)
pf = max(W_eigs)
print(f"\n  Perron-Frobenius eigenvalue: {pf:.8f}")
print(f"  Normalised eigenvalues (λ/λ_PF):")
for e in W_eigs:
    r = e / pf
    tag = ""
    if abs(r - 1.0) < 0.01:
        tag = " ← 1"
    elif abs(abs(r) - phi/3) < 0.05:
        tag = f" ← φ/3?"
    elif abs(abs(r) - 1/(3*phi)) < 0.05:
        tag = f" ← 1/(3φ)?"
    elif abs(abs(r) - 1/phi) < 0.05:
        tag = f" ← 1/φ?"
    print(f"    {r:+12.8f}{tag}")

# ── Fixed-point entropy ──────────────────────────────────────────────────────
print()
print("=" * 70)
print("FIXED-POINT ENTROPY")
print("=" * 70)
print()

# Edge-weight entropy
w_probs = [w/total_w for w in fp_weights.values()]
S_edge = -sum(p * float(log(RDF(p))) for p in w_probs if p > 1e-30)
print(f"  Edge-weight entropy S = -Σ p log p = {S_edge:.8f}")
print(f"  Maximum possible (uniform): log({n_edges}) = {float(log(RDF(n_edges))):.8f}")
print(f"  Ratio S/S_max = {S_edge / float(log(RDF(n_edges))):.8f}")
print()

# Spectral entropy of fixed-point Laplacian
degs_fp = [sum(float(W[i,j]) for j in range(n)) for i in range(n)]
P_fp = Matrix(RDF, n, n)
for i in range(n):
    if degs_fp[i] > 1e-15:
        for j in range(n):
            P_fp[i,j] = float(W[i,j]) / degs_fp[i]

L_fp = identity_matrix(RDF, n) - P_fp
L_fp_eigs = sorted([max(1e-30, abs(float(e.real()))) for e in L_fp.eigenvalues()])
total_L = sum(L_fp_eigs)
L_probs = [e/total_L for e in L_fp_eigs]
S_spec = -sum(p * float(log(RDF(p))) for p in L_probs if p > 1e-30)
print(f"  Spectral entropy of fixed-point Laplacian: {S_spec:.8f}")

# Fixed-point spectral gap
L_fp_sorted = sorted([float(e.real()) for e in L_fp.eigenvalues()])
fp_gap = L_fp_sorted[1] if len(L_fp_sorted) > 1 else 0
print(f"  Fixed-point spectral gap: {fp_gap:.8f}")
print(f"  Original spectral gap: {0.12022444:.8f}")
print(f"  Ratio: {fp_gap / 0.12022444:.8f}")

# ── Framework readings ───────────────────────────────────────────────────────
print()
print("=" * 70)
print("FRAMEWORK READINGS OF THE FIXED POINT")
print("=" * 70)
print()

# Weight ratio
print(f"Weight ratio max/min = {w_sorted[-1]/w_sorted[0]:.8f}")
print(f"  Compare: φ = {float(phi):.8f}")
print(f"  Compare: φ² = {float(phi^2):.8f}")
print(f"  Compare: 3 = {3.0}")
print(f"  Compare: √5 = {float(sqrt(RDF(5))):.8f}")
print()

# Edge entropy
print(f"Edge entropy S = {S_edge:.8f}")
print(f"  Compare: log(φ) = {float(log(phi)):.8f}")
print(f"  Compare: log(3) = {float(log(RDF(3))):.8f}")
print(f"  Compare: log(√5) = {float(log(sqrt(RDF(5)))):.8f}")
print(f"  Compare: 2·log(φ) = {2*float(log(phi)):.8f}")
print()

# Distinct weight values
from collections import Counter
w_rounded = Counter(round(w, 4) for w in fp_weights.values())
print(f"Distinct weight values at fixed point: {len(w_rounded)}")
for w_val in sorted(w_rounded.keys()):
    print(f"  w = {w_val:.4f} (×{w_rounded[w_val]})")

# Total curvature
print(f"\nTotal curvature Σκ = {sum(k_fp):.8f}")
print(f"  Compare: -φ = {-float(phi):.8f}")
print(f"  Compare: -1/φ = {-float(1/phi):.8f}")
print(f"  Compare: -φ² = {-float(phi^2):.8f}")
