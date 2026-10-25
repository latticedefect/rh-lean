"""
Ricci flow on the Hecke tower — transition probabilities and entropy
at each q step. The quark lives at the q=2→3 transition.
2026-06-25

The heat kernel e^{-tL} on each B_q gives the probability distribution
over the 15 supersingular curves. The entropy S(t) = -Tr(rho ln rho)
at each q tells us the thermodynamic content of each force regime.
The DIFFERENCE in entropy between q=2 and q=3 IS the quark's entropy.
"""

import math
from sage.all import *

Bmod = BrandtModule(167)
m_e = 0.51099895

planes = {'R': [1, 4, 7, 10], 'G': [2, 3, 5, 13], 'B': [6, 8, 9, 14]}
core = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
shed = [0, 11, 12]

# ═══════════════════════════════════════════════════════════════════════
print("=" * 80)
print("§1. HEAT KERNEL AND ENTROPY AT EACH HECKE FREQUENCY")
print("=" * 80)

for q_val in [2, 3, 5, 7]:
    Bq = Bmod.hecke_matrix(q_val)
    perron = q_val + 1

    # Laplacian L = (q+1)I - B_q
    L = (q_val + 1) * matrix.identity(QQ, 15) - Bq

    # Heat kernel at time t: rho(t) = e^{-tL} / Tr(e^{-tL})
    # Use eigendecomposition
    eigs_L = sorted([float(e) for e in L.eigenvalues()])
    # L eigenvalues = (q+1) - lambda_i, smallest = 0 (photon)

    print(f"\n  q = {q_val} (Perron = {perron}):")
    print(f"    L eigenvalues (gap structure): {[round(e, 4) for e in eigs_L[:5]]}...")
    print(f"    spectral gap = {eigs_L[1]:.4f}")

    # Entropy at several flow times
    for t in [0.1, 0.5, 1.0, 2.0, 5.0, 10.0]:
        # Boltzmann weights
        weights = [math.exp(-t * e) for e in eigs_L]
        Z = sum(weights)
        probs = [w / Z for w in weights]

        # von Neumann entropy
        S = -sum(p * math.log(p) for p in probs if p > 1e-300)
        S_bits = S / math.log(2)

        print(f"    t={t:5.1f}: S = {S_bits:.4f} bits, Z = {Z:.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§2. ENTROPY DIFFERENCE BETWEEN q=2 AND q=3 — the quark's entropy")
print("=" * 80)

B2 = Bmod.hecke_matrix(2)
B3 = Bmod.hecke_matrix(3)
L2 = 3 * matrix.identity(QQ, 15) - B2
L3 = 4 * matrix.identity(QQ, 15) - B3

eigs_L2 = sorted([float(e) for e in L2.eigenvalues()])
eigs_L3 = sorted([float(e) for e in L3.eigenvalues()])

print(f"\n  {'t':>5s}  {'S(q=2)':>10s}  {'S(q=3)':>10s}  {'ΔS':>10s}  {'ΔS bits':>10s}")
print("  " + "-" * 50)

for t in [0.1, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0]:
    w2 = [math.exp(-t * e) for e in eigs_L2]
    Z2 = sum(w2)
    p2 = [w / Z2 for w in w2]
    S2 = -sum(p * math.log(p) for p in p2 if p > 1e-300)

    w3 = [math.exp(-t * e) for e in eigs_L3]
    Z3 = sum(w3)
    p3 = [w / Z3 for w in w3]
    S3 = -sum(p * math.log(p) for p in p3 if p > 1e-300)

    dS = S3 - S2
    dS_bits = dS / math.log(2)

    print(f"  {t:5.1f}  {S2/math.log(2):10.4f}  {S3/math.log(2):10.4f}  "
          f"{dS/math.log(2):+10.4f}  {dS_bits:+10.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§3. TRANSITION PROBABILITIES — where does the heat flow?")
print("=" * 80)

# Start at each core vertex, run the heat kernel on B₂ and B₃,
# see where probability flows to at t=1

for q_val, Bq, q_name in [(2, B2, "EM"), (3, B3, "strong")]:
    L = (q_val + 1) * matrix.identity(RDF, 15) - matrix(RDF, Bq)

    # e^{-tL} at t=1
    t = 1.0
    exp_neg_tL = (-t * L).exp()

    # Probability of going from vertex i to vertex j
    # Start at vertex 0 (shed), vertex 1 (core R), vertex 2 (core G)
    for start in [0, 1, 2, 6]:
        probs = [float(exp_neg_tL[start, j]) for j in range(15)]
        total = sum(probs)
        probs_norm = [p / total for p in probs]

        # Where does most probability go?
        max_j = max(range(15), key=lambda j: probs_norm[j])
        in_core = sum(probs_norm[core.index(v)] if v in core else 0 for v in range(15))

        # Per-plane probability
        plane_probs = {}
        for pn, verts in planes.items():
            plane_probs[pn] = sum(probs_norm[v] for v in verts)
        shed_prob = sum(probs_norm[v] for v in shed)

        loc = "shed" if start in shed else f"core"
        print(f"\n  {q_name} (q={q_val}), start at vertex {start} ({loc}), t={t}:")
        print(f"    P(R)={plane_probs['R']:.4f}, P(G)={plane_probs['G']:.4f}, "
              f"P(B)={plane_probs['B']:.4f}, P(shed)={shed_prob:.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§4. THE OLLIVIER-RICCI CURVATURE ON Δ = B₃ - B₂")
print("=" * 80)

# Ollivier-Ricci curvature κ(u,v) = 1 - W₁(μ_u, μ_v) / d(u,v)
# on the transition operator Δ
# Since Δ has negative entries, we can't directly compute Ollivier-Ricci
# on it as a graph. Instead, compute curvature on B₂ and B₃ separately
# and take the difference.

# For B₂ (3-regular): κ computed in ch4 §4.6.6
# For B₃ (4-regular): compute fresh

# Use the lazy random walk measure: μ_v = (1/(q+1)) Σ B[v,j] δ_j
# W₁ via linear programming

from sage.numerical.mip import MixedIntegerLinearProgram

def ollivier_ricci_curvature(B, q_val, u, v):
    """Compute Ollivier-Ricci curvature κ(u,v) on a (q+1)-regular graph."""
    n = B.nrows()
    reg = q_val + 1

    # Measures: μ_u[j] = B[u,j] / reg, μ_v[j] = B[v,j] / reg
    mu_u = [float(B[u, j]) / reg for j in range(n)]
    mu_v = [float(B[v, j]) / reg for j in range(n)]

    # Graph distance (BFS)
    from collections import deque
    def graph_dist(s, t):
        if s == t:
            return 0
        visited = {s: 0}
        queue = deque([s])
        while queue:
            curr = queue.popleft()
            for nb in range(n):
                if B[curr, nb] > 0 and nb not in visited:
                    visited[nb] = visited[curr] + 1
                    if nb == t:
                        return visited[nb]
                    queue.append(nb)
        return float('inf')

    d_uv = graph_dist(u, v)
    if d_uv == 0 or d_uv == float('inf'):
        return 0

    # Distance matrix
    dist = [[graph_dist(i, j) for j in range(n)] for i in range(n)]

    # W₁ via LP
    p = MixedIntegerLinearProgram(maximization=False)
    gamma = p.new_variable(real=True)

    # Non-negativity
    for i in range(n):
        for j in range(n):
            p.add_constraint(gamma[i, j] >= 0)

    # Objective: minimize Σ d(i,j) γ(i,j)
    p.set_objective(sum(dist[i][j] * gamma[i, j] for i in range(n) for j in range(n)))

    # Constraints: Σ_j γ(i,j) = μ_u(i), Σ_i γ(i,j) = μ_v(j)
    for i in range(n):
        p.add_constraint(sum(gamma[i, j] for j in range(n)) == mu_u[i])
    for j in range(n):
        p.add_constraint(sum(gamma[i, j] for i in range(n)) == mu_v[j])

    W1 = p.solve()
    kappa = 1 - W1 / d_uv
    return kappa

# Compute curvature on a few edges for both B₂ and B₃
print(f"\n  Ollivier-Ricci curvature on selected edges:")
print(f"  {'edge':>8s}  {'κ(B₂)':>8s}  {'κ(B₃)':>8s}  {'Δκ':>8s}")
print("  " + "-" * 40)

edges_to_check = [(1, 2), (1, 3), (4, 5), (6, 7), (7, 8), (9, 10)]
for u, v in edges_to_check:
    if B2[u, v] > 0 or B3[u, v] > 0:
        k2 = ollivier_ricci_curvature(B2, 2, u, v) if B2[u, v] > 0 else 0
        k3 = ollivier_ricci_curvature(B3, 3, u, v) if B3[u, v] > 0 else 0
        dk = k3 - k2
        print(f"  ({u:2d},{v:2d})  {k2:+8.4f}  {k3:+8.4f}  {dk:+8.4f}")

# ═══════════════════════════════════════════════════════════════════════
print("\n" + "=" * 80)
print("§5. THE MÜNCH W-ENTROPY ON THE TRANSITION")
print("=" * 80)

# W(t) = t·I(t) + N(t) where I = Fisher info, N = Nash entropy
# on the heat kernel of L_q = (q+1)I - B_q

for q_val, q_name in [(2, "EM"), (3, "strong")]:
    Bq = Bmod.hecke_matrix(q_val)
    L = matrix(RDF, (q_val + 1) * matrix.identity(QQ, 15) - Bq)

    # Heat kernel from vertex 0
    print(f"\n  W-entropy on {q_name} (q={q_val}), starting vertex 0:")

    prev_W = None
    for t_val in [0.01, 0.1, 0.5, 1.0, 2.0, 5.0, 10.0]:
        exp_tL = (-t_val * L).exp()
        u = [float(exp_tL[0, j]) for j in range(15)]
        total = sum(u)
        u = [x / total for x in u]  # normalize

        # Nash entropy N = -Σ u_i ln(u_i)
        N = -sum(x * math.log(x) for x in u if x > 1e-300)

        # Fisher information I = Σ (∇u)² / u
        # On a graph: I = Σ_{(i,j) edge} (u_i - u_j)² / u_i (approx)
        I = 0
        for i in range(15):
            for j in range(15):
                if int(Bq[i, j]) > 0 and i != j and u[i] > 1e-300:
                    I += (u[i] - u[j])**2 / u[i]

        W = t_val * I + N
        mono = ""
        if prev_W is not None:
            mono = "↓" if W <= prev_W + 1e-10 else "↑ (!)"
        prev_W = W

        print(f"    t={t_val:6.2f}: N={N:.4f}, I={I:.6f}, W={W:.4f} {mono}")

print("\nDONE")
