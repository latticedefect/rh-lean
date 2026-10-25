# =============================================================================
# Receipt 236e: Perelman W-entropy along discrete Ricci flow on B_2(167)
# =============================================================================
#
# CONTEXT (2026-06-21)
# --------------------
# The static Ollivier-Ricci bound |κ| ≤ 2/3 is generic cubic-graph geometry.
# The DYNAMIC object — the Perelman W-entropy along the flow — is where the
# physics lives:
#
#   Ricci flow = RG flow (Friedan 1980)
#   Perelman W = Zamolodchikov c-function (monotone under RG)
#   The cascade = RG flow through golden-φ primes
#   Gravity = compression = the flow itself
#
# Nobody has computed discrete Perelman W on a supersingular isogeny graph.
# This is the first attempt.
#
# THE COMPUTATION
# ---------------
# Discrete Perelman W-entropy (Münch 2017 / Erbar-Maas adaptation):
#   W(g, f, τ) = Σ_v [τ |∇f|²(v) + f(v) - log(vol)] · e^{-f(v)} · m(v)
#
# Simpler operational form for a weighted graph:
#   At each step of normalised Ricci flow, track:
#   1. The Boltzmann entropy S(t) = -Σ_e p(e) log p(e)  (edge weight distribution)
#   2. The Nash entropy N(t) = Σ_v ρ(v) log ρ(v)  (vertex measure under heat kernel)
#   3. The W-functional W(t) = N(t) + n/2 · log(4πτ) + n/2
#   4. The spectral entropy S_spec(t) = -Σ_i (λ_i/Σλ) log(λ_i/Σλ)
#
# We track ALL of these along the flow and check:
#   - Monotonicity (is W non-increasing under the flow?)
#   - Fixed-point value (does it land on a framework number?)
#   - Rate (does the contraction rate touch the thermal depth?)
# =============================================================================

from sage.all import *

q = 2
B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()  # 15

print("=" * 80)
print("RECEIPT 236e: PERELMAN W-ENTROPY ALONG RICCI FLOW ON B_2(167)")
print("=" * 80)
print()

# ── Build the graph ──────────────────────────────────────────────────────────
G_simple = Graph(n)
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G_simple.add_edge(i, j)

dist_cache = {}
for i in range(n):
    for j in range(n):
        dist_cache[(i,j)] = G_simple.distance(i,j) if i != j else 0

n_edges = G_simple.num_edges()
edges_list = [(i,j) for i in range(n) for j in range(i+1,n)
              if B[i,j] > 0 or B[j,i] > 0]

print(f"Graph: {n} vertices, {n_edges} edges, diameter {G_simple.diameter()}")
print()

# ── Ollivier curvature function ──────────────────────────────────────────────
def ollivier_curvature(W_mat, i, j):
    """Compute Ollivier κ(i,j) using weight matrix W_mat."""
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


# ── Entropy functionals ─────────────────────────────────────────────────────
def edge_weight_entropy(W_mat):
    """Boltzmann entropy of edge weight distribution: -Σ p_e log p_e"""
    weights = []
    nn = W_mat.nrows()
    for i in range(nn):
        for j in range(i+1, nn):
            w = float(W_mat[i,j])
            if w > 1e-15:
                weights.append(w)
    total = sum(weights)
    if total < 1e-15:
        return 0.0
    probs = [w/total for w in weights]
    return -sum(p * log(RDF(p)) for p in probs if p > 1e-15)

def spectral_entropy(W_mat):
    """Von Neumann entropy of normalised Laplacian: -Σ (λ/Σλ) log(λ/Σλ)"""
    nn = W_mat.nrows()
    # Normalised Laplacian
    degs = [sum(float(W_mat[i,j]) for j in range(nn)) for i in range(nn)]
    L = Matrix(RDF, nn, nn)
    for i in range(nn):
        for j in range(nn):
            if i == j:
                L[i,j] = 1.0 if degs[i] > 1e-15 else 0.0
            else:
                L[i,j] = -float(W_mat[i,j])/degs[i] if degs[i] > 1e-15 else 0.0

    eigs = [max(1e-30, abs(e.real())) for e in L.eigenvalues()]
    total = sum(eigs)
    if total < 1e-15:
        return 0.0
    probs = [e/total for e in eigs]
    return -sum(p * log(RDF(p)) for p in probs if p > 1e-15)

def heat_kernel_entropy(W_mat, tau):
    """Nash entropy of heat kernel at time τ: Tr(K_τ log K_τ) where K_τ = e^{-τL}"""
    nn = W_mat.nrows()
    degs = [sum(float(W_mat[i,j]) for j in range(nn)) for i in range(nn)]
    P = Matrix(RDF, nn, nn)
    for i in range(nn):
        for j in range(nn):
            P[i,j] = float(W_mat[i,j])/degs[i] if degs[i] > 1e-15 else 0.0

    L = identity_matrix(RDF, nn) - P
    # Heat kernel K_τ = e^{-τL}
    K = (-tau * L).exp()
    # Nash entropy: Σ_i K(i,i) log K(i,i) (diagonal = return probability)
    diag = [float(K[i,i]) for i in range(nn)]
    total = sum(diag)
    if total < 1e-15:
        return 0.0
    probs = [d/total for d in diag]
    nash = -sum(p * log(RDF(p)) for p in probs if p > 1e-15)
    return nash

def perelman_W(W_mat, tau):
    """Discrete Perelman W-functional.
    W(τ) = τ · Σ_e κ(e)·w(e)/Σw + Nash(τ) + (n/2)·log(4πτ)
    The curvature-weighted term is the discrete analogue of τ|Ric|².
    """
    nn = W_mat.nrows()
    # Curvature-weighted sum
    curv_sum = 0.0
    weight_sum = 0.0
    for (i,j) in edges_list:
        if float(W_mat[i,j]) > 1e-15:
            k = ollivier_curvature(W_mat, i, j)
            w = float(W_mat[i,j])
            curv_sum += k * w
            weight_sum += w

    curv_term = tau * curv_sum / weight_sum if weight_sum > 0 else 0

    nash = heat_kernel_entropy(W_mat, tau)

    dim_term = (nn / 2.0) * float(log(RDF(4 * RDF.pi() * tau)))

    return curv_term + nash + dim_term


# ── RUN THE FLOW ─────────────────────────────────────────────────────────────
print("=" * 80)
print("1. INITIAL STATE (t = 0)")
print("=" * 80)
print()

W_mat = Matrix(RDF, B)  # start from the Hecke matrix

# Initial curvatures
kappas = {}
for (i,j) in edges_list:
    kappas[(i,j)] = ollivier_curvature(W_mat, i, j)

k_vals = list(kappas.values())
print(f"Curvature: min={min(k_vals):.4f}, max={max(k_vals):.4f}, mean={sum(k_vals)/len(k_vals):.4f}")

# Initial entropies
S_edge = edge_weight_entropy(W_mat)
S_spec = spectral_entropy(W_mat)

print(f"Edge-weight entropy: {float(S_edge):.6f}")
print(f"Spectral entropy:    {float(S_spec):.6f}")
print()

# Heat kernel entropy at several τ
print("Heat kernel (Nash) entropy at various τ:")
for tau in [0.1, 0.5, 1.0, 2.0, 5.0, 10.0]:
    N_tau = heat_kernel_entropy(W_mat, tau)
    print(f"  τ = {tau:5.1f}: Nash = {float(N_tau):.6f}")
print()

# Perelman W at several τ
print("Perelman W-functional at various τ:")
tau_vals = [0.1, 0.5, 1.0, 2.0, 5.0]
for tau in tau_vals:
    W_val = perelman_W(W_mat, tau)
    print(f"  τ = {tau:5.1f}: W = {float(W_val):.6f}")

# Find the τ that minimises W (the Perelman shrinker)
print()
print("Searching for W-minimising τ (the shrinker scale)...")
best_tau = 0.1
best_W = float('inf')
for tau_test in [0.01 * k for k in range(1, 200)]:
    try:
        W_test = perelman_W(W_mat, tau_test)
        if float(W_test) < best_W:
            best_W = float(W_test)
            best_tau = tau_test
    except Exception:
        pass

print(f"  W-minimising τ = {best_tau:.4f}")
print(f"  W_min = {best_W:.6f}")

# Framework readings of the shrinker scale
phi = (1 + sqrt(RDF(5))) / 2
print()
print(f"  Framework readings of τ_min = {best_tau:.4f}:")
print(f"    1/τ_min = {1/best_tau:.4f}")
print(f"    τ_min × n = {best_tau * n:.4f} (n = H(167) = 15)")
print(f"    τ_min × (q+1) = {best_tau * 3:.4f}")
print(f"    log(τ_min) = {float(log(RDF(best_tau))):.4f}")
print(f"    -log(τ_min)/log(φ) = {-float(log(RDF(best_tau)))/float(log(phi)):.4f} (φ-depth?)")


# ── 2. RICCI FLOW WITH W-TRACKING ───────────────────────────────────────────
print()
print("=" * 80)
print("2. RICCI FLOW WITH ENTROPY TRACKING")
print("=" * 80)
print()
print("  dw(e)/dt = -κ(e)·w(e), normalised to constant total weight.")
print("  Track: S_edge, S_spec, Nash(τ=1), Perelman W(τ=1), total κ")
print()

dt = 0.1
n_steps = 60
recompute_every = 10
tau_track = 1.0  # fixed τ for tracking

W_mat = Matrix(RDF, B)  # reset

flow_log = []

def record_state(t, W_m, kaps):
    k_v = list(kaps.values())
    Se = float(edge_weight_entropy(W_m))
    Ss = float(spectral_entropy(W_m))
    Nh = float(heat_kernel_entropy(W_m, tau_track))
    Wf = float(perelman_W(W_m, tau_track))
    total_k = sum(k_v)
    return {
        't': t, 'kmin': min(k_v), 'kmax': max(k_v), 'kmean': sum(k_v)/len(k_v),
        'total_k': total_k,
        'S_edge': Se, 'S_spec': Ss, 'Nash': Nh, 'W_perel': Wf,
    }

# Initial
rec = record_state(0.0, W_mat, kappas)
flow_log.append(rec)
print(f"  {'t':>5} {'total_κ':>8} {'S_edge':>8} {'S_spec':>8} {'Nash':>8} {'W':>10} {'monotone?':>10}")
print(f"  {'-'*65}")
print(f"  {0.0:5.1f} {rec['total_k']:8.4f} {rec['S_edge']:8.4f} {rec['S_spec']:8.4f} "
      f"{rec['Nash']:8.4f} {rec['W_perel']:10.4f}")

for step in range(1, n_steps + 1):
    # Evolve
    total_before = sum(W_mat[i,j] for (i,j) in edges_list if W_mat[i,j] > 1e-15)
    for (ii,jj), kap in kappas.items():
        factor = max(0.01, 1.0 - dt * kap)
        W_mat[ii,jj] *= factor
        W_mat[jj,ii] *= factor

    total_after = sum(W_mat[i,j] for (i,j) in edges_list if W_mat[i,j] > 1e-15)
    if total_after > 1e-15:
        s = total_before / total_after
        for ii in range(n):
            for jj in range(n):
                W_mat[ii,jj] *= s

    if step % recompute_every == 0:
        # Recompute curvatures
        new_kappas = {}
        for (i,j) in edges_list:
            if W_mat[i,j] > 1e-15:
                new_kappas[(i,j)] = ollivier_curvature(W_mat, i, j)
        kappas = new_kappas

        rec = record_state(step * dt, W_mat, kappas)
        flow_log.append(rec)

        mono = ""
        if len(flow_log) >= 2:
            dW = rec['W_perel'] - flow_log[-2]['W_perel']
            mono = "↓" if dW < -1e-6 else ("↑" if dW > 1e-6 else "→")

        print(f"  {step*dt:5.1f} {rec['total_k']:8.4f} {rec['S_edge']:8.4f} {rec['S_spec']:8.4f} "
              f"{rec['Nash']:8.4f} {rec['W_perel']:10.4f} {mono:>10}")


# ── 3. MONOTONICITY ANALYSIS ────────────────────────────────────────────────
print()
print("=" * 80)
print("3. MONOTONICITY ANALYSIS")
print("=" * 80)
print()

W_vals = [r['W_perel'] for r in flow_log]
S_vals = [r['S_edge'] for r in flow_log]

# Is W monotone?
W_diffs = [W_vals[i+1] - W_vals[i] for i in range(len(W_vals)-1)]
all_decreasing = all(d <= 1e-6 for d in W_diffs)
all_increasing = all(d >= -1e-6 for d in W_diffs)

print(f"  Perelman W trajectory: {['%.4f' % w for w in W_vals]}")
print(f"  ΔW steps: {['%+.4f' % d for d in W_diffs]}")
print(f"  W monotone decreasing: {all_decreasing}")
print(f"  W monotone increasing: {all_increasing}")
print()

# Is edge entropy monotone?
S_diffs = [S_vals[i+1] - S_vals[i] for i in range(len(S_vals)-1)]
print(f"  Edge entropy trajectory: {['%.4f' % s for s in S_vals]}")
print(f"  ΔS steps: {['%+.4f' % d for d in S_diffs]}")
print(f"  S monotone increasing: {all(d >= -1e-6 for d in S_diffs)}")
print()

# Total curvature trajectory
K_vals = [r['total_k'] for r in flow_log]
print(f"  Total curvature trajectory: {['%.4f' % k for k in K_vals]}")

# ── 4. FIXED-POINT READINGS ─────────────────────────────────────────────────
print()
print("=" * 80)
print("4. FIXED-POINT AND RATE READINGS")
print("=" * 80)
print()

if len(flow_log) >= 2:
    W_init = flow_log[0]['W_perel']
    W_final = flow_log[-1]['W_perel']
    t_final = flow_log[-1]['t']

    print(f"  W(0) = {W_init:.6f}")
    print(f"  W(t={t_final:.1f}) = {W_final:.6f}")
    print(f"  ΔW = {W_final - W_init:.6f}")
    print()

    # Rate
    if abs(W_final - W_init) > 1e-8 and t_final > 0:
        rate = (W_final - W_init) / t_final
        print(f"  Average rate dW/dt = {rate:.6f}")
        print(f"  |rate| = {abs(rate):.6f}")
        print()

        # Framework readings
        print(f"  Framework readings of the rate:")
        print(f"    1/|rate| = {1/abs(rate):.4f}")
        print(f"    |rate| × n = {abs(rate) * n:.4f}")
        print(f"    -log(|rate|)/log(φ) = {-float(log(RDF(abs(rate))))/float(log(phi)):.4f}")


# ── 5. COMPARISON ACROSS CASCADE PRIMES ──────────────────────────────────────
print()
print("=" * 80)
print("5. W-ENTROPY AT t=0 ACROSS CASCADE PRIMES")
print("=" * 80)
print()
print("  (No flow — just the initial Perelman W at τ=1 for each prime)")
print()

cascade = [23, 67, 107, 167, 197, 263, 349]

for p_val in cascade:
    Bp = BrandtModule(p_val).hecke_matrix(2)
    nn = Bp.nrows()

    Gp = Graph(nn)
    for i in range(nn):
        for j in range(i+1, nn):
            if Bp[i,j] > 0 or Bp[j,i] > 0:
                Gp.add_edge(i, j)
    if not Gp.is_connected():
        print(f"  p={p_val}: disconnected, skipping")
        continue

    # Build distance cache for this prime
    dp = {}
    for i in range(nn):
        for j in range(nn):
            dp[(i,j)] = Gp.distance(i,j) if i != j else 0

    # Edge weight entropy
    Se = edge_weight_entropy(Matrix(RDF, Bp))
    # Spectral entropy
    Ss = spectral_entropy(Matrix(RDF, Bp))
    # Nash at τ=1
    Nh = heat_kernel_entropy(Matrix(RDF, Bp), 1.0)

    # Total curvature (use the fast method — just the round-to-1/3 values)
    ep = [(i,j) for i in range(nn) for j in range(i+1,nn) if Bp[i,j]>0 or Bp[j,i]>0]
    old_cache = dist_cache.copy()
    dist_cache.update(dp)
    total_k = 0.0
    n_e = 0
    for (i,j) in ep:
        k = ollivier_curvature(Matrix(RDF, Bp), i, j)
        total_k += k
        n_e += 1
    dist_cache = old_cache  # restore

    print(f"  p={p_val:3d} dim={nn:2d}: S_edge={float(Se):.4f}, S_spec={float(Ss):.4f}, "
          f"Nash={float(Nh):.4f}, Σκ={total_k:.4f}")
