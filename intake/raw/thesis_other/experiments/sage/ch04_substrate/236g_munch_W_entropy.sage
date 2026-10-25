# =============================================================================
# Receipt 236g: Münch W-entropy on B_2(167)
# =============================================================================
#
# The proper discrete Perelman W-entropy (Münch 2017, Li-Yau gradient
# estimate for graphs):
#
#   W(t) = t · I(t) + N(t)
#
# where:
#   N(t) = Σ_v u(v,t) log u(v,t)           (Nash entropy)
#   I(t) = Σ_v Γ₁(log u)(v) · u(v,t)       (Fisher information)
#   Γ₁(f)(v) = ½ Σ_{w~v} p(v,w)(f(w)-f(v))² (carré du champ)
#
# u(v,t) = heat kernel starting from δ_v₀: u(t) = e^{-tL} δ_{v₀}
# L = I - P, P = B/3 (random walk on 3-regular Hecke graph)
#
# If W is monotone non-increasing: the graph satisfies a Li-Yau type
# gradient estimate, and the rate connects to curvature.
# =============================================================================

from sage.all import *
import numpy as np

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()
phi = (1 + sqrt(RDF(5))) / 2

# Random walk matrix P = B/3
P = Matrix(RDF, B) / 3.0
# Graph Laplacian L = I - P
L = identity_matrix(RDF, n) - P

print("=" * 70)
print("MÜNCH W-ENTROPY ON B_2(167)")
print("=" * 70)
print()
print(f"Graph: {n} vertices, 3-regular Hecke operator")
print(f"Laplacian L = I - B/3")
print(f"Laplacian eigenvalues: {sorted([round(float(e.real()), 6) for e in L.eigenvalues()])}")
print()

# ── Heat kernel ──────────────────────────────────────────────────────────────
# u(t) = e^{-tL} · u_0
# For delta initial condition at vertex v0

def heat_kernel_solution(L_mat, v0, t):
    """Compute u(v, t) = [e^{-tL}]_{v, v0} for all v."""
    K = (-t * L_mat).exp()
    return vector(RDF, [K[v, v0] for v in range(L_mat.nrows())])

def nash_entropy(u):
    """N(t) = Σ_v u(v) log u(v)"""
    return sum(u[v] * log(RDF(u[v])) for v in range(len(u)) if u[v] > 1e-30)

def fisher_information(u, P_mat):
    """I(t) = Σ_v u(v) · Γ₁(log u)(v)
    where Γ₁(f)(v) = ½ Σ_w p(v,w) (f(w) - f(v))²"""
    nn = len(u)
    total = RDF(0)
    for v in range(nn):
        if u[v] < 1e-30:
            continue
        log_u_v = log(RDF(u[v]))
        gamma1 = RDF(0)
        for w in range(nn):
            if P_mat[v, w] > 1e-15 and u[w] > 1e-30:
                log_u_w = log(RDF(u[w]))
                gamma1 += P_mat[v, w] * (log_u_w - log_u_v)^2
        gamma1 /= 2
        total += u[v] * gamma1
    return total

def W_entropy(u, P_mat, t):
    """W(t) = t · I(t) + N(t)"""
    N = nash_entropy(u)
    I = fisher_information(u, P_mat)
    return t * I + N, N, I


# ── Run from EVERY vertex as initial condition ───────────────────────────────
print("=" * 70)
print("1. W-ENTROPY FROM EACH STARTING VERTEX")
print("=" * 70)
print()
print("  Starting from δ_{v0} for each v0, tracking W(t) = t·I(t) + N(t)")
print()

t_values = [RDF(k)/10 for k in range(1, 101)]  # t = 0.1 to 10.0

# Track W for each starting vertex
all_W_trajectories = {}
all_monotone = {}

for v0 in range(n):
    W_traj = []
    for t in t_values:
        u = heat_kernel_solution(L, v0, t)
        W_val, N_val, I_val = W_entropy(u, P, t)
        W_traj.append(float(W_val))
    all_W_trajectories[v0] = W_traj

    # Check monotonicity
    diffs = [W_traj[i+1] - W_traj[i] for i in range(len(W_traj)-1)]
    is_mono_dec = all(d <= 1e-8 for d in diffs)
    is_mono_inc = all(d >= -1e-8 for d in diffs)
    all_monotone[v0] = 'decreasing' if is_mono_dec else ('increasing' if is_mono_inc else 'neither')

print(f"  Monotonicity of W(t) from each starting vertex:")
for v0 in range(n):
    print(f"    v0 = {v0:2d}: {all_monotone[v0]}")

n_dec = sum(1 for v in all_monotone.values() if v == 'decreasing')
n_inc = sum(1 for v in all_monotone.values() if v == 'increasing')
n_nei = sum(1 for v in all_monotone.values() if v == 'neither')
print(f"\n  Summary: {n_dec} decreasing, {n_inc} increasing, {n_nei} neither")
print(f"  ALL MONOTONE DECREASING: {n_dec == n}")

# ── Detailed trajectory from vertex 0 ───────────────────────────────────────
print()
print("=" * 70)
print("2. DETAILED TRAJECTORY FROM v0 = 0")
print("=" * 70)
print()

v0 = 0
print(f"  {'t':>6} {'W(t)':>12} {'N(t)':>12} {'I(t)':>12} {'dW':>10}")
print(f"  {'-'*55}")

prev_W = None
for t in [RDF(k)/10 for k in [1, 2, 3, 5, 7, 10, 15, 20, 30, 50, 70, 100]]:
    u = heat_kernel_solution(L, v0, t)
    W_val, N_val, I_val = W_entropy(u, P, t)

    dW_str = ""
    if prev_W is not None:
        dW = float(W_val) - prev_W
        dW_str = f"{dW:+10.6f}"
    prev_W = float(W_val)

    print(f"  {float(t):6.1f} {float(W_val):12.6f} {float(N_val):12.6f} "
          f"{float(I_val):12.6f} {dW_str}")

# ── The W-minimum and its framework readings ────────────────────────────────
print()
print("=" * 70)
print("3. W-MINIMUM (THE SHRINKER SCALE)")
print("=" * 70)
print()

# Find the t that minimises W for each starting vertex
for v0_test in [0, 7, 11]:
    W_traj = []
    t_fine = [RDF(k)/100 for k in range(1, 500)]
    for t in t_fine:
        u = heat_kernel_solution(L, v0_test, t)
        W_val, _, _ = W_entropy(u, P, t)
        W_traj.append((float(t), float(W_val)))

    t_min, W_min = min(W_traj, key=lambda x: x[1])
    print(f"  v0 = {v0_test}: W_min = {W_min:.6f} at t_min = {t_min:.4f}")
    print(f"    1/t_min = {1/t_min:.4f}")
    print(f"    -log(t_min)/log(φ) = {-float(log(RDF(t_min)))/float(log(phi)):.4f}")
    print()


# ── The asymptotic W-rate ────────────────────────────────────────────────────
print()
print("=" * 70)
print("4. ASYMPTOTIC RATE: dW/dt AS t → ∞")
print("=" * 70)
print()
print("  At large t, u → uniform (1/n), W should approach a limit.")
print("  The RATE of approach is controlled by the spectral gap λ₁.")
print()

# Spectral gap
L_eigs = sorted([float(e.real()) for e in L.eigenvalues()])
lambda1 = L_eigs[1]
print(f"  Spectral gap λ₁ = {lambda1:.8f}")
print()

# W at large t from vertex 0
v0 = 0
print(f"  Large-t trajectory (v0 = {v0}):")
large_t = [5, 10, 15, 20, 30, 50, 75, 100]
W_large = []
for t in large_t:
    u = heat_kernel_solution(L, v0, RDF(t))
    W_val, N_val, I_val = W_entropy(u, P, RDF(t))
    W_large.append(float(W_val))
    print(f"    t = {t:4d}: W = {float(W_val):12.6f}, I = {float(I_val):.2e}")

# The equilibrium entropy
u_eq = vector(RDF, [1.0/n] * n)
N_eq = nash_entropy(u_eq)
print(f"\n  Equilibrium Nash entropy N_∞ = Σ (1/n) log(1/n) = -log(n) = {float(N_eq):.6f}")
print(f"  = -log({n}) = {-float(log(RDF(n))):.6f}")


# ── Compare across cascade primes ────────────────────────────────────────────
print()
print("=" * 70)
print("5. W-ENTROPY ACROSS CASCADE PRIMES")
print("=" * 70)
print()

cascade = [23, 67, 107, 167, 197, 263, 349]

for p_val in cascade:
    Bp = BrandtModule(p_val).hecke_matrix(2)
    nn = Bp.nrows()
    Pp = Matrix(RDF, Bp) / 3.0
    Lp = identity_matrix(RDF, nn) - Pp

    # Spectral gap
    L_eigs_p = sorted([float(e.real()) for e in Lp.eigenvalues()])
    lam1 = L_eigs_p[1] if len(L_eigs_p) > 1 else 0

    # W from vertex 0 at t=1
    u1 = heat_kernel_solution(Lp, 0, RDF(1))
    W1, N1, I1 = W_entropy(u1, Pp, RDF(1))

    # W-minimum
    W_min_val = float('inf')
    t_min_val = 0
    for t in [RDF(k)/100 for k in range(1, 200)]:
        u = heat_kernel_solution(Lp, 0, t)
        Wv, _, _ = W_entropy(u, Pp, t)
        if float(Wv) < W_min_val:
            W_min_val = float(Wv)
            t_min_val = float(t)

    # Equilibrium entropy
    N_eq_p = -float(log(RDF(nn)))

    print(f"  p={p_val:3d} dim={nn:2d}: λ₁={lam1:.6f}, "
          f"W(t=1)={float(W1):.4f}, W_min={W_min_val:.4f} at t={t_min_val:.3f}, "
          f"N_∞={N_eq_p:.4f}")

# ── The punchline: W-rate vs thermal depth ───────────────────────────────────
print()
print("=" * 70)
print("6. W-RATE vs FRAMEWORK THERMAL DEPTH")
print("=" * 70)
print()

# From the long-time behaviour, the decay rate of (W - W_∞) should be
# controlled by the spectral gap λ₁. Let's check:

v0 = 0
t_pairs = [(5.0, 10.0), (10.0, 20.0), (20.0, 40.0), (40.0, 80.0)]
print(f"  Decay rate estimation from W(t₂) - W(t₁):")
for (t1, t2) in t_pairs:
    u1 = heat_kernel_solution(L, v0, RDF(t1))
    u2 = heat_kernel_solution(L, v0, RDF(t2))
    W1_val, _, _ = W_entropy(u1, P, RDF(t1))
    W2_val, _, _ = W_entropy(u2, P, RDF(t2))
    dW = float(W2_val) - float(W1_val)
    dt = t2 - t1
    rate = dW / dt if dt > 0 else 0
    # Effective decay constant: if W ~ A·e^{-2λ₁t}, then dW/dt ~ -2λ₁·W
    print(f"    t=[{t1:.0f},{t2:.0f}]: dW/dt = {rate:.6e}, "
          f"compare 2λ₁ = {2*lambda1:.6f}")

print(f"\n  Spectral gap λ₁ = {lambda1:.8f}")
print(f"  2λ₁ = {2*lambda1:.8f}")
print(f"  λ₁ in φ-depth: -log(λ₁)/log(φ) = {-float(log(RDF(lambda1)))/float(log(phi)):.4f}")
print(f"  Framework thermal depth: φ^(-47) = {float(phi^(-47)):.4e}")
print(f"  λ₁ vs φ^(-47): ratio = {lambda1 / float(phi^(-47)):.4e}")
