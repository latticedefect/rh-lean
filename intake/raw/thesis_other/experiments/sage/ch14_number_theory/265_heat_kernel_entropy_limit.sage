#!/usr/bin/env sage
"""
Receipt 265: Heat kernel entropy on B₂(167) — Route 2 for H = φ conjecture
============================================================================

The Brandt graph at p=167 is NOT a simple graph: it has multi-edges and
self-loops, and the Hecke matrix B = T_2 is NOT symmetric.  It satisfies
B·D = D·B^T where D = diag(masses).

The CORRECT approach for heat kernel entropy:
  - Use the eigenvalues of B (which are all real, since B is similar
    to a real symmetric matrix via the mass)
  - The Laplacian eigenvalues are λ_L = 3 - λ_B
  - Build the heat kernel matrix exp(-tL) = exp(-t(3I-B)) via
    the spectral decomposition of B (using LEFT and RIGHT eigenvectors)
  - Then compute entropy from the resulting distributions

The Shannon entropy of the heat kernel distribution at large t converges
to the entropy of the STATIONARY distribution, which is the mass-weighted
distribution π_v = D_v / Σ D_w.

Uses RealField(200) for precision.

Tom Blackburn, 2026-06-23
"""
from sage.all import *
import numpy as np
import time
import json

t_start = time.time()

# ══════════════════════════════════════════════════════════════════════════
# §0  PRECISION AND CONSTANTS
# ══════════════════════════════════════════════════════════════════════════

RF = RealField(200)
phi = RF((1 + RF(5).sqrt()) / 2)

print("=" * 78)
print("  Receipt 265: Heat Kernel Entropy on B₂(167) — Route 2 for H = φ")
print("=" * 78)
print(f"  Precision: {RF.precision()} bits")
print(f"  phi = {float(phi):.15f}")
print(f"  1/phi = {float(1/phi):.15f}")
print(f"  ln(15) = {float(RF(15).log()):.15f}")

# ══════════════════════════════════════════════════════════════════════════
# §1  BUILD B₂(167) AND MASS MATRIX
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S1  BUILD B2(167) AND MASS MATRIX")
print("-" * 78)

p = 167
BM = BrandtModule(p)
B = BM.hecke_matrix(2)
H_dim = B.nrows()
assert H_dim == 15
print(f"  B2({p}) is {H_dim}x{H_dim}, row sums = 3")

# Mass matrix: B*D = D*B^T
from collections import deque
D_list = [None]*H_dim
D_list[0] = QQ(1)
visited = {0}
queue = deque([0])
while queue:
    i = queue.popleft()
    for j in range(H_dim):
        if B[i,j] > 0 and j not in visited:
            D_list[j] = D_list[i] * QQ(B[j,i]) / QQ(B[i,j])
            visited.add(j)
            queue.append(j)

D_mat = diagonal_matrix(QQ, D_list)
assert B * D_mat == D_mat * B.transpose(), "B*D != D*B^T"
print(f"  Mass vector D: {D_list}")
M = sum(D_list)
print(f"  Total mass M = {M}")

# Stationary distribution: pi_v = D_v / M
pi_stat = [RF(d) / RF(M) for d in D_list]
H_stat = -sum(pv * pv.log() for pv in pi_stat if pv > 0)
print(f"  Stationary distribution entropy: H_stat = {float(H_stat):.15f}")
print(f"  ln(15) = {float(RF(15).log()):.15f}")

# ══════════════════════════════════════════════════════════════════════════
# §2  EIGENVALUES OF B (the Hecke operator)
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S2  EIGENVALUES OF B")
print("-" * 78)

# The eigenvalues of B are all real (B is similar to symmetric matrix).
# Use the characteristic polynomial for exact eigenvalues.
cp = B.charpoly()
R = PolynomialRing(QQ, 'T')
T = R.gen()
cp_QQ = R(cp.list())

print(f"  charpoly(B) = {cp_QQ}")

# Factor
factors = cp_QQ.factor()
print(f"  Factorization over Q:")
for fac, mult in factors:
    print(f"    {fac}  (degree {fac.degree()}, mult {mult})")

# Get numerical eigenvalues
eigs_float = sorted([float(e) for e in B.eigenvalues()], reverse=True)
print(f"\n  Eigenvalues of B (sorted descending):")
for i, e in enumerate(eigs_float):
    print(f"    lambda_B[{i:2d}] = {e:+.10f}   lambda_L = {3-e:+.10f}")

# Identify sectors
eis_eigs = [e for e in eigs_float if abs(e - 3.0) < 0.001]
orbit_a_eigs = [e for e in eigs_float if abs(e - float(1/phi)) < 0.001 or abs(e - float(-phi)) < 0.001]
orbit_b_eigs = [e for e in eigs_float if e not in eis_eigs and e not in orbit_a_eigs]

# More careful identification (avoid float comparison issues)
eis_idx = []
orbit_a_idx = []
orbit_b_idx = []
for i, e in enumerate(eigs_float):
    if abs(e - 3.0) < 0.001:
        eis_idx.append(i)
    elif abs(e - float(1/phi)) < 0.001 or abs(e + float(phi)) < 0.001:
        orbit_a_idx.append(i)
    else:
        orbit_b_idx.append(i)

print(f"\n  Sectors: Eisenstein {eis_idx}, Orbit-a {orbit_a_idx}, Orbit-b {orbit_b_idx}")

# Spectral gap (smallest positive Laplacian eigenvalue)
lam_L_all = sorted([3 - e for e in eigs_float])
spectral_gap = min(l for l in lam_L_all if l > 0.001)
print(f"  Spectral gap = {spectral_gap:.15f}")

# Orbit-a Laplacian eigenvalues
lam_L_a1 = RF(3) - RF(1)/phi   # = 4 - phi
lam_L_a2 = RF(3) + phi          # = 3 + phi
print(f"  Orbit-a Laplacian eigenvalues: {float(lam_L_a1):.15f}, {float(lam_L_a2):.15f}")

# ══════════════════════════════════════════════════════════════════════════
# §3  HEAT KERNEL VIA MATRIX EXPONENTIAL
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S3  HEAT KERNEL VIA MATRIX EXPONENTIAL")
print("-" * 78)

# The heat equation du/dt = -Lu = -(3I-B)u has solution u(t) = exp(-tL) u(0)
# exp(-tL) = exp(-3t) exp(tB) = exp(-3t) sum_{k>=0} (tB)^k / k!
#
# For numerical stability, use scipy's matrix exponential on L = 3I - B.
# The matrix L is NOT symmetric, but all eigenvalues are >= 0 (since
# eigenvalues of B are in [-2sqrt(2), 3] by Ramanujan + Eisenstein).

from scipy.linalg import expm

B_np = np.array(B, dtype=float)
L_np = 3.0 * np.eye(H_dim) - B_np

print(f"  Using scipy.linalg.expm for matrix exponential")
print(f"  L = 3I - B, eigenvalues of L: {sorted([3-e for e in eigs_float])}")

# ══════════════════════════════════════════════════════════════════════════
# §4  ENTROPY FUNCTIONS
# ══════════════════════════════════════════════════════════════════════════

def heat_kernel_dist(t_val, v0):
    """
    Compute the heat kernel distribution u(t, v0, .) = (exp(-tL))_{v0, :}
    Returns probability distribution p_v = u_v / sum(u).
    """
    expL = expm(-float(t_val) * L_np)
    u = expL[v0, :]
    # u should be non-negative (it's a heat kernel); clip tiny negatives
    u = np.maximum(u, 0.0)
    total = u.sum()
    if total < 1e-300:
        return np.ones(H_dim) / H_dim
    return u / total

def shannon_entropy_np(p):
    """H = -sum p_v ln(p_v)"""
    H = 0.0
    for pv in p:
        if pv > 1e-300:
            H -= pv * np.log(pv)
    return H

def nash_entropy_np(t_val, v0):
    """N(t) = -sum u_v ln(u_v) where u = exp(-tL) delta_{v0}"""
    expL = expm(-float(t_val) * L_np)
    u = expL[v0, :]
    N = 0.0
    for uv in u:
        if uv > 1e-300:
            N -= uv * np.log(uv)
    return N, u

def fisher_info_np(u, L_np):
    """I(t) = -<Lu, log u> = -sum (Lu)_v log(u_v)"""
    Lu = L_np @ u
    I = 0.0
    for v in range(H_dim):
        if u[v] > 1e-300:
            I -= Lu[v] * np.log(u[v])
    return I

# ══════════════════════════════════════════════════════════════════════════
# §5  ENTROPY EVOLUTION
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S5  ENTROPY EVOLUTION (vertex-averaged)")
print("-" * 78)

t_values = np.concatenate([
    np.linspace(0.01, 1.0, 50),
    np.linspace(1.0, 10.0, 50)[1:],
    np.linspace(10.0, 100.0, 50)[1:],
    np.linspace(100.0, 500.0, 20)[1:],
])

results_H = []    # Shannon entropy (vertex-averaged)
results_N = []    # Nash entropy (vertex-averaged)
results_I = []    # Fisher info (vertex-averaged)
results_W = []    # W-entropy (vertex-averaged)
t_list = []

print(f"  Computing at {len(t_values)} time points, averaging over {H_dim} vertices\n")
print(f"  {'t':>10s}  {'H_S(t)':>14s}  {'N(t)':>14s}  {'I(t)':>14s}  {'W(t)':>14s}")
print("  " + "-" * 68)

for ti, t_val in enumerate(t_values):
    H_S_sum = 0.0
    N_sum = 0.0
    I_sum = 0.0
    W_sum = 0.0

    expL = expm(-t_val * L_np)

    for v0 in range(H_dim):
        u = expL[v0, :]
        u_clipped = np.maximum(u, 0.0)

        # Shannon entropy of normalized distribution
        total = u_clipped.sum()
        if total > 1e-300:
            p = u_clipped / total
            H_S_sum += shannon_entropy_np(p)

        # Nash entropy
        N = 0.0
        for uv in u_clipped:
            if uv > 1e-300:
                N -= uv * np.log(uv)
        N_sum += N

        # Fisher information
        Lu = L_np @ u_clipped
        I = 0.0
        for v in range(H_dim):
            if u_clipped[v] > 1e-300:
                I -= Lu[v] * np.log(u_clipped[v])
        I_sum += I

        W_sum += t_val * I + N

    H_S_avg = H_S_sum / H_dim
    N_avg = N_sum / H_dim
    I_avg = I_sum / H_dim
    W_avg = W_sum / H_dim

    t_list.append(t_val)
    results_H.append(H_S_avg)
    results_N.append(N_avg)
    results_I.append(I_avg)
    results_W.append(W_avg)

    if ti % 15 == 0 or ti == len(t_values) - 1:
        print(f"  {t_val:10.4f}  {H_S_avg:14.10f}  {N_avg:14.10f}  {I_avg:14.10f}  {W_avg:14.10f}")

# ══════════════════════════════════════════════════════════════════════════
# §6  SPECTRAL SECTOR CONTRIBUTIONS
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S6  SPECTRAL SECTOR CONTRIBUTIONS")
print("-" * 78)

# Compute left and right eigenvectors of B for sector decomposition
eig_vals, eig_vecs_R = np.linalg.eig(B_np)  # right eigenvectors (columns)
_, eig_vecs_L = np.linalg.eig(B_np.T)       # left eigenvectors (columns of B^T's eig)

# Sort by eigenvalue (descending, real part)
idx = np.argsort(-eig_vals.real)
eig_vals = eig_vals[idx].real
eig_vecs_R = eig_vecs_R[:, idx].real
eig_vecs_L = eig_vecs_L[:, idx].real

# Normalize: make <L_k, R_k> = 1
for k in range(H_dim):
    dot = eig_vecs_L[:, k] @ eig_vecs_R[:, k]
    if abs(dot) > 1e-10:
        eig_vecs_L[:, k] /= dot

print(f"  Eigenvalues of B: {eig_vals}")
print(f"  Bi-orthogonality check (should be ~ identity):")
dot_matrix = eig_vecs_L.T @ eig_vecs_R
off_diag = np.max(np.abs(dot_matrix - np.eye(H_dim)))
print(f"    max |L^T R - I| = {off_diag:.6e}")

# Identify sectors (by eigenvalue)
eis_k = []
orbit_a_k = []
orbit_b_k = []
for k in range(H_dim):
    if abs(eig_vals[k] - 3.0) < 0.001:
        eis_k.append(k)
    elif abs(eig_vals[k] - float(1/phi)) < 0.001 or abs(eig_vals[k] + float(phi)) < 0.001:
        orbit_a_k.append(k)
    else:
        orbit_b_k.append(k)

print(f"  Eisenstein modes: {eis_k} (eigenvalues: {[eig_vals[k] for k in eis_k]})")
print(f"  Orbit-a modes:   {orbit_a_k} (eigenvalues: {[eig_vals[k] for k in orbit_a_k]})")
print(f"  Orbit-b modes:   {orbit_b_k} ({len(orbit_b_k)} modes)")

# Orbit-b Laplacian eigenvalues
orbit_b_lam_L = sorted([3 - eig_vals[k] for k in orbit_b_k])
print(f"  Orbit-b Laplacian eigenvalues: {[f'{l:.6f}' for l in orbit_b_lam_L]}")

# Sector-resolved heat kernel contributions
print(f"\n  Sector-resolved L2 norms (v0 = 0):")
print(f"  {'t':>10s}  {'H_S':>12s}  {'||u_a||/||u_b||':>16s}  {'||u_a||^2':>12s}  {'||u_b||^2':>12s}")
print("  " + "-" * 66)

t_check = [0.01, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0, 10.0, 20.0, 50.0, 100.0]

for t_val in t_check:
    v0 = 0
    u_a = np.zeros(H_dim)
    u_b = np.zeros(H_dim)
    u_eis = np.zeros(H_dim)

    for k in range(H_dim):
        decay = np.exp(-t_val * (3 - eig_vals[k]))
        contrib = decay * eig_vecs_L[v0, k] * eig_vecs_R[:, k]
        if k in eis_k:
            u_eis += contrib
        elif k in orbit_a_k:
            u_a += contrib
        else:
            u_b += contrib

    u_full = u_eis + u_a + u_b
    u_full_pos = np.maximum(u_full, 0.0)
    total = u_full_pos.sum()
    if total > 1e-300:
        p = u_full_pos / total
        H_S = shannon_entropy_np(p)
    else:
        H_S = 0.0

    norm_a_sq = np.sum(u_a**2)
    norm_b_sq = np.sum(u_b**2)
    ratio = np.sqrt(norm_a_sq / norm_b_sq) if norm_b_sq > 1e-300 else float('inf')

    print(f"  {t_val:10.4f}  {H_S:12.8f}  {ratio:16.6e}  {norm_a_sq:12.6e}  {norm_b_sq:12.6e}")

# ══════════════════════════════════════════════════════════════════════════
# §7  CROSSOVER TIME AND ORBIT DYNAMICS
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S7  CROSSOVER TIME (orbit-a vs orbit-b)")
print("-" * 78)

lam_b_min_lap = min(orbit_b_lam_L)
lam_a_slow_lap = float(lam_L_a1)
print(f"  Orbit-a slowest Lap eig: 4 - phi = {lam_a_slow_lap:.10f}")
print(f"  Orbit-b smallest Lap eig: {lam_b_min_lap:.10f}")

if lam_b_min_lap < lam_a_slow_lap:
    print(f"  Orbit-b has SMALLER Lap eigenvalue -> its slowest mode dominates")
    print(f"  Looking for crossover where orbit-a fraction is maximized...")

    best_frac = 0.0
    best_t = 0.0
    for t_val in np.linspace(0.01, 50.0, 5000):
        v0 = 0
        norm_a_sq = 0.0
        norm_b_sq = 0.0
        for k in range(H_dim):
            decay = np.exp(-t_val * (3 - eig_vals[k]))
            contrib = decay * eig_vecs_L[v0, k] * eig_vecs_R[:, k]
            if k in orbit_a_k:
                norm_a_sq += np.sum(contrib**2)
            elif k not in eis_k:
                norm_b_sq += np.sum(contrib**2)
        total = norm_a_sq + norm_b_sq
        if total > 1e-300:
            frac = norm_a_sq / total
            if frac > best_frac:
                best_frac = frac
                best_t = t_val

    print(f"  Max orbit-a fraction: {best_frac:.10e} at t = {best_t:.6f}")
    print(f"  (Orbit-a is always subdominant to orbit-b in L2 norm)")
    t_star = best_t
else:
    print(f"  Orbit-a is slower -> eventually dominates")
    # Binary search
    t_lo, t_hi = 0.01, 200.0
    while t_hi - t_lo > 1e-10:
        t_mid = (t_lo + t_hi) / 2.0
        v0 = 0
        norm_a_sq = 0.0
        norm_b_sq = 0.0
        for k in range(H_dim):
            decay = np.exp(-t_mid * (3 - eig_vals[k]))
            contrib = decay * eig_vecs_L[v0, k] * eig_vecs_R[:, k]
            if k in orbit_a_k:
                norm_a_sq += np.sum(contrib**2)
            elif k not in eis_k:
                norm_b_sq += np.sum(contrib**2)
        if norm_a_sq < norm_b_sq:
            t_lo = t_mid
        else:
            t_hi = t_mid
    t_star = (t_lo + t_hi) / 2.0
    print(f"  Crossover t* = {t_star:.15f}")

# Entropy at t*
p_star = heat_kernel_dist(t_star, 0)
H_star = shannon_entropy_np(p_star)
print(f"\n  Shannon entropy at t* = {t_star:.6f}:")
print(f"    H_Shannon(t*) = {H_star:.15f}")
print(f"    phi            = {float(phi):.15f}")
print(f"    H - phi        = {H_star - float(phi):.15f}")

# ══════════════════════════════════════════════════════════════════════════
# §8  ASYMPTOTIC LIMITS
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S8  ASYMPTOTIC LIMITS")
print("-" * 78)

# As t -> inf, exp(-tL) delta_{v0} -> stationary distribution
# The Eisenstein eigenvector has eigenvalue 3 (lambda_L = 0).
# Right Eisenstein eigenvector: proportional to (1,1,...,1)^T
# Left Eisenstein eigenvector: proportional to D (the mass vector)
# So the limiting distribution is: pi_v = D_v / sum(D)

H_S_inf = float(H_stat)
print(f"  Stationary distribution: pi_v = D_v / {float(M)}")
pi_str = [f"{float(RF(d)/RF(M)):.6f}" for d in D_list]
print(f"  pi = [{', '.join(pi_str)}]")
print(f"\n  H_Shannon(inf) = {H_S_inf:.15f}")
print(f"  ln(15)          = {float(RF(15).log()):.15f}")
print(f"  phi             = {float(phi):.15f}")

# Check: is the stationary entropy related to phi?
print(f"\n  Framework comparisons:")
print(f"    H_stat           = {H_S_inf:.15f}")
print(f"    phi              = {float(phi):.15f}")
print(f"    H_stat / phi     = {H_S_inf / float(phi):.15f}")
print(f"    H_stat - phi     = {H_S_inf - float(phi):.15f}")
print(f"    ln(15)           = {float(RF(15).log()):.15f}")
print(f"    ln(15) - H_stat  = {float(RF(15).log()) - H_S_inf:.15f}")
print(f"    ln(9) = ln(M)    = {float(RF(9).log()):.15f}")
print(f"    H_stat / ln(9)   = {H_S_inf / float(RF(9).log()):.15f}")
print(f"    ln(15) - ln(9)   = {float(RF(15).log()) - float(RF(9).log()):.15f}")
print(f"    = ln(15/9)       = {float(RF(15/9).log()):.15f}")
print(f"    = ln(5/3)        = {float(RF(QQ(5)/QQ(3)).log()):.15f}")

# Numerical confirmation at large t
print(f"\n  Numerical check:")
for t_val in [10, 50, 100, 200, 500]:
    H_avg = 0.0
    for v0 in range(H_dim):
        p = heat_kernel_dist(t_val, v0)
        H_avg += shannon_entropy_np(p)
    H_avg /= H_dim
    print(f"    t = {t_val:4d}: H_S_avg = {H_avg:.15f}  |H - H_stat| = {abs(H_avg - H_S_inf):.6e}")

# ══════════════════════════════════════════════════════════════════════════
# §9  CONVERGENCE RATE
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S9  CONVERGENCE RATE")
print("-" * 78)

# The convergence H_S(t) -> H_stat is controlled by the spectral gap.
# Delta(t) = H_stat - H_S(t) ~ C * exp(-2 * gap * t)

print(f"  Spectral gap = {spectral_gap:.15f}")
print(f"  4 - phi = {float(lam_L_a1):.15f}")
print(f"\n  Entropy gap Delta(t) = H_stat - H_S(t):")
print(f"  {'t':>8s}  {'Delta(t)':>14s}  {'ln(Delta)':>14s}")

t_for_fit = []
y_for_fit = []

for t_val in np.linspace(0.5, 100.0, 200):
    p = heat_kernel_dist(t_val, 0)
    H_S = shannon_entropy_np(p)
    delta = H_S_inf - H_S
    if abs(delta) > 1e-15 and delta > 0:
        ln_delta = np.log(delta)
        t_for_fit.append(t_val)
        y_for_fit.append(ln_delta)
        if len(t_for_fit) % 20 == 1:
            print(f"  {t_val:8.4f}  {delta:14.10e}  {ln_delta:14.6f}")

# Fit effective decay rate
if len(t_for_fit) > 10:
    t_arr = np.array(t_for_fit)
    y_arr = np.array(y_for_fit)
    # Use late-time regime
    mask = t_arr > 10.0
    if mask.sum() > 5:
        slope, intercept = np.polyfit(t_arr[mask], y_arr[mask], 1)
        lambda_eff = -slope / 2
        print(f"\n  Exponential fit (t > 10):")
        print(f"    slope = {slope:.10f}")
        print(f"    lambda_eff = {lambda_eff:.15f}")
        print(f"    spectral_gap = {spectral_gap:.15f}")
        print(f"    ratio = {lambda_eff / spectral_gap:.15f}")
        print(f"    lambda_eff ~ gap? {'YES' if abs(lambda_eff - spectral_gap) < 0.02 * spectral_gap else 'NO (check factor of 2 convention)'}")

# ══════════════════════════════════════════════════════════════════════════
# §10  SHORT-TIME BEHAVIOR
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S10  SHORT-TIME BEHAVIOR")
print("-" * 78)

print(f"  {'t':>10s}  {'H_S(t)':>14s}  {'H_S/t':>12s}")
for t_val in [0.001, 0.005, 0.01, 0.02, 0.05, 0.1, 0.2, 0.5, 1.0]:
    p = heat_kernel_dist(t_val, 0)
    H_S = shannon_entropy_np(p)
    print(f"  {t_val:10.4f}  {H_S:14.10f}  {H_S/t_val:12.6f}")

# ══════════════════════════════════════════════════════════════════════════
# §11  W-ENTROPY MONOTONICITY
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S11  W-ENTROPY MONOTONICITY CHECK")
print("-" * 78)

W_prev = None
monotone = True
violations = 0
for i in range(len(t_list)):
    W_val = results_W[i]
    if W_prev is not None and W_val > W_prev + 1e-10:
        monotone = False
        violations += 1
        if violations <= 5:
            print(f"  VIOLATION at t={t_list[i]:.4f}: W={W_val:.10f} > W_prev={W_prev:.10f}")
    W_prev = W_val

if monotone:
    print(f"  W-entropy is monotone non-increasing: VERIFIED ({len(t_list)} points)")
else:
    print(f"  W-entropy monotonicity VIOLATED ({violations} violations)")

print(f"\n  W-entropy trajectory:")
print(f"  {'t':>10s}  {'W(t)':>16s}  {'N(t)':>16s}  {'t*I(t)':>16s}")
for i in range(0, len(t_list), 20):
    tI = results_W[i] - results_N[i]
    print(f"  {t_list[i]:10.4f}  {results_W[i]:16.10f}  {results_N[i]:16.10f}  {tI:16.10e}")

# ══════════════════════════════════════════════════════════════════════════
# §12  SEARCH FOR H = phi
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S12  SEARCH FOR TIME WHERE H_Shannon = phi")
print("-" * 78)

phi_val = float(phi)
print(f"  phi = {phi_val:.15f}")
print(f"  H_stat = {H_S_inf:.15f}")

if H_S_inf > phi_val:
    # H_S(t) is monotone increasing from 0 to H_stat > phi
    # So there exists t_phi where H_S(t_phi) = phi
    print(f"  H_stat > phi => crossing exists")

    # Binary search on vertex 0
    t_lo, t_hi = 0.001, 200.0
    for _ in range(100):
        t_mid = (t_lo + t_hi) / 2.0
        p = heat_kernel_dist(t_mid, 0)
        H_S = shannon_entropy_np(p)
        if H_S < phi_val:
            t_lo = t_mid
        else:
            t_hi = t_mid

    t_phi = (t_lo + t_hi) / 2.0
    p_phi = heat_kernel_dist(t_phi, 0)
    H_phi = shannon_entropy_np(p_phi)
    print(f"  FOUND: t_phi = {t_phi:.15f}")
    print(f"  H_Shannon(t_phi) = {H_phi:.15f}")
    print(f"  |H - phi| = {abs(H_phi - phi_val):.6e}")

    print(f"\n  Properties of t_phi:")
    print(f"    t_phi * (4-phi) = {t_phi * float(lam_L_a1):.15f}")
    print(f"    t_phi * (3+phi) = {t_phi * float(lam_L_a2):.15f}")
    print(f"    t_phi * 7       = {t_phi * 7:.15f}")
    print(f"    t_phi / phi     = {t_phi / phi_val:.15f}")
    print(f"    t_phi * phi     = {t_phi * phi_val:.15f}")
    print(f"    exp(-t_phi*(4-phi))   = {np.exp(-t_phi*float(lam_L_a1)):.15f}")
    print(f"    exp(-t_phi*(3+phi))   = {np.exp(-t_phi*float(lam_L_a2)):.15f}")
    print(f"    exp(-t_phi*gap)       = {np.exp(-t_phi*spectral_gap):.15f}")
    print(f"    exp(-2*t_phi*gap)     = {np.exp(-2*t_phi*spectral_gap):.15f}")

    # Vertex-averaged at t_phi
    H_avg_phi = 0.0
    for v0 in range(H_dim):
        p = heat_kernel_dist(t_phi, v0)
        H_avg_phi += shannon_entropy_np(p)
    H_avg_phi /= H_dim
    print(f"\n    Vertex-averaged H_Shannon(t_phi) = {H_avg_phi:.15f}")
    print(f"    |H_avg - phi| = {abs(H_avg_phi - phi_val):.6e}")

    # Also search for vertex-AVERAGED crossing
    print(f"\n  Searching for t where AVERAGE H_Shannon = phi...")
    t_lo2, t_hi2 = 0.001, 200.0
    for _ in range(100):
        t_mid = (t_lo2 + t_hi2) / 2.0
        H_avg = 0.0
        for v0 in range(H_dim):
            p = heat_kernel_dist(t_mid, v0)
            H_avg += shannon_entropy_np(p)
        H_avg /= H_dim
        if H_avg < phi_val:
            t_lo2 = t_mid
        else:
            t_hi2 = t_mid

    t_phi_avg = (t_lo2 + t_hi2) / 2.0
    H_phi_avg = 0.0
    for v0 in range(H_dim):
        p = heat_kernel_dist(t_phi_avg, v0)
        H_phi_avg += shannon_entropy_np(p)
    H_phi_avg /= H_dim
    print(f"  FOUND: t_phi_avg = {t_phi_avg:.15f}")
    print(f"  avg H_Shannon(t_phi_avg) = {H_phi_avg:.15f}")
    print(f"  |H_avg - phi| = {abs(H_phi_avg - phi_val):.6e}")
    print(f"  t_phi_avg * (4-phi) = {t_phi_avg * float(lam_L_a1):.15f}")
    print(f"  t_phi_avg * gap     = {t_phi_avg * spectral_gap:.15f}")
    print(f"  t_phi_avg / phi     = {t_phi_avg / phi_val:.15f}")

elif H_S_inf < phi_val:
    print(f"  H_stat < phi => H_Shannon never reaches phi")
    t_phi = None
    t_phi_avg = None
else:
    print(f"  H_stat = phi (exactly!)")
    t_phi = float('inf')
    t_phi_avg = float('inf')

# ══════════════════════════════════════════════════════════════════════════
# §13  VERTEX-RESOLVED LANDSCAPE
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S13  VERTEX-RESOLVED ENTROPY LANDSCAPE")
print("-" * 78)

for label, t_val in [("t*", t_star), ("t_phi", t_phi if t_phi else 0)]:
    if t_val is None or t_val <= 0.001:
        continue
    print(f"\n  Vertex-resolved H_Shannon at {label} = {t_val:.10f}:")
    entropies_v = []
    for v0 in range(H_dim):
        p = heat_kernel_dist(t_val, v0)
        H_S = shannon_entropy_np(p)
        entropies_v.append(H_S)
        print(f"    v0 = {v0:2d}: H_S = {H_S:.15f}   (D = {D_list[v0]})")
    mean_H = np.mean(entropies_v)
    std_H = np.std(entropies_v)
    print(f"    Mean:    {mean_H:.15f}")
    print(f"    Std:     {std_H:.15e}")

# ══════════════════════════════════════════════════════════════════════════
# §14  GOLDEN RATIO ALGEBRA
# ══════════════════════════════════════════════════════════════════════════

print("\n" + "-" * 78)
print("S14  GOLDEN RATIO IN THE LAPLACIAN SPECTRUM")
print("-" * 78)

print(f"""
  Orbit-a eigenvalues of B: 1/phi and -phi
    = roots of T^2 + T - 1

  Orbit-a Laplacian eigenvalues: 4-phi and 3+phi
    = roots of mu^2 - 7*mu + 11 = 0
    Product: (4-phi)(3+phi) = 12 + 4phi - 3phi - phi^2 = 12 + phi - (phi+1) = 11
    Sum:     (4-phi) + (3+phi) = 7

  Verified:
    (4-phi)(3+phi) = {float((4-phi)*(3+phi)):.15f} (should be 11)
    (4-phi)+(3+phi) = {float((4-phi)+(3+phi)):.15f} (should be 7)

  The "golden product" 11 = the p=11 prime (smallest supersingular prime).
  The sum 7 = the dimension of the pure-imaginary octonions.
  These are both framework integers.

  Other golden ratios in the spectrum:
    (3+phi)/(4-phi) = {float((3+phi)/(4-phi)):.15f}
    sqrt(5)/(4-phi)  = {float(RF(5).sqrt()/(4-phi)):.15f}
    phi/(4-phi)      = {float(phi/(4-phi)):.15f}
    (4-phi)/phi      = {float((4-phi)/phi):.15f}  = 1 + 1/phi^2 = 1 + 2 - phi = 3 - phi
    (3+phi)/phi      = {float((3+phi)/phi):.15f}  = phi + 2
    Verify: (3+phi)/phi = phi + 2 = {float(phi + 2):.15f}
    Verify: (4-phi)/phi = 3 - phi = {float(3 - phi):.15f}

  Decay half-lives:
    t_half(4-phi) = ln(2)/(4-phi) = {float(RF(2).log()/lam_L_a1):.15f}
    t_half(3+phi) = ln(2)/(3+phi) = {float(RF(2).log()/lam_L_a2):.15f}
    t_half(gap)   = ln(2)/gap     = {float(RF(2).log()/RF(spectral_gap)):.15f}
""")

# ══════════════════════════════════════════════════════════════════════════
# §15  SUMMARY
# ══════════════════════════════════════════════════════════════════════════

print("=" * 78)
print("S15  SUMMARY")
print("=" * 78)

print(f"""
  Graph: B2(167), 15 vertices, row sums = 3
  Mass vector: D = {D_list}
  Total mass: M = {M}

  SPECTRAL STRUCTURE:
    Eisenstein: lambda_B = 3, lambda_L = 0  (1 mode)
    Orbit-a:    lambda_B = 1/phi, -phi; lambda_L = 4-phi, 3+phi  (2 modes)
    Orbit-b:    12 modes, smallest lambda_L = {lam_b_min_lap:.10f}
    Spectral gap: {spectral_gap:.10f}

  ORBIT-A GOLDEN ALGEBRA:
    Laplacian eigenvalues: roots of mu^2 - 7mu + 11 = 0
    Product = 11, Sum = 7

  ENTROPY LIMITS (t -> inf):
    H_Shannon(inf) = H_stat = {H_S_inf:.15f}  (mass-weighted entropy)
    ln(15) = {float(RF(15).log()):.15f}  (uniform entropy)
    H_stat < ln(15) because masses are non-uniform

  KEY FINDING:
    H_stat = {H_S_inf:.15f}
    phi    = {float(phi):.15f}
    H_stat > phi, so H_Shannon crosses phi at finite time t_phi

  W-ENTROPY MONOTONICITY: {'VERIFIED' if monotone else 'VIOLATED (%d)' % violations}

  WHERE phi APPEARS:
    1. Orbit-a Laplacian eigenvalues: 4-phi and 3+phi
    2. Golden product: (4-phi)(3+phi) = 11
    3. Time t_phi where H_Shannon = phi
    4. Spectral gap controls convergence to equilibrium
""")

elapsed = time.time() - t_start
print(f"  Total computation time: {elapsed:.1f}s")
print("=" * 78)

# Save results
out_data = {
    'graph': 'B2(167)',
    'dimension': int(H_dim),
    'mass_vector': [float(d) for d in D_list],
    'total_mass': float(M),
    'spectral_gap': float(spectral_gap),
    'orbit_a_laplacian_eigs': [float(lam_L_a1), float(lam_L_a2)],
    'orbit_b_laplacian_eigs': [float(x) for x in orbit_b_lam_L],
    'H_stationary': float(H_S_inf),
    'H_Shannon_limit': float(H_S_inf),
    'ln15': float(RF(15).log()),
    'phi': float(phi),
    't_phi': float(t_phi) if t_phi else None,
    'golden_product': 11,
    'golden_sum': 7,
    'W_monotone': bool(monotone),
    'time_series': {
        't': [float(x) for x in t_list[::5]],
        'H_Shannon': [float(x) for x in results_H[::5]],
        'W': [float(x) for x in results_W[::5]],
    }
}

out_path = '/Users/tbids/Projects/New Physics/thesis_final/experiments/sage/ch14_number_theory/_out/265_heat_kernel_entropy.json'
class SageEncoder(json.JSONEncoder):
    def default(self, obj):
        try:
            return float(obj)
        except (TypeError, ValueError):
            try:
                return int(obj)
            except (TypeError, ValueError):
                return str(obj)

with open(out_path, 'w') as f:
    json.dump(out_data, f, indent=2, cls=SageEncoder)
print(f"\n  Results saved to {out_path}")
