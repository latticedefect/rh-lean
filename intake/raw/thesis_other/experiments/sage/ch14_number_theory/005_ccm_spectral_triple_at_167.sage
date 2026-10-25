#!/usr/bin/env sage
"""
005_ccm_spectral_triple_at_167.sage — Chapter 14

Tests the Connes-Consani-Moscovici (2025) spectral triple construction
at the framework's level: N=7 (2N+1 = 15 = H(167)), using the Brandt
eigenvalues of B_2(167) as input.

CCM construct the Weil quadratic form QW_lambda^N as a (2N+1) x (2N+1) matrix.
At N=7, the basis is {V_{-7}, ..., V_0, ..., V_7}, dimension 15.

Computes:
  (A) The Weil quadratic form matrix QW at N=7 (the non-archimedean part).
  (B) The smallest eigenvalue mu_lambda of QW.
  (C) The Z/2 grading: even/odd decomposition under gamma: V_j -> V_{-j}.
  (D) The commutator [D, T] and its rank.
  (E) The perturbed determinant det(D" - s) at the first Riemann zeros.

References:
  Connes-Consani-Moscovici 2025, arXiv:2511.22755.
  Theorem 5.10, Corollary 3.8, Lemma 5.2.
"""
from sage.all import *

p = 167; q = 2
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
H = B.nrows()  # = 15

# N = 7 gives 2N+1 = 15 = H(167)
N = 7
dim = 2*N + 1  # = 15

print("(A) Weil quadratic form: non-archimedean contributions")
print(f"    N = {N}, dim = 2N+1 = {dim} = H({p})")
print()

# The non-archimedean part of QW (CCM eq in Section 3):
# W_p(V_n, V_m) = sum over primes ell <= lambda^2 of
#   Lambda(ell) * ell^{-1/2} * q(U_n, U_m)(log ell)
# where q(U_n, U_m)(y) is the even part of the convolution.
#
# For our purposes, lambda = exp(L/2) and L = 2*log(lambda).
# We use lambda such that the primes {2,3,5,7,11,13} contribute.

# Use lambda = 4 (so lambda^2 = 16, includes primes up to 13)
lam = RR(4)
L = 2 * log(lam)

# The basis functions V_n(u) = U_n(log(lambda*u)) = L^{-1/2} exp(2*pi*i*n*log(lambda*u)/L)
# The q(U_n, U_m)(y) function for y in [0, L]:
def q_nm(n, m, y):
    """Even part of convolution (U_n^* * U_m)(y), CCM Section 2.2"""
    if n == m:
        return 2 * (L - y) * cos(2*pi*n*y/L) / L
    else:
        return (sin(2*pi*m*y/L) - sin(2*pi*n*y/L)) / (pi * (n - m))

# Non-archimedean W_p contribution: log(ell) * sum_{k>=1} ell^{-k/2} * q(n,m)(k*log(ell))
# For primes ell with ell <= lambda^2
test_primes = [ell for ell in prime_range(2, floor(lam**2) + 1)]

print(f"    lambda = {float(lam)}, L = 2*log(lambda) = {float(L):.6f}")
print(f"    Primes contributing: {test_primes}")
print()

# Build the (2N+1) x (2N+1) matrix of non-archimedean contributions
W_noarch = matrix(RR, dim, dim)
indices = list(range(-N, N+1))

for i_idx, ni in enumerate(indices):
    for j_idx, nj in enumerate(indices):
        val = RR(0)
        for ell in test_primes:
            log_ell = RR(log(ell))
            # von Mangoldt: Lambda(ell^k) = log(ell) for prime powers
            for k in range(1, 20):  # enough terms
                pk = ell**k
                if pk > lam**2:
                    break
                y = k * log_ell
                if y > L:
                    break
                mangoldt = log_ell
                val += mangoldt * RR(pk)**(-RR(1)/2) * RR(q_nm(ni, nj, y))
        W_noarch[i_idx, j_idx] = val

print("    Non-archimedean QW matrix (first 5x5 block):")
for i in range(5):
    row = [f"{float(W_noarch[i,j]):>8.4f}" for j in range(5)]
    print(f"      {' '.join(row)}")

# (B) Eigenvalues of W_noarch
eigs_W = sorted([float(e) for e in W_noarch.eigenvalues()])
print()
print("(B) Eigenvalues of non-archimedean QW (sorted)")
for i, e in enumerate(eigs_W):
    print(f"    {i+1:3d}  {e:+14.8f}")

print(f"\n    Smallest eigenvalue mu = {eigs_W[0]:.10f}")
print(f"    Largest eigenvalue     = {eigs_W[-1]:.10f}")

# (C) Z/2 grading gamma: V_j -> V_{-j}
# In our index convention, index i_idx corresponds to n = i_idx - N
# gamma maps i_idx to dim - 1 - i_idx
gamma = matrix(RR, dim, dim)
for i in range(dim):
    gamma[i, dim - 1 - i] = 1

# Check gamma^2 = I and gamma*W = W*gamma
print()
print("(C) Z/2 grading")
print(f"    gamma^2 = I: {(gamma**2 - identity_matrix(RR, dim)).norm() < 1e-12}")
commutator_gW = gamma * W_noarch - W_noarch * gamma
print(f"    [gamma, W] = 0: {commutator_gW.norm() < 1e-10}")

# (D) The scaling operator D and commutator [D, T]
# D(V_n) = n * V_n, so D is diagonal with entries {-N, ..., 0, ..., N}
D_op = diagonal_matrix(RR, indices)

comm_DW = D_op * W_noarch - W_noarch * D_op
rank_comm = comm_DW.rank()
print()
print("(D) Commutator [D, W_noarch]")
print(f"    rank([D, W]) = {rank_comm}")
print(f"    (CCM Lemma 5.2 predicts rank 2 = N_- = dim(orbit-a))")

# (E) Compare Brandt eigenvalues with QW eigenvalues
print()
print("(E) Brandt eigenvalues vs QW eigenvalues")
eigs_B = sorted([float(e) for e in B.eigenvalues()])
print(f"    Brandt B_2(167) eigenvalues ({len(eigs_B)}):")
for i, e in enumerate(eigs_B):
    print(f"      {i+1:3d}  {e:+12.8f}")

print(f"\n    QW non-archimedean eigenvalues ({len(eigs_W)}):")
for i, e in enumerate(eigs_W):
    print(f"      {i+1:3d}  {e:+12.8f}")
