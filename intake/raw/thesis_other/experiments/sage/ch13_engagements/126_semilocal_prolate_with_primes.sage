# =============================================================================
# 126_semilocal_prolate_with_primes.sage — semilocal prolate: archimedean + primes
#
# Script 125 showed: pure archimedean prolate W=S²+N is ALL-POSITIVE (no Sonin space).
# The negativity (scripts 123/124) comes from the PRIME TERMS. This script builds
# the SEMILOCAL form: arch + primes, and tracks whether the Deligne-bounded prime
# contributions create a controlled Sonin space or an uncontrolled breakdown.
#
# THE KEY QUESTION: does the Ramanujan bound (|a_p| ≤ 2√p) on the framework's Hecke
# eigenvalues CONTROL the prime term's negative contribution, keeping it from
# overwhelm the archimedean positivity? If yes → RH for this L-function.
# If no → the prime terms break positivity regardless of Deligne → still open.
#
# CCM Theorem 4.7: the Sonin space is STABLE under increasing S. We test this.
# =============================================================================

import numpy as np
from scipy.special import gamma as Gamma_func, digamma
from scipy.integrate import quad
from scipy.linalg import eigh
from sage.all import prime_range, Newforms

N_level = 167
forms = Newforms(N_level, 2, names='a')
f = forms[1]
K = f.hecke_eigenvalue_field(); sig = K.complex_embeddings()[0]
def ap(p):
    try: return float(sig(f.coefficient(p)))
    except: return float(f.coefficient(p))

print("=" * 72)
print(" 126  SEMILOCAL PROLATE: does adding Deligne-bounded primes create")
print("      a CONTROLLED Sonin space, or uncontrolled negativity?")
print("=" * 72)

# The semilocal Weil form on the Jacobi basis:
# Q_semilocal = Q_arch + Q_primes
# Q_arch: positive (script 125 showed all-positive eigenvalues)
# Q_primes: the explicit-formula prime sum (can be negative)

# Build on the same Lanczos Jacobi basis as script 125
def spectral_measure(s):
    g = Gamma_func(complex(0.25, s/2))
    return abs(g)**2 / (4 * np.pi**2)

# Lanczos to get Jacobi matrix
Nj = 15
s_grid = np.linspace(-40, 40, 800)
ds = s_grid[1] - s_grid[0]
w_grid = np.array([spectral_measure(s) for s in s_grid])

q0 = np.ones_like(s_grid)
q0 /= np.sqrt(np.sum(q0**2 * w_grid) * ds)
q_list = [q0]
a_coeffs = []
b_coeffs = [0.0]

for n in range(Nj):
    sq = s_grid * q_list[-1]
    a_n = np.sum(sq * q_list[-1] * w_grid) * ds
    a_coeffs.append(a_n)
    if n == 0:
        r = sq - a_n * q_list[-1]
    else:
        r = sq - a_n * q_list[-1] - b_coeffs[-1] * q_list[-2]
    b_np1 = np.sqrt(np.sum(r**2 * w_grid) * ds)
    b_coeffs.append(b_np1)
    if b_np1 < 1e-12: break
    q_list.append(r / b_np1)

# Build J (Jacobi matrix = S in canonical form)
J = np.zeros((Nj, Nj))
for i in range(Nj):
    J[i, i] = a_coeffs[i]
    if i + 1 < Nj:
        J[i, i+1] = b_coeffs[i+1]
        J[i+1, i] = b_coeffs[i+1]

N_grade = np.diag(np.arange(Nj, dtype=float))
W_arch = J @ J + N_grade  # pure archimedean prolate

# Now add the PRIME TERMS to the Weil form
# The prime contribution to Q on the Jacobi basis:
# ⟨q_j, K_prime, q_k⟩ = -(1/π) Σ_{p,m} (2 cos(m θ_p) log p / p^{m/2}) · q_j(m log p) · q_k(m log p)

def prime_matrix(P_max):
    """Build the prime contribution matrix on the Jacobi basis."""
    Q_prime = np.zeros((Nj, Nj))
    for p in prime_range(2, P_max):
        a = ap(p)
        bound = 2*np.sqrt(float(p))
        if abs(a) > bound + 0.01: continue
        ratio = min(max(a / bound, -1), 1)
        theta = np.arccos(ratio)

        for m in range(1, 4):
            u = m * np.log(float(p))
            coeff = 2 * np.cos(m*theta) * np.log(float(p)) / float(p)**(m/2.0) / np.pi

            # Evaluate Jacobi basis functions at u (using the grid)
            idx = np.argmin(np.abs(s_grid - u))
            if idx >= len(s_grid) - 1 or idx <= 0: continue
            qj_vals = np.array([q_list[j][idx] if j < len(q_list) else 0 for j in range(Nj)])

            for j in range(Nj):
                for k in range(Nj):
                    Q_prime[j, k] -= coeff * qj_vals[j] * qj_vals[k]
    return Q_prime

print("\n  Adding primes to the archimedean prolate:")
print("  P_max   arch_min_eig   semilocal_min_eig   Sonin created?   stable?")
print("  " + "-" * 65)

prev_neg = 0
for P_max in [3, 5, 10, 20, 50, 100, 200]:
    Q_prime = prime_matrix(P_max)
    W_semi = W_arch + Q_prime  # semilocal = arch + primes

    eigs = sorted(eigh(W_semi, eigvals_only=True))
    min_eig = eigs[0]
    n_neg = sum(1 for e in eigs if e < -1e-10)
    stable = (n_neg >= prev_neg)  # Sonin space doesn't shrink (CCM stability)
    prev_neg = n_neg

    eigs_arch = sorted(eigh(W_arch, eigvals_only=True))
    print(f"  {P_max:>5}   {eigs_arch[0]:+12.4f}   {min_eig:+12.4f}         {n_neg:>2} neg eigs   {'stable' if stable else 'UNSTABLE'}")

# Final semilocal spectrum
Q_prime_full = prime_matrix(200)
W_final = W_arch + Q_prime_full
eigs_final = sorted(eigh(W_final, eigvals_only=True))
pos_eigs = [e for e in eigs_final if e > 1e-10]
neg_eigs = [e for e in eigs_final if e < -1e-10]

print(f"\n  FINAL semilocal spectrum (P_max=200, {Nj}×{Nj}):")
print(f"  Positive eigenvalues: {len(pos_eigs)}")
print(f"  Negative eigenvalues: {len(neg_eigs)} (= Sonin space dimension)")
if neg_eigs:
    print(f"  Most negative: {min(neg_eigs):.6f}")
    print(f"  Least negative: {max(neg_eigs):.6f}")
if pos_eigs:
    print(f"  Smallest positive: {min(pos_eigs):.6f}")

print(f"\n{'=' * 72}")
if len(neg_eigs) > 0 and len(pos_eigs) > 0:
    gap = min(pos_eigs) - max(neg_eigs)
    print(f"  SPECTRAL GAP between Sonin and positive: {gap:.6f}")
    print(f"  The Sonin space (negative eigenvalues) IS created by the primes.")
    print(f"  CCM stability: does dim(Sonin) increase monotonically with P_max?")
    print(f"  (If stable + gap + Deligne-bounded → the structure is RIGHT for RH.)")
else:
    print(f"  Pure archimedean dominates — primes didn't create enough negativity")
    print(f"  at this truncation. Need larger matrix or more primes.")
print(f"{'=' * 72}")
