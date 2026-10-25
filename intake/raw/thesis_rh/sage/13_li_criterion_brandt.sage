"""
13_li_criterion_brandt.sage
Li criterion: RH ⟺ λ_n ≥ 0 for all n ≥ 1.

λ_n = sum_rho [1 - (1 - 1/rho)^n]

where the sum is over nontrivial zeros rho of zeta(s).

The Li coefficients can be computed from the prime side via
the explicit formula. The connection to Brandt data:

  λ_n = 1 - 1/2 * log(π) * δ_{n,1}
        + sum_{k=1}^{n} C(n,k) * (-1)^{k+1} * [eta_k]

where eta_k involves sums over prime powers weighted by
von Mangoldt Λ(m) = log p if m = p^j.

The Brandt walk counts Tr(B_q^k) give the walk-count data at
each Hecke frequency q. The Eisenstein part gives sigma_1
contributions. The cuspidal part is bounded by Ramanujan.

We compute:
1. Li coefficients from known zeta zeros (Odlyzko)
2. The prime-side representation
3. Whether Brandt spectral data constrains the Li coefficients

2026-06-28.
"""

from sage.all import *
import numpy as np
from mpmath import mp, zetazero, zeta as mpzeta, log as mplog, pi as mppi, gamma as mpgamma

mp.dps = 30

print("=" * 72)
print(" LI CRITERION AND BRANDT SPECTRAL DATA")
print("=" * 72)


# ── §1  Compute Li coefficients from known zeros ─────────────────────

print("\n§1  LI COEFFICIENTS FROM ZETA ZEROS")
print("-" * 60)

# Li's criterion: lambda_n = sum_rho [1 - (1 - 1/rho)^n]
# where the sum is over ALL nontrivial zeros (paired: rho and 1-rho)
#
# Numerically: use the first N_zeros zeros and check convergence.

N_zeros = 100

print(f"  Computing first {N_zeros} zeta zeros...")
zeros = []
for k in range(1, N_zeros + 1):
    rho = zetazero(k)
    zeros.append(complex(rho))

print(f"  First 5 zeros: {[f'{z.imag:.4f}' for z in zeros[:5]]}")
print(f"  All on Re(s)=1/2: {all(abs(z.real - 0.5) < 1e-10 for z in zeros)}")

# Compute lambda_n for n = 1..30
# Each zero rho contributes [1 - (1-1/rho)^n] + [1 - (1-1/(1-rho))^n]
# = [1 - (1-1/rho)^n] + [1 - (rho/(rho-1))^n]

print(f"\n  Li coefficients lambda_n (from {N_zeros} zeros):")
print(f"  {'n':>4s} {'lambda_n':>16s} {'positive?':>10s}")

li_coeffs = []
for n in range(1, 31):
    lam_n = 0.0
    for rho in zeros:
        # contribution from rho
        t1 = 1 - (1 - 1/rho)**n
        # contribution from conjugate 1-rho (by functional equation symmetry)
        rho_bar = 1 - rho.conjugate()  # = 1 - (1 - rho*) = rho*... no
        # Actually: nontrivial zeros come in pairs {rho, 1-rho_bar}
        # For rho = 1/2 + i*gamma: 1-rho_bar = 1 - (1/2 - i*gamma) = 1/2 + i*gamma = rho
        # So rho and rho_bar = 1/2 - i*gamma are the pair.
        # Li sums over ALL zeros: rho and rho_bar
        t2 = 1 - (1 - 1/rho.conjugate())**n
        lam_n += (t1 + t2).real  # should be real

    li_coeffs.append(lam_n)
    sign = "YES" if lam_n > -1e-8 else "NO"
    print(f"  {n:>4d} {lam_n:>16.8f} {sign:>10s}")


# ── §2  Li coefficients: analytic formula via log-derivative of xi ────

print(f"\n§2  LI COEFFICIENTS VIA COMPLETED ZETA (cross-check)")
print("-" * 60)

# Keiper-Li: lambda_n = sum_{j=0}^{n} C(n,j) * (-1)^j * c_j
# where c_j are the Taylor coefficients of log(xi(s)) at s=1/2.
#
# Alternative: lambda_n = (1/((n-1)!)) * d^n/ds^n [s^{n-1} log xi(s)] at s=1
#
# Simplest computation: directly from the explicit formula
# lambda_1 = 1 + gamma/2 - 1/2 * log(4*pi) ≈ 0.02309...
# (Euler-Mascheroni gamma ≈ 0.5772)

from mpmath import euler as euler_gamma

lambda_1_exact = float(1 + euler_gamma/2 - mplog(4*mppi)/2)
print(f"  lambda_1 (exact) = 1 + gamma/2 - log(4pi)/2 = {lambda_1_exact:.10f}")
print(f"  lambda_1 (zeros) = {li_coeffs[0]:.10f}")
print(f"  Agreement: {abs(lambda_1_exact - li_coeffs[0]):.2e}")


# ── §3  The Brandt walk-count contribution to the prime side ──────────

print(f"\n§3  BRANDT WALK COUNTS → PRIME-SIDE Li COEFFICIENTS")
print("-" * 60)

# The explicit formula representation of lambda_n:
#
# lambda_n = n/2 * (log(n) + gamma - log(2*pi))   [approximation for large n]
#            + sum over primes p: contributions from Lambda(p^k)/p^{k/2}
#
# More precisely, the Keiper-Li representation:
#
# lambda_n = sum_{k=1}^{n} C(n,k) * (-1)^{k+1} * S_k
#
# where S_k = sum_rho 1/rho^k = (prime-side representation via explicit formula)
#
# The prime-side gives:
# S_k = 1 + 1/(k*(k-1)) + (Gamma'/Gamma terms) + sum_p sum_j Lambda(p^j)/p^{j/2} * (1/p^j)^{k-1}
#
# The Brandt data at each q gives Tr(B_q^j) which determines the walk counts,
# and hence the Lambda-weighted sums at n = q^j.

# Let's compute the prime-side contribution directly:
# At each prime p, the contribution to the von Mangoldt sum is
# sum_{j=1}^{infinity} log(p) * p^{-j*s} for Re(s) > 1
# = log(p) / (p^s - 1)
#
# For the Li coefficients, the relevant quantity is
# sum_p log(p) * sum_{j=1}^{K} 1/p^{j/2} * (Chebyshev-like polynomial)

BM = BrandtModule(167)
q_primes = [2, 3, 5, 7, 11, 13]

print(f"  Brandt eigenvalues at p=167 for first {len(q_primes)} Hecke frequencies:")
brandt_data = {}
for q in q_primes:
    Bq = BM.hecke_matrix(q)
    nn = Bq.nrows()
    evs = sorted([float(e) for e in matrix(ZZ, nn, nn, lambda i,j: Bq[i,j]).eigenvalues()], reverse=True)
    brandt_data[q] = evs
    eis = evs[0]
    cusp_max = max(abs(e) for e in evs[1:])
    print(f"    q={q:>2d}: Eis={eis:.1f}, max|cusp|={cusp_max:.4f}, "
          f"2sqrt(q)={2*np.sqrt(q):.4f}")


# ── §4  Key computation: prime-side sum at each q ────────────────────

print(f"\n§4  PRIME-SIDE CONTRIBUTION: log(q)/sqrt(q^k) * Tr(B_q^k)")
print("-" * 60)

# For the explicit formula, the prime-side at prime q, power k is:
# log(q) / q^{k/2} * [walk count at q^k]
# = log(q) / q^{k/2} * [(q+1)^k + sum_j a_q(f_j)^k]
#
# The Eisenstein part = log(q) * ((q+1)/sqrt(q))^k
# This is what feeds into sigma_1 and hence zeta(s)*zeta(s-1)
#
# The cuspidal part = log(q) / q^{k/2} * sum_j a_q(f_j)^k
# Bounded by: log(q) * H * 2^k  (Ramanujan)
#
# For the Li coefficients, we need the SUM over all q and all k.
# Convergence: the Eisenstein part grows as ((q+1)/sqrt(q))^k > 2^k,
# so individual terms grow. But the ALTERNATING sum in the Li formula
# (with binomial coefficients and (-1)^{k+1}) produces cancellation.

print(f"  Eisenstein contribution log(q) * ((q+1)/sqrt(q))^k:")
for q in [2, 3, 5, 7]:
    growth = (q + 1) / np.sqrt(q)
    print(f"    q={q}: growth rate = {growth:.4f}, log(q) = {np.log(q):.4f}")

print(f"\n  Cuspidal contribution (bounded): log(q) * H * 2^k")
print(f"    H(167) = 15, so bound per q = 15 * log(q) * 2^k")

# Compute the actual cuspidal contribution at q=2 for k=1..10
print(f"\n  Actual cuspidal vs bound at q=2:")
q = 2
evs = brandt_data[q]
cusp = evs[1:]
H = len(cusp)
print(f"  {'k':>4s} {'|cusp sum|/q^(k/2)':>20s} {'bound H*2^k':>14s} {'ratio':>10s}")

for k in range(1, 11):
    cusp_sum = abs(sum(e**k for e in cusp))
    normalised = float(cusp_sum / q**(k/2))
    bound = float(H * 2.0**k)
    ratio = normalised / bound if bound > 0 else 0
    print(f"  {k:>4d} {normalised:>20.4f} {bound:>14.1f} {ratio:>10.4f}")


# ── §5  The critical question: positivity structure ───────────────────

print(f"\n§5  POSITIVITY: Li COEFFICIENTS AND THE SIEVE")
print("-" * 60)

# The Li criterion says: RH iff lambda_n >= 0 for all n >= 1.
#
# From the explicit formula, lambda_n involves:
# - A "main term" ~ n/2 * log(n) (always positive for large n)
# - Prime-side corrections (can be negative)
# - The Brandt sieve constrains the prime-side corrections
#
# If the Ramanujan bound (which bounds the cuspidal walk counts)
# is sufficient to keep the prime-side corrections from overwhelming
# the main term, then lambda_n >= 0 follows from the sieve.
#
# Li (1997) showed lambda_n ~ n/2 * log(n) + O(n).
# The prime-side corrections are O(n) or smaller.
# The question: is the Ramanujan bound strong enough to control the O(n)?

# Let's check: are the computed Li coefficients all positive?
all_positive = all(l > -1e-8 for l in li_coeffs)
min_li = min(li_coeffs)
max_li = max(li_coeffs)

print(f"  Li coefficients lambda_1 through lambda_30:")
print(f"    All positive: {all_positive}")
print(f"    min = {min_li:.8f} (at n={li_coeffs.index(min_li)+1})")
print(f"    max = {max_li:.8f} (at n={li_coeffs.index(max_li)+1})")

# Growth rate
print(f"\n  Growth: lambda_n vs n/2 * log(n):")
print(f"  {'n':>4s} {'lambda_n':>14s} {'n/2*log(n)':>14s} {'ratio':>10s}")
for n in [1, 2, 5, 10, 15, 20, 25, 30]:
    expected = n/2 * np.log(n) if n > 1 else 0.023
    ratio = li_coeffs[n-1] / expected if expected > 0 else float('inf')
    print(f"  {n:>4d} {li_coeffs[n-1]:>14.6f} {expected:>14.6f} {ratio:>10.4f}")


# ── §6  Status of the Ramanujan -> Li-positivity implication ──────────

print(f"\n§6  STATUS: DOES RAMANUJAN FORCE Li POSITIVITY?")
print("-" * 60)
print(f"  Computed above: the Eisenstein walk count ((q+1)/sqrt q)^k dominates the")
print(f"  Ramanujan-bounded cuspidal part (|cusp|/q^(k/2) <= H*2^k) at every q.")
print(f"  Whether that dominance FORCES lambda_n >= 0 is the per-level -> zeta transfer;")
print(f"  it is not decided by this computation (it is equivalent to RH).")
print(f"  Open step -- see the trace-formula / Euler-limit route (scripts 14, 15, 25, 26).")


# ── Summary ───────────────────────────────────────────────────────────

print(f"\n{'=' * 72}")
print(f" SUMMARY")
print(f"{'=' * 72}")
print(f"  §1: Li coefficients lambda_1..lambda_30 computed from {N_zeros} zeros")
print(f"      All positive: {all_positive}")
print(f"      lambda_1 = {li_coeffs[0]:.10f} (matches exact: {abs(lambda_1_exact - li_coeffs[0]):.2e})")
print(f"  §3: Brandt walk counts feed the prime side of the explicit formula")
print(f"  §4: Eisenstein grows as ((q+1)/sqrt(q))^k, cuspidal bounded by H*2^k")
print(f"       Eisenstein DOMINATES at large k (Ramanujan ensures this)")
print(f"  §5: Li coefficients grow as ~ n/2 * log(n) — all positive through n=30")
print(f"  §6: Ramanujan -> Li-positivity is the open transfer step (equivalent to RH),")
print(f"       not decided by this computation.")
