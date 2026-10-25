"""
99_prime_period_count.sage
Count how many periods of each prime fit in the window.
The prime p resonates at lags log p, 2 log p, 3 log p, ...
In window [0, L] where L = log(lambda^2), the count is floor(L / log p).

The TOTAL resonance count N(L) = sum_p floor(L / log p) is the number
of prime-power lags in the window — exactly the number of von Mangoldt
atoms the compression (034c/d) places.

Test: does N(L) track the Kepler law's decay?
The Schur S ~ exp(-3*lambda^{3/2}), so ln S ~ -3*lambda^{3/2}.
If N(L) controls the decay, then 3*lambda^{3/2} ~ f(N(L)) for some f.

OUTPUT: data only.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" PRIME PERIOD COUNTS IN THE WINDOW")
print("=" * 72)

# ═══════════════════════════════════════════════════════════════════════
# §1 PERIOD COUNTS
# ═══════════════════════════════════════════════════════════════════════
print("\n§1 NUMBER OF PRIME-POWER LAGS IN WINDOW [0, L]")
print("-" * 60)

print(f"  {'L':>6s} {'lam':>8s} {'lam^2':>8s} {'N(L)':>6s} {'primes':>8s} {'3*lam^1.5':>10s} {'N/3lam^1.5':>10s}")
print("  " + "-" * 60)

for L in np.arange(0.5, 10.1, 0.5):
    lam_sq = np.exp(L)
    lam = np.sqrt(lam_sq)

    # Count prime-power lags in [0, L]
    N_total = 0
    n_primes = 0
    for p in prime_range(2, int(lam_sq) + 10):
        log_p = float(log(RDF(p)))
        if log_p > L:
            break
        n_primes += 1
        # Count powers: floor(L / log p)
        k = int(L / log_p)
        N_total += k

    kepler = 3 * lam**(1.5)
    ratio = float(N_total) / kepler if kepler > 0.01 else 0

    print(f"  {L:>6.1f} {lam:>8.2f} {lam_sq:>8.1f} {N_total:>6d} {n_primes:>8d} {kepler:>10.2f} {ratio:>10.4f}")

# ═══════════════════════════════════════════════════════════════════════
# §2 THE MERTENS SUM — THE WEIGHTED COUNT
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§2 MERTENS-WEIGHTED PERIOD COUNT: sum Lambda(n)/sqrt(n)")
print("-" * 60)

print(f"  {'L':>6s} {'lam':>8s} {'M(L)':>12s} {'3*lam^1.5':>10s} {'M/3l^1.5':>10s} {'2*M':>10s}")
print("  " + "-" * 58)

for L in np.arange(0.5, 10.1, 0.5):
    lam_sq = np.exp(L)
    lam = np.sqrt(lam_sq)

    # Mertens sum: sum_{p^k <= lam^2} Lambda(p^k) / sqrt(p^k)
    # = sum_p log(p) * sum_{k: k*log p <= L} p^{-k/2}
    M = 0.0
    for p in prime_range(2, int(lam_sq) + 10):
        log_p = float(log(RDF(p)))
        if log_p > L:
            break
        k = 1
        while k * log_p <= L:
            M += log_p / float(p)**(k/2.0)
            k += 1

    kepler = 3 * lam**(1.5)
    ratio = M / kepler if kepler > 0.01 else 0
    print(f"  {L:>6.1f} {lam:>8.2f} {M:>12.4f} {kepler:>10.2f} {ratio:>10.4f} {2*M:>10.4f}")

# ═══════════════════════════════════════════════════════════════════════
# §3 THE CHEBYSHEV FUNCTION PSI(x) vs THE KEPLER LAW
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§3 CHEBYSHEV psi(x) = sum_{n<=x} Lambda(n) vs THE WINDOW")
print("-" * 60)

# psi(x) ~ x by PNT. In the window x = lambda^2 = exp(L):
# psi(lambda^2) ~ lambda^2 = exp(L)
# But the WEIGHTED sum (divided by sqrt(n)) is the Mertens sum above.
# The UNWEIGHTED sum is psi itself.

print(f"  {'lam^2':>8s} {'psi(lam^2)':>12s} {'lam^2':>10s} {'psi/lam^2':>10s} {'sqrt(lam^2)':>12s} {'psi/sqrt':>10s}")
print("  " + "-" * 64)

for lam_sq_int in [4, 10, 25, 50, 100, 200, 500, 1000, 2000, 5000, 10000]:
    psi_val = sum(float(log(RDF(p))) * int(float(log(RDF(lam_sq_int))) / float(log(RDF(p))))
                  for p in prime_range(2, lam_sq_int + 1))
    ratio1 = psi_val / lam_sq_int
    sqrt_val = np.sqrt(lam_sq_int)
    ratio2 = psi_val / sqrt_val
    print(f"  {lam_sq_int:>8d} {psi_val:>12.2f} {lam_sq_int:>10d} {ratio1:>10.4f} {sqrt_val:>12.4f} {ratio2:>10.4f}")

# ═══════════════════════════════════════════════════════════════════════
# §4 THE KEY RATIO: MERTENS / BOUNDARY
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§4 MERTENS SUM vs BOUNDARY GROWTH")
print("-" * 60)

# The boundary grows as e^L (the cosh part of the pole plane).
# The Mertens sum grows as sum Lambda(n)/sqrt(n) ~ 2*sqrt(lam^2) = 2*lam
# (by PNT: sum_{n<=x} Lambda(n)/sqrt(n) ~ 2*sqrt(x))
# The RATIO: Mertens / boundary = 2*lam / e^L = 2*lam / lam^2 = 2/lam

# But the Kepler law says S ~ exp(-3*lam^{3/2}).
# And S = boundary - Mertens (roughly).
# If boundary ~ e^L ~ lam^2 and Mertens ~ 2*lam, then
# S ~ lam^2 - 2*lam = lam(lam - 2) — polynomial, not Kepler.

# So the Kepler law is NOT just boundary minus Mertens.
# The exponential decay comes from the CANCELLATION structure,
# not from the raw sizes.

print(f"  {'lam':>8s} {'e^L':>12s} {'Mertens':>12s} {'M/e^L':>10s} {'2/lam':>10s}")
print("  " + "-" * 56)

for L in np.arange(1.0, 8.1, 0.5):
    lam_sq = np.exp(L)
    lam = np.sqrt(lam_sq)

    eL = np.exp(L)

    M = 0.0
    for p in prime_range(2, int(lam_sq) + 10):
        log_p = float(log(RDF(p)))
        if log_p > L:
            break
        k = 1
        while k * log_p <= L:
            M += log_p / float(p)**(k/2.0)
            k += 1

    ratio = M / eL if eL > 0 else 0
    two_over_lam = 2.0 / lam

    print(f"  {lam:>8.2f} {eL:>12.2f} {M:>12.4f} {ratio:>10.6f} {two_over_lam:>10.6f}")

# ═══════════════════════════════════════════════════════════════════════
# §5 WHAT THE SPIRAL PICTURE SAYS
# ═══════════════════════════════════════════════════════════════════════
print("\n\n§5 THE SPIRAL WINDING COUNT PER COLOR PLANE")
print("-" * 60)

# Each color plane carries the spiral. The total winding at radius lambda
# is the number of prime periods that fit: N(L) = sum_p floor(L/log p).
# Divided by 3 (three color planes): N(L)/3 = windings per color.
# The Kepler law says the decay is 3 * lambda^{3/2} = total orbital cost.
# So: total orbital cost = 3 * lambda^{3/2} should equal or track N(L)?

print(f"  {'lam':>8s} {'N(L)':>8s} {'N/3':>8s} {'lam^1.5':>10s} {'N/3 / lam^1.5':>14s}")
print("  " + "-" * 52)

for L in np.arange(1.0, 8.1, 0.5):
    lam_sq = np.exp(L)
    lam = np.sqrt(lam_sq)

    N_total = 0
    for p in prime_range(2, int(lam_sq) + 10):
        log_p = float(log(RDF(p)))
        if log_p > L:
            break
        k = int(L / log_p)
        N_total += k

    per_color = float(N_total) / 3.0
    lam15 = lam**(1.5)
    ratio = per_color / lam15 if lam15 > 0.01 else 0

    print(f"  {lam:>8.2f} {N_total:>8d} {per_color:>8.1f} {lam15:>10.2f} {ratio:>14.4f}")
