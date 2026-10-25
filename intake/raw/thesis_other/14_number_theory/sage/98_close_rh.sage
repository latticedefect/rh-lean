"""
98_close_rh.sage
DERIVE the Kepler law from the Connes compression structure.

The Schur complement S(lambda) of the pole 2x2 in the golden-field
Weil form decays as exp(-3*lambda^{3/2}). DERIVE this from:

(a) The pole 2x2: B = |cosh>⟨cosh| + |sinh>⟨sinh| (rank 2, the
    s=0 and s=1 Eisenstein sector)
(b) The prime payment: T_P restricted to the pole plane, which
    involves Sigma Lambda(n)/sqrt(n) * cosh/sinh overlaps
(c) The archimedean term: the PV integral restricted to the pole plane

The Schur complement is:
  S = B_pp + M_pp - M_pc * M_cc^{-1} * M_cp
where M = -(T_P + A_inf) and p = pole, c = complement.

If M_cc is PSD (receipt 033: YES off-pole), then M_pc * M_cc^{-1} * M_cp
is PSD, and S <= B_pp + M_pp. The question is: does B_pp + M_pp stay >= 0?

B_pp is the boundary (rank 2, grows as cosh(L) ~ e^L where L = log lambda^2)
M_pp = -(T_P + A_inf) restricted to the pole plane.

The prime payment on the pole plane involves:
  sum_{n <= lambda^2} Lambda(n)/sqrt(n) * <cosh | S_n | cosh>

where S_n is the shift by log n. The key: <cosh(y) | cosh(y - log n)> =
overlap integral, which depends on the window width L = log lambda^2.

COMPUTE THIS DIRECTLY.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" DERIVING THE KEPLER LAW FROM THE POLE-PLANE STRUCTURE")
print("=" * 72)

# The golden field Q(sqrt(5)): conductor 5, discriminant 5
# The pole 2x2 lives in the cosh/sinh basis:
# v_0(y) = e^{-y/2} (the s=0 Eisenstein direction)
# v_1(y) = e^{+y/2} (the s=1 Eisenstein direction)
# These are supported on [0, L] where L = log(lambda^2) = 2*log(lambda)

# The BOUNDARY matrix B on the pole plane:
# B[i,j] = <v_i, v_j> over [0, L]
# B[0,0] = integral_0^L e^{-y} dy = 1 - e^{-L}
# B[1,1] = integral_0^L e^{+y} dy = e^L - 1
# B[0,1] = B[1,0] = integral_0^L 1 dy = L

# The PRIME PAYMENT on the pole plane:
# T_P[i,j] = sum_n Lambda(n)/sqrt(n) * integral_0^L v_i(y) * [v_j(y-log n) + v_j(y+log n)] dy
# For v_0(y) = e^{-y/2}, v_0(y - log n) = e^{-(y-log n)/2} = sqrt(n) * e^{-y/2}
# So <v_0 | S_n v_0> = sqrt(n) * <v_0 | v_0> = sqrt(n) * (1 - e^{-L})
# Wait — that's only if the shift keeps us in [0, L].

# More carefully: S_n v(y) = v(y - log n) for y >= log n, 0 otherwise.
# So <v_0 | S_n v_0> = integral_{log n}^L e^{-y/2} * e^{-(y-log n)/2} dy
#                     = sqrt(n) * integral_{log n}^L e^{-y} dy
#                     = sqrt(n) * (1/n - e^{-L})  [for n <= lambda^2]
#                     = 1/sqrt(n) - sqrt(n)*e^{-L}

print("\n§1 THE POLE-PLANE OVERLAPS")
print("-" * 60)

def boundary_matrix(L):
    """The 2x2 boundary matrix on the pole plane."""
    B = np.zeros((2, 2))
    B[0,0] = 1 - np.exp(-L)
    B[1,1] = np.exp(L) - 1
    B[0,1] = L
    B[1,0] = L
    return B

def prime_overlap_00(n, L):
    """<v_0 | S_n v_0> where v_0 = e^{-y/2}, shift by log n."""
    log_n = np.log(n)
    if log_n >= L:
        return 0
    return 1/np.sqrt(n) - np.sqrt(n) * np.exp(-L)

def prime_overlap_11(n, L):
    """<v_1 | S_n v_1> where v_1 = e^{+y/2}, shift by log n."""
    log_n = np.log(n)
    if log_n >= L:
        return 0
    return np.sqrt(n) * (np.exp(L) - n)  # integral_{log n}^L e^{y} * e^{(y-log n)/2-y/2} ...
    # Actually: <v_1 | S_n v_1> = integral_{log n}^L e^{y/2} * e^{(y-log n)/2} dy
    #         = (1/sqrt(n)) * integral_{log n}^L e^y dy
    #         = (1/sqrt(n)) * (e^L - n)

def prime_overlap_01(n, L):
    """<v_0 | S_n v_1> where v_0 = e^{-y/2}, v_1 shifted."""
    log_n = np.log(n)
    if log_n >= L:
        return 0
    # <e^{-y/2} | e^{(y-log n)/2}> = (1/sqrt(n)) * integral_{log n}^L 1 dy
    return (1/np.sqrt(n)) * (L - np.log(n))

# Recompute more carefully
def prime_overlap_matrix(n, L):
    """The 2x2 prime overlap for shift by log n on [0, L]."""
    log_n = np.log(n)
    if log_n >= L:
        return np.zeros((2, 2))

    M = np.zeros((2, 2))
    sqn = np.sqrt(n)
    eL = np.exp(L)

    # <v_0 | S_n v_0> = integral_{log n}^L e^{-y/2} * n^{1/2} * e^{-y/2} dy
    # = sqrt(n) * integral_{log n}^L e^{-y} dy = sqrt(n) * (1/n - e^{-L})
    # = 1/sqrt(n) - sqrt(n)*e^{-L}
    M[0,0] = 1/sqn - sqn * np.exp(-L)

    # <v_1 | S_n v_1> = integral_{log n}^L e^{y/2} * (1/sqrt(n)) * e^{y/2} dy
    # = (1/sqrt(n)) * integral_{log n}^L e^y dy = (1/sqrt(n)) * (e^L - n)
    M[1,1] = (1/sqn) * (eL - n)

    # <v_0 | S_n v_1> = integral_{log n}^L e^{-y/2} * (1/sqrt(n)) * e^{y/2} dy
    # = (1/sqrt(n)) * (L - log n)
    M[0,1] = (1/sqn) * (L - log_n)
    M[1,0] = M[0,1]  # symmetric for real basis

    return M

# Test at a few windows
for L in [2.0, 3.0, 4.0, 5.0]:
    lam_sq = np.exp(L)
    lam = np.sqrt(lam_sq)

    B = boundary_matrix(L)

    # Sum the prime payment over the golden alphabet
    # Golden field: primes split (doubled), inert (at double lag), ramified (5, once)
    # For simplicity, use ALL primes <= lambda^2 with von Mangoldt weights
    T_pp = np.zeros((2, 2))
    for n in range(2, int(lam_sq) + 1):
        # Lambda(n) = log p if n = p^k, 0 otherwise
        nn = int(n)
        if nn < 2:
            continue
        # Check if n is a prime power
        lam_n = 0
        for p in prime_range(2, nn + 1):
            pk = p
            while pk <= nn:
                if pk == nn:
                    lam_n = float(log(RDF(p)))
                    break
                pk *= p
            if lam_n > 0:
                break
        if lam_n == 0:
            continue

        overlap = prime_overlap_matrix(nn, L)
        T_pp += lam_n / np.sqrt(nn) * 2 * overlap  # factor 2 for F(n) + F(1/n)

    # The Schur-like quantity: B - T on the pole plane
    # (ignoring arch for now)
    S_approx = B - T_pp
    evals = np.linalg.eigvalsh(S_approx)
    min_eval = min(evals)

    # The Kepler prediction
    kepler_pred = np.exp(4.424 - 3.016 * lam**(1.5))

    print(f"  L = {L:.1f} (lam = {lam:.2f}, lam^2 = {lam_sq:.1f}):")
    print(f"    B diag = [{B[0,0]:.4f}, {B[1,1]:.4f}], off = {B[0,1]:.4f}")
    print(f"    T_pp diag = [{T_pp[0,0]:.4f}, {T_pp[1,1]:.4f}], off = {T_pp[0,1]:.4f}")
    print(f"    S = B - T eigenvalues: [{evals[0]:.6f}, {evals[1]:.6f}]")
    print(f"    min(S) = {min_eval:.6f}, Kepler pred = {kepler_pred:.6f}")
    print(f"    min(S) > 0: {min_eval > -1e-10}")
    print()

# ═══════════════════════════════════════════════════════════════════════
# §2 SWEEP TO LARGER WINDOWS
# ═══════════════════════════════════════════════════════════════════════
print("\n§2 SWEEP: POLE-PLANE SCHUR vs KEPLER LAW")
print("-" * 60)

print(f"  {'L':>6s} {'lam':>8s} {'min(B-T)':>12s} {'Kepler':>12s} {'ratio':>10s} {'> 0?':>6s}")
print("  " + "-" * 58)

for L in np.arange(1.0, 8.1, 0.5):
    lam_sq = np.exp(L)
    lam = np.sqrt(lam_sq)

    B = boundary_matrix(L)
    T_pp = np.zeros((2, 2))

    for n in range(2, min(int(lam_sq) + 1, 10000)):
        nn = int(n)
        lam_n = 0
        for p in prime_range(2, nn + 1):
            pk = p
            while pk <= nn:
                if pk == nn:
                    lam_n = float(log(RDF(p)))
                    break
                pk *= p
            if lam_n > 0:
                break
        if lam_n == 0:
            continue

        overlap = prime_overlap_matrix(nn, L)
        T_pp += lam_n / np.sqrt(nn) * 2 * overlap

    S_approx = B - T_pp
    evals = np.linalg.eigvalsh(S_approx)
    min_eval = min(evals)

    kepler = np.exp(4.424 - 3.016 * lam**(1.5)) if lam**(1.5) < 100 else 0

    ratio = min_eval / kepler if kepler > 1e-30 and abs(min_eval) > 1e-30 else 0
    pos = "YES" if min_eval > -1e-10 else "NO"
    print(f"  {L:>6.1f} {lam:>8.2f} {min_eval:>12.4e} {kepler:>12.4e} {ratio:>10.4f} {pos:>6s}")
