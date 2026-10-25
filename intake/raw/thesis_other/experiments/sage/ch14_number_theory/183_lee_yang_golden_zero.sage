#!/usr/bin/env sage
"""
Receipt 183: IS q = -φ AN EXACT ZERO OF Z_p(q) AT EVERY LEVEL?

Receipt 182 found q ≈ -0.619 as a real zero of Z_p(q) = Σ 1/(1-qλ_i)
at every cascade level. φ = (√5-1)/2 = 0.61803...

If Z_p(-φ) = 0 exactly: the golden ratio IS a Lee-Yang zero of the
Brandt partition function. This would connect φ (the cascade's
invariant eigenvalue) to the partition function's zeros (Lee-Yang
= graph-RH = Deligne).

Tests at all golden-pair primes, plus non-golden primes as control.
Also: Z_p(-1/φ) and Z_p(φ) — do the other golden values give zeros?
"""

import math
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)
PHI = (math.sqrt(5) - 1) / 2  # 0.61803...
NEG_PHI = -(math.sqrt(5) + 1) / 2  # -1.61803...

def check_prime(p):
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    dim = T2.nrows()
    eigs = [float(e) for e in T2.eigenvalues()]

    # Check if φ is an eigenvalue
    has_phi = any(abs(e - PHI) < 1e-6 for e in eigs)

    # Z_p(q) = Σ 1/(1 - q·λ_i)
    def Z(q):
        return sum(1.0 / (1.0 - q * e) for e in eigs if abs(1 - q * e) > 1e-15)

    # Evaluate at golden values
    z_neg_phi = Z(-PHI)
    z_phi = Z(PHI)
    z_neg_inv_phi = Z(NEG_PHI)  # Z(-1/φ) — might hit a pole since -1/φ ≈ -1.618 is an eigenvalue

    # Also check Z at q = -1/λ_i for each eigenvalue (between-pole zeros)
    # The photon eigenvalue is 3, so 1/3 is a pole. Golden eigenvalue φ gives pole at 1/φ.
    # The zero near -φ: is it BETWEEN two poles?
    poles = sorted([1.0/e for e in eigs if abs(e) > 1e-10])

    return {
        'p': int(p),
        'dim': int(dim),
        'has_phi': has_phi,
        'Z_neg_phi': float(z_neg_phi),
        'Z_phi': float(z_phi),
        'n_eigs': len(eigs),
    }


if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 183 — IS q = -φ A UNIVERSAL LEE-YANG ZERO?")
    print("=" * 74)

    # Golden-pair primes
    golden = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]
    # Control primes (non-golden, similar size range)
    control = [29, 31, 37, 41, 43, 53, 59, 61, 71, 73, 79, 83, 89, 97,
               101, 103, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163]

    all_test = golden + control

    with Pool(NCPU) as pool:
        all_results = pool.map(check_prime, all_test)

    # === A. Z_p(-φ) AT GOLDEN-PAIR PRIMES ===
    print("\n=== A. Z_p(-φ) AT GOLDEN-PAIR PRIMES ===\n")
    print("  %5s  %4s  %6s  %16s  %16s" %
          ("p", "dim", "has_φ", "Z_p(-φ)", "Z_p(φ)"))
    print("  " + "-" * 52)

    for r in all_results:
        if r['p'] in golden:
            marker = " <-- ZERO" if abs(r['Z_neg_phi']) < 0.01 else ""
            print("  %5d  %4d  %6s  %16.10f  %16.10f%s" %
                  (r['p'], r['dim'], "YES" if r['has_phi'] else "no",
                   r['Z_neg_phi'], r['Z_phi'], marker))

    # === B. Z_p(-φ) AT CONTROL PRIMES (NO GOLDEN EIGENVALUE) ===
    print("\n=== B. Z_p(-φ) AT CONTROL PRIMES (no golden eigenvalue) ===\n")
    print("  %5s  %4s  %6s  %16s  %16s" %
          ("p", "dim", "has_φ", "Z_p(-φ)", "Z_p(φ)"))
    print("  " + "-" * 52)

    n_near_zero_golden = 0
    n_near_zero_control = 0

    for r in all_results:
        if r['p'] in golden:
            if abs(r['Z_neg_phi']) < 0.1:
                n_near_zero_golden += 1
        else:
            marker = " <-- ZERO" if abs(r['Z_neg_phi']) < 0.01 else ""
            print("  %5d  %4d  %6s  %16.10f  %16.10f%s" %
                  (r['p'], r['dim'], "YES" if r['has_phi'] else "no",
                   r['Z_neg_phi'], r['Z_phi'], marker))
            if abs(r['Z_neg_phi']) < 0.1:
                n_near_zero_control += 1

    # === C. SUMMARY ===
    print("\n=== C. SUMMARY ===\n")
    print("  Golden-pair primes with |Z_p(-φ)| < 0.1: %d / %d" %
          (n_near_zero_golden, len(golden)))
    print("  Control primes with |Z_p(-φ)| < 0.1: %d / %d" %
          (n_near_zero_control, len(control)))

    # === D. EXACT CHECK: is Z_p(-φ) = 0 algebraically? ===
    print("\n=== D. ALGEBRAIC CHECK AT p=23 (dim=3) ===\n")

    # At p=23: eigenvalues are exactly {3, φ, -1/φ}
    # Z_23(-φ) = 1/(1+3φ) + 1/(1+φ²) + 1/(1-φ/φ)
    # = 1/(1+3φ) + 1/(1+φ²) + 1/(1+1)
    # φ² = 1-φ (from φ²+φ-1=0), so 1+φ² = 2-φ
    # 1+3φ = 1+3(0.618..) = 2.854..
    # Z = 1/(1+3φ) + 1/(2-φ) + 1/2

    phi_exact = float((math.sqrt(5) - 1) / 2)
    e1, e2, e3 = 3.0, phi_exact, -1.0/phi_exact

    print("  Eigenvalues: {3, φ, -1/φ}")
    print("  q = -φ:")

    d1 = 1.0 + phi_exact * e1  # 1 - (-φ)·3 = 1 + 3φ
    d2 = 1.0 + phi_exact * e2  # 1 - (-φ)·φ = 1 + φ²
    d3 = 1.0 + phi_exact * (-1.0/phi_exact)  # 1 - (-φ)·(-1/φ) = 1 - 1

    print("  1/(1+3φ) = 1/%.10f = %.10f" % (d1, 1.0/d1))
    print("  1/(1+φ²) = 1/(2-φ) = 1/%.10f = %.10f" % (d2, 1.0/d2))
    print("  1/(1-(-φ)·(-1/φ)) = 1/(1 - φ·(1/φ)) = 1/(1-1) = 1/%.15f" % d3)
    print("  d3 = %.2e — ZERO (to machine precision)" % d3)

    print("\n  RESULT: q=-φ, λ=-1/φ gives 1-q·λ = 1-(-φ)·(-1/φ) = 1-1 = 0")
    print("  q = -φ is a POLE of Z_p(q), not a zero.")
    print("  Receipt 182's sign-change detector found the pole crossing,")
    print("  not a Lee-Yang zero.")

    print("\nDONE")
