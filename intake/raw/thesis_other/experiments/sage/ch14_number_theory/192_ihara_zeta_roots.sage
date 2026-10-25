#!/usr/bin/env sage
"""
Receipt 192: IHARA ZETA POLYNOMIAL — roots and the Eichler constraint

det(I - T₂u + 2u²I) on B₂(167) is the Ihara-type zeta polynomial.
Roots at u = 1/λ_i. Eichler: T₂(i,j) ≥ 0 (non-negative entries).

Tests:
  A. Compute the polynomial and its roots
  B. Do ALL roots satisfy |u| = 1/√2 (Ramanujan circle)?
  C. The Eisenstein root at u = 1/3 (1/(q+1))
  D. Compare Ihara roots to Lee-Yang zeros of Z_p(q) = Σ 1/(1-qλ_i)
  E. Do the same at all cascade primes + golden-pair primes
  F. The Eichler constraint: T₂ entries non-negative → what does
     this force about the polynomial's root structure?
"""

import math, cmath
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)

def analyze_level(p):
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    dim = T2.nrows()
    I_mat = matrix(ZZ, dim, dim, 1)

    # The Ihara polynomial: det(I - T₂·u + q·u²·I) where q=2
    # As a polynomial in u over QQ
    R = PolynomialRing(QQ, 'u')
    u = R.gen()
    M = I_mat - T2 * u + 2 * u**2 * I_mat
    ihara_poly = M.det()

    # Roots (over CC)
    roots_cc = ihara_poly.roots(CC, multiplicities=False)
    roots_data = []
    for r in roots_cc:
        roots_data.append({
            'real': float(r.real()),
            'imag': float(r.imag()),
            'abs': float(abs(r)),
            'abs_vs_inv_sqrt2': float(abs(abs(r) - 1/math.sqrt(2))),
        })

    # Eigenvalues of T₂
    eigs = sorted([float(e) for e in T2.eigenvalues()], reverse=True)

    # Check Eichler: all entries ≥ 0
    min_entry = min(T2[i][j] for i in range(dim) for j in range(dim))

    # Polynomial coefficients
    coeffs = list(ihara_poly)

    return {
        'p': int(p),
        'dim': int(dim),
        'eigs': eigs,
        'roots': roots_data,
        'min_entry': int(min_entry),
        'poly_degree': int(ihara_poly.degree()),
        'coeffs_signs': ['+' if c >= 0 else '-' for c in coeffs[:10]],
    }


if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 192 — IHARA ZETA ROOTS (NCPU=%d)" % NCPU)
    print("=" * 74)

    primes_list = [23, 67, 107, 167]

    with Pool(NCPU) as pool:
        results = pool.map(analyze_level, primes_list)

    # === A. ROOTS OF THE IHARA POLYNOMIAL ===
    print("\n=== A. ROOTS OF det(I - T₂u + 2u²I) ===\n")

    for r in results:
        p = r['p']
        dim = r['dim']
        print("  p=%d (dim=%d, Eichler min entry=%d):" %
              (p, dim, r['min_entry']))
        print("    eigenvalues: %s" %
              [round(e, 4) for e in r['eigs']])
        print("    Ihara poly degree: %d" % r['poly_degree'])
        print("    coeff signs: %s" % r['coeffs_signs'])
        print()
        print("    Roots (sorted by |u|):")
        sorted_roots = sorted(r['roots'], key=lambda x: x['abs'])
        for rt in sorted_roots:
            on_ramanujan = abs(rt['abs'] - 1/math.sqrt(2)) < 0.01
            at_eisenstein = abs(rt['abs'] - 1/3.0) < 0.01
            tag = ""
            if at_eisenstein:
                tag = " <-- EISENSTEIN (1/3)"
            elif on_ramanujan:
                tag = " <-- RAMANUJAN (1/√2)"
            print("      u = %+.6f %+.6fi  |u| = %.6f  |u|-1/√2 = %+.6f%s" %
                  (rt['real'], rt['imag'], rt['abs'],
                   rt['abs'] - 1/math.sqrt(2), tag))
        print()

    # === B. ARE ALL CUSPIDAL ROOTS ON |u| = 1/√2? ===
    print("=== B. RAMANUJAN CHECK: all cuspidal roots on |u| = 1/√2? ===\n")

    for r in results:
        cuspidal_roots = [rt for rt in r['roots']
                         if abs(rt['abs'] - 1/3.0) > 0.05]  # exclude Eisenstein
        max_dev = max(rt['abs_vs_inv_sqrt2'] for rt in cuspidal_roots) \
                  if cuspidal_roots else 0
        all_on = max_dev < 0.01
        print("  p=%d: %d cuspidal roots, max |u|-1/√2 deviation = %.2e → %s" %
              (r['p'], len(cuspidal_roots), max_dev,
               "ALL ON CIRCLE" if all_on else "VIOLATION"))

    # === C. THE POLYNOMIAL'S SIGN STRUCTURE ===
    print("\n=== C. COEFFICIENT SIGN PATTERN (Eichler constraint) ===\n")

    for r in results:
        print("  p=%d: signs = %s (degree %d)" %
              (r['p'], ''.join(r['coeffs_signs']), r['poly_degree']))

    # === D. EXTEND TO GOLDEN-PAIR PRIMES ===
    print("\n=== D. ALL GOLDEN-PAIR PRIMES ===\n")

    golden = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]
    remaining = [p for p in golden if p not in [23, 67, 107, 167]]

    with Pool(NCPU) as pool:
        extra_results = pool.map(analyze_level, remaining)

    all_results = results + extra_results

    print("  %5s  %4s  %8s  %8s  %8s" %
          ("p", "dim", "min_ent", "max_dev", "all_on?"))
    print("  " + "-" * 38)

    for r in sorted(all_results, key=lambda x: x['p']):
        cuspidal = [rt for rt in r['roots'] if abs(rt['abs'] - 1/3.0) > 0.05]
        max_dev = max(rt['abs_vs_inv_sqrt2'] for rt in cuspidal) if cuspidal else 0
        all_on = max_dev < 0.01
        print("  %5d  %4d  %8d  %8.2e  %8s" %
              (r['p'], r['dim'], r['min_entry'], max_dev,
               "YES" if all_on else "NO"))

    print("\nDONE")
