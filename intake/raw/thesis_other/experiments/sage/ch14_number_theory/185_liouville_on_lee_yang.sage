#!/usr/bin/env sage
"""
Receipt 185: LIOUVILLE EVALUATION ON THE LEE-YANG CIRCLE

The Liouville series at s evaluates Z_p at q = -p^{-s}.
At s = 1/2: q = -1/√p. For p=2: |q| = 1/√2 = the Lee-Yang
zero radius from receipt 184. Exactly on the phase boundary.

For p > 2: |q| = 1/√p < 1/√2 — inside the circle (stable).

RH = no zeros for Re(s) > 1/2 = the product ∏ Z_p(-p^{-s})
is zero-free inside the Lee-Yang circle.

TESTS:
  A. |q| = 1/√p at s = 1/2 vs the Lee-Yang radii from 184
  B. Z_p(-1/√p) at each cascade level — is it nonzero?
  C. Z_p(-p^{-s}) on the critical line s = 1/2 + it
  D. The product ∏ Z_p on the critical line vs off it
"""

import math, cmath
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)

def compute_level(p):
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    eigs = sorted([float(e) for e in T2.eigenvalues()], reverse=True)
    dim = len(eigs)

    def Z(q):
        try:
            return sum(1.0 / (1.0 - q * e) for e in eigs)
        except (ZeroDivisionError, OverflowError):
            return complex(float('nan'), float('nan'))

    # A. Liouville q at s = 1/2
    q_half = -1.0 / math.sqrt(p)
    Z_half = Z(q_half)

    # B. Z on the critical line s = 1/2 + it
    crit_line = []
    for t in [0, 5, 10, 14.134, 20, 25]:
        s = complex(0.5, t)
        q = -complex(p)**(-s)
        Zval = Z(q)
        crit_line.append({
            't': float(t), 'q_abs': float(abs(q)),
            'Z_abs': float(abs(Zval)), 'Z_re': float(Zval.real)
        })

    # C. Z off the critical line: s = 0.6 + it and s = 0.4 + it
    off_right = []
    off_left = []
    for t in [0, 14.134]:
        s_r = complex(0.6, t)
        s_l = complex(0.4, t)
        q_r = -complex(p)**(-s_r)
        q_l = -complex(p)**(-s_l)
        off_right.append({'t': float(t), 'q_abs': float(abs(q_r)),
                         'Z_abs': float(abs(Z(q_r)))})
        off_left.append({'t': float(t), 'q_abs': float(abs(q_l)),
                        'Z_abs': float(abs(Z(q_l)))})

    return {
        'p': int(p), 'dim': int(dim),
        'q_half': float(q_half), 'Z_half': float(Z_half),
        'gap': float(eigs[0] - eigs[1]) if len(eigs) > 1 else 0.0,
        'crit_line': crit_line,
        'off_right': off_right,
        'off_left': off_left,
    }


if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 185 — LIOUVILLE ON THE LEE-YANG CIRCLE (NCPU=%d)" % NCPU)
    print("=" * 74)

    primes_list = [3, 5, 7, 11, 13, 17, 19, 23, 29, 67, 107, 167]

    with Pool(NCPU) as pool:
        results = pool.map(compute_level, primes_list)

    # === A. LIOUVILLE q vs LEE-YANG RADIUS ===
    print("\n=== A. q = -1/√p AT s=1/2 vs LEE-YANG RADIUS 1/√2 ===\n")

    print("  %5s  %4s  %10s  %10s  %10s  %12s" %
          ("p", "dim", "q=-1/√p", "|q|", "1/√2", "Z_p(q)"))
    print("  " + "-" * 55)

    for r in results:
        print("  %5d  %4d  %10.6f  %10.6f  %10.6f  %12.6f" %
              (r['p'], r['dim'], r['q_half'], abs(r['q_half']),
               1/math.sqrt(2), r['Z_half']))

    # === B. Z ON THE CRITICAL LINE s = 1/2 + it ===
    print("\n=== B. |Z_p(-p^{-s})| ON THE CRITICAL LINE s = 1/2 + it ===\n")

    print("  %5s  %4s" + "".join("  %8s" % ("t=%.1f" % t)
          for t in [0, 5, 10, 14.134, 20, 25]))
    print("  " + "-" * 62)

    for r in results:
        row = "  %5d  %4d" % (r['p'], r['dim'])
        for cl in r['crit_line']:
            row += "  %8.4f" % cl['Z_abs']
        print(row)

    # === C. CRITICAL vs OFF-CRITICAL ===
    print("\n=== C. |Z_p| AT s=0.4 vs s=0.5 vs s=0.6 (t=0 and t=14.134) ===\n")

    print("  %5s  %12s  %12s  %12s  %12s  %12s  %12s" %
          ("p", "|Z| s=.4,t=0", "|Z| s=.5,t=0", "|Z| s=.6,t=0",
           "|Z| s=.4,t=γ₁", "|Z| s=.5,t=γ₁", "|Z| s=.6,t=γ₁"))
    print("  " + "-" * 80)

    for r in results:
        z_half_0 = r['crit_line'][0]['Z_abs']
        z_half_g = r['crit_line'][3]['Z_abs']  # t=14.134
        z_left_0 = r['off_left'][0]['Z_abs']
        z_left_g = r['off_left'][1]['Z_abs']
        z_right_0 = r['off_right'][0]['Z_abs']
        z_right_g = r['off_right'][1]['Z_abs']
        print("  %5d  %12.6f  %12.6f  %12.6f  %12.6f  %12.6f  %12.6f" %
              (r['p'], z_left_0, z_half_0, z_right_0,
               z_left_g, z_half_g, z_right_g))

    # === D. PRODUCT OF Z_p ACROSS SMALL PRIMES ===
    print("\n=== D. PRODUCT ∏ Z_p(-p^{-s}) FOR p ≤ 29 ===\n")

    small_results = [r for r in results if r['p'] <= 29]

    for label, crit_idx, off_idx in [("t=0", 0, 0), ("t=γ₁=14.134", 3, 1)]:
        prod_half = 1.0
        prod_right = 1.0
        prod_left = 1.0
        for r in small_results:
            prod_half *= r['crit_line'][crit_idx]['Z_abs']
            prod_right *= r['off_right'][off_idx]['Z_abs']
            prod_left *= r['off_left'][off_idx]['Z_abs']

        print("  %s:" % label)
        print("    ∏|Z_p| at s=0.4: %.6f" % prod_left)
        print("    ∏|Z_p| at s=0.5: %.6f" % prod_half)
        print("    ∏|Z_p| at s=0.6: %.6f" % prod_right)
        print()

    print("DONE")
