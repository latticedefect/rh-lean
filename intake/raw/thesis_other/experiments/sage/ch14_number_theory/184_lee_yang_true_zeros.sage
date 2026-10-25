#!/usr/bin/env sage
"""
Receipt 184: TRUE LEE-YANG ZEROS of Z_p(q) = Σ 1/(1-q·λ_i)

183 showed q=-φ is a POLE (not a zero). Now find the ACTUAL zeros
on the real line, excluding pole crossings. A true zero has Z
changing sign WITHOUT a pole in between.

Also: find complex zeros on circles |q| = r.
"""

import math
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)

def find_zeros(p):
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    dim = T2.nrows()
    eigs = sorted([float(e) for e in T2.eigenvalues()], reverse=True)

    # Poles at q = 1/λ_i
    poles = sorted([1.0/e for e in eigs if abs(e) > 1e-10])

    def Z(q):
        try:
            return sum(1.0 / (1.0 - q * e) for e in eigs)
        except (ZeroDivisionError, OverflowError):
            return float('nan')

    # Find TRUE real zeros: Z changes sign and no pole in between
    true_zeros = []
    N = 10000
    q_min, q_max = -3.0, 3.0
    prev_q = q_min
    prev_Z = Z(prev_q)

    for j in range(1, N+1):
        q = q_min + (q_max - q_min) * j / N
        cur_Z = Z(q)

        if math.isnan(prev_Z) or math.isnan(cur_Z):
            prev_q, prev_Z = q, cur_Z
            continue

        if prev_Z * cur_Z < 0:
            # Sign change — but is there a pole between prev_q and q?
            has_pole = any(prev_q < pole < q or q < pole < prev_q
                          for pole in poles)
            if not has_pole:
                # Bisect to find exact zero
                a, b = prev_q, q
                for _ in range(50):
                    m = (a + b) / 2
                    zm = Z(m)
                    if math.isnan(zm):
                        break
                    if Z(a) * zm < 0:
                        b = m
                    else:
                        a = m
                true_zeros.append(float((a + b) / 2))

        prev_q, prev_Z = q, cur_Z

    # Complex zeros on circles
    circle_data = []
    for r in [0.3, 0.35, 0.4, 0.5, 0.6, 0.7, 0.8, 1.0]:
        zeros_on_circle = []
        N_theta = 4000
        prev_re = None
        for j in range(N_theta + 1):
            theta = 2 * math.pi * j / N_theta
            q = complex(r * math.cos(theta), r * math.sin(theta))
            try:
                Zval = sum(1.0 / (1.0 - q * e) for e in eigs)
            except (ZeroDivisionError, OverflowError):
                prev_re = None
                continue
            cur_re = Zval.real
            if prev_re is not None and prev_re * cur_re < 0:
                zeros_on_circle.append(float(theta / math.pi))
            prev_re = cur_re

        circle_data.append({'r': float(r), 'n_sign_changes': len(zeros_on_circle),
                           'theta_pi': zeros_on_circle[:6]})

    return {
        'p': int(p), 'dim': int(dim),
        'n_poles': len(poles),
        'true_zeros': true_zeros,
        'n_true_zeros': len(true_zeros),
        'poles_sorted': [round(q, 6) for q in poles[:8]],
        'circle_data': circle_data,
        'gap': float(eigs[0] - eigs[1]),
    }


if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 184 — TRUE LEE-YANG ZEROS (NCPU=%d)" % NCPU)
    print("=" * 74)

    primes_list = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]

    with Pool(NCPU) as pool:
        results = pool.map(find_zeros, primes_list)

    # === A. TRUE REAL ZEROS ===
    print("\n=== A. TRUE REAL ZEROS (sign changes without intervening poles) ===\n")

    for r in results:
        print("  p=%d (dim=%d, gap=%.4f):" % (r['p'], r['dim'], r['gap']))
        print("    poles: %s" % r['poles_sorted'])
        print("    true zeros: %d found: %s" %
              (r['n_true_zeros'],
               [round(z, 6) for z in r['true_zeros'][:10]]))
        print()

    # === B. ZERO COUNT SCALING ===
    print("=== B. ZERO COUNT vs DIM ===\n")

    print("  %5s  %4s  %8s  %8s  %8s" %
          ("p", "dim", "n_poles", "n_zeros", "zeros/dim"))
    print("  " + "-" * 38)

    for r in results:
        ratio = float(r['n_true_zeros']) / r['dim'] if r['dim'] > 0 else 0
        print("  %5d  %4d  %8d  %8d  %8.4f" %
              (r['p'], r['dim'], r['n_poles'], r['n_true_zeros'], ratio))

    # === C. COMPLEX ZEROS ON CIRCLES ===
    print("\n=== C. SIGN CHANGES OF Re(Z) ON |q| = r (= complex zeros) ===\n")

    for r in results[:4]:  # cascade only
        print("  p=%d (dim=%d):" % (r['p'], r['dim']))
        for cd in r['circle_data']:
            print("    |q|=%.2f: %d sign changes%s" %
                  (cd['r'], cd['n_sign_changes'],
                   "  at θ/π = %s" % [round(t, 3) for t in cd['theta_pi'][:4]]
                   if cd['n_sign_changes'] > 0 else ""))
        print()

    # === D. DO THE ZEROS CLUSTER ON A CIRCLE? ===
    print("=== D. WHICH RADIUS HAS THE MOST ZEROS? ===\n")

    print("  %5s  %4s  %6s  %6s  %6s  %6s  %6s  %6s  %6s  %6s" %
          ("p", "dim", "r=0.3", "r=.35", "r=0.4", "r=0.5",
           "r=0.6", "r=0.7", "r=0.8", "r=1.0"))
    print("  " + "-" * 62)

    for r in results:
        row = "  %5d  %4d" % (r['p'], r['dim'])
        for cd in r['circle_data']:
            row += "  %6d" % cd['n_sign_changes']
        print(row)

    print("\nDONE")
