#!/usr/bin/env sage
"""
Receipt 179: SPECTRAL DETERMINANT + THERMAL (Approaches A and D combined)

A. Ihara-type spectral determinant at each golden-pair prime.
   det(I - T₂u + 2u²I) factors into Eisenstein × cuspidal.
   Track the Liouville factor (1+p^{-s})^{-1} vs the Brandt determinant.

D. At each φ-closure prime, compare:
   - Liouville Euler factor: (1+p^{-s})^{-1}
   - Golden Euler factor: (1 - a_p·p^{-s} + p^{1-2s})^{-1}
   - Their ratio/product — is there a pattern?
   Also: thermal partition function Z(β) over commas at |S|=3.
"""

import math

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 179 — SPECTRAL DETERMINANT + THERMAL TEST")
    print("=" * 74)

    # === A. SPECTRAL DETERMINANT AT GOLDEN-PAIR PRIMES ===
    print("\n=== A. IHARA DETERMINANT AT GOLDEN-PAIR PRIMES ===\n")

    golden_primes = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]

    print("  %5s  %4s  %30s  %20s" %
          ("p", "dim", "det(I-T₂u+2u²I) at u=p^{-1}", "Liouville (1+1/p)^{-1}"))
    print("  " + "-" * 82)

    for p in golden_primes:
        B = BrandtModule(p)
        T2 = B.hecke_matrix(2)
        dim = T2.nrows()
        I_mat = matrix.identity(ZZ, dim)

        # Evaluate det(I - T₂·u + 2u²·I) at u = 1/p (i.e. u = p^{-1} at s=1)
        # This is det(I - T₂/p + 2/p²·I)
        u = QQ(1) / p
        M = I_mat - T2 * u + 2 * u**2 * I_mat
        det_val = float(M.det())

        # Liouville factor at s=1
        liouville = 1.0 / (1.0 + 1.0/p)

        # Eisenstein factor: (1-1/p)(1-p/p²) = (1-1/p)(1-1/p) = (1-1/p)²
        # Wait: Eisenstein eigenvalue of T₂ is q+1=3, so
        # (1 - 3u + 2u²) at u=1/p = 1 - 3/p + 2/p²
        eis_factor = 1.0 - 3.0/p + 2.0/p**2

        # Cuspidal part = det / eisenstein
        cusp_det = det_val / eis_factor if eis_factor != 0 else 0

        print("  %5d  %4d  %30.15f  %20.15f" %
              (p, dim, det_val, liouville))

    # === A2. DETAILED FACTORIZATION AT CASCADE PRIMES ===
    print("\n=== A2. EISENSTEIN × CUSPIDAL FACTORIZATION ===\n")

    print("  %5s  %15s  %15s  %15s  %15s" %
          ("p", "full det", "Eis factor", "cusp det", "Liouville"))
    print("  " + "-" * 68)

    for p in [23, 67, 107, 167]:
        B = BrandtModule(p)
        T2 = B.hecke_matrix(2)
        dim = T2.nrows()
        I_mat = matrix.identity(ZZ, dim)

        u = QQ(1) / p
        M = I_mat - T2 * u + 2 * u**2 * I_mat
        det_val = float(M.det())
        eis = 1.0 - 3.0/p + 2.0/p**2
        cusp = det_val / eis if eis != 0 else 0
        liou = 1.0 / (1.0 + 1.0/p)

        print("  %5d  %15.10f  %15.10f  %15.10f  %15.10f" %
              (p, det_val, eis, cusp, liou))

        # Also: what is Liouville / det? And Liouville / Eisenstein?
        print("         Liou/det = %.10f  Liou/Eis = %.10f  Liou/cusp = %.10f" %
              (liou/det_val if det_val != 0 else 0,
               liou/eis if eis != 0 else 0,
               liou/cusp if cusp != 0 else 0))

    # === D. CLOSURE PRIMES: LIOUVILLE vs GOLDEN EULER ===
    print("\n=== D. LIOUVILLE vs GOLDEN EULER AT φ-CLOSURE PRIMES ===\n")

    closure_data = {5: -1, 11: 0, 47: 7, 109: 2, 167: -1,
                    271: 12, 283: 24, 293: -10, 487: -15,
                    733: 18, 911: 43, 1021: 25}

    print("  %5s  %5s  %15s  %15s  %15s  %15s" %
          ("p", "a_p", "Liouville", "golden Euler", "ratio L/G", "product L×G"))
    print("  " + "-" * 75)

    for p, ap in sorted(closure_data.items()):
        # Liouville factor at s=1: (1+1/p)^{-1}
        liou = 1.0 / (1.0 + 1.0/p)
        # Golden Euler factor at s=1: (1 - a_p/p + 1/p)^{-1}
        gold = 1.0 / (1.0 - float(ap)/p + 1.0/p)
        ratio = liou / gold if gold != 0 else 0
        prod = liou * gold

        print("  %5d  %5d  %15.10f  %15.10f  %15.10f  %15.10f" %
              (p, ap, liou, gold, ratio, prod))

    # Check: is the ratio a known function of a_p?
    print("\n  Pattern check: ratio = Liouville/golden = (1-a_p/p+1/p)/(1+1/p)")
    print("  = (p - a_p + 1)/(p + 1)\n")

    print("  %5s  %5s  %15s  %15s" %
          ("p", "a_p", "(p-a_p+1)/(p+1)", "ratio (measured)"))
    print("  " + "-" * 45)

    for p, ap in sorted(closure_data.items()):
        formula = (p - ap + 1.0) / (p + 1.0)
        liou = 1.0 / (1.0 + 1.0/p)
        gold = 1.0 / (1.0 - float(ap)/p + 1.0/p)
        ratio = liou / gold
        print("  %5d  %5d  %15.10f  %15.10f" % (p, ap, formula, ratio))

    # === D2. THERMAL PARTITION FUNCTION ===
    print("\n=== D2. THERMAL PARTITION FUNCTION AT |S|=3 ===\n")

    LOG = [math.log(2), math.log(3), math.log(5)]
    U = 0.5

    # Enumerate commas at |S|=3, H=40
    commas = []
    H = 40
    for a in range(-int(H/LOG[0])-1, int(H/LOG[0])+2):
        ha = abs(a) * LOG[0]
        if ha > H: continue
        for b in range(-int(H/LOG[1])-1, int(H/LOG[1])+2):
            hab = ha + abs(b) * LOG[1]
            if hab > H: continue
            c_approx = -(a * LOG[0] + b * LOG[1]) / LOG[2]
            c = int(math.floor(c_approx + U / LOG[2]))
            lag = a * LOG[0] + b * LOG[1] + c * LOG[2]
            if lag > 0 and lag <= U:
                ht = hab + abs(c) * LOG[2]
                if ht <= H:
                    sign = 1 if (a + b + c) % 2 == 0 else -1
                    commas.append((ht, sign))
    commas.sort()
    N = len(commas)

    print("  N = %d commas at H=%d, |S|=3\n" % (N, H))

    # Z(β) = Σ e^{-β·h} · sign
    print("  %8s  %12s  %12s  %12s  %10s" %
          ("β", "Z(β)", "|Z(β)|", "Z_abs(β)", "|Z|/Z_abs"))
    print("  " + "-" * 58)

    for beta in [0.0, 0.01, 0.05, 0.1, 0.2, 0.5, 1.0, 2.0, 5.0]:
        Z = sum(math.exp(-beta * h) * s for h, s in commas)
        Z_abs = sum(math.exp(-beta * h) for h, s in commas)
        ratio = abs(Z) / Z_abs if Z_abs > 0 else 0
        print("  %8.2f  %12.4f  %12.4f  %12.4f  %10.6f" %
              (beta, Z, abs(Z), Z_abs, ratio))

    # The β=0 value is just D(H) = the unweighted signed sum
    D_H = sum(s for h, s in commas)
    print("\n  D(H) = Z(0) = %d (the unweighted comma discrepancy)" % D_H)
    print("  |D(H)|/N = %.6f" % (abs(D_H) / float(N)))

    # Check: does |Z(β)|/Z_abs(β) have a minimum (phase transition)?
    print("\n  Phase transition check: where does |Z|/Z_abs reach minimum?\n")
    min_ratio = 1.0
    min_beta = 0.0
    for i in range(200):
        beta = 0.01 * i
        Z = sum(math.exp(-beta * h) * s for h, s in commas)
        Z_abs = sum(math.exp(-beta * h) for h, s in commas)
        ratio = abs(Z) / Z_abs if Z_abs > 0 else 0
        if ratio < min_ratio:
            min_ratio = ratio
            min_beta = beta

    print("  Minimum |Z|/Z_abs = %.6f at β = %.2f" % (min_ratio, min_beta))
    if min_beta > 0:
        print("  This is the 'most cancelled' temperature.")
    else:
        print("  Minimum at β=0 means unweighted sum is already most cancelled.")

    print("\nDONE")
