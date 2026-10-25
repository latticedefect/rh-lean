#!/usr/bin/env sage
"""
Receipt 169: Bottleneck / scaling test for RH.

Compute max|D|, N (comma count), and various normalizations at
|S|=2 through 6 at multiple heights. Let the data speak.

No prebaked conclusions. Just the numbers.
"""

import math, json, os

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 169 — BOTTLENECK / SCALING EXPLORATION")
    print("=" * 72)

    LOG_P = {2: math.log(2), 3: math.log(3), 5: math.log(5),
             7: math.log(7), 11: math.log(11), 13: math.log(13)}
    first_primes = [2, 3, 5, 7, 11, 13]
    U = 0.5

    def enumerate_commas(primes_S, H_max, a_range):
        """Enumerate all commas for prime set S up to height H_max."""
        k = len(primes_S)
        lp = [LOG_P[p] for p in primes_S]
        commas = []

        def rec(depth, partial_a, partial_lag, partial_ht):
            if depth == k - 1:
                last_lp = lp[depth]
                c_val = int(math.floor(-partial_lag / last_lp + U / last_lp))
                actual_lag = partial_lag + c_val * last_lp
                if actual_lag > 0 and actual_lag <= U:
                    ht = partial_ht + abs(c_val) * last_lp
                    if ht <= H_max:
                        avec = partial_a + [c_val]
                        sign = 1 if sum(avec) % 2 == 0 else -1
                        commas.append((ht, int(sign)))
                return
            for a in range(-a_range, a_range + 1):
                new_ht = partial_ht + abs(a) * lp[depth]
                if new_ht <= H_max:
                    rec(depth + 1, partial_a + [a],
                        partial_lag + a * lp[depth], new_ht)

        rec(0, [], 0.0, 0.0)
        commas.sort()
        return commas

    # === A. FULL SCAN: |S|=2 at many heights ===
    print("\n=== A. |S|=2 AT MULTIPLE HEIGHTS ===\n")
    print("  %6s  %8s  %6s  %10s  %10s  %10s  %10s" %
          ("H", "N", "maxD", "maxD/sqrtN", "maxD/N", "maxD/lnH", "maxD/137"))
    print("  " + "-" * 75)

    for H in [10, 20, 30, 40, 50, 60, 80, 100, 150, 200]:
        a_range = int(H / LOG_P[2]) + 5
        commas = enumerate_commas([2, 3], H, a_range)
        N = len(commas)
        if N == 0:
            continue
        D = 0
        maxD = 0
        for ht, sign in commas:
            D += sign
            if abs(D) > maxD:
                maxD = abs(D)
        sqrtN = math.sqrt(N)
        lnH = math.log(H)
        print("  %6d  %8d  %6d  %10.4f  %10.6f  %10.4f  %10.4f" %
              (H, N, maxD, maxD/sqrtN, float(maxD)/N, maxD/lnH, maxD/137.0))

    # === B. FULL SCAN: |S|=3 at many heights ===
    print("\n=== B. |S|=3 AT MULTIPLE HEIGHTS ===\n")
    print("  %6s  %8s  %6s  %10s  %10s  %10s  %10s" %
          ("H", "N", "maxD", "maxD/sqrtN", "maxD/N", "maxD/ln2H", "maxD/137"))
    print("  " + "-" * 75)

    for H in [10, 20, 30, 40, 50, 60]:
        commas = enumerate_commas([2, 3, 5], H, 50)
        N = len(commas)
        if N == 0:
            continue
        D = 0
        maxD = 0
        for ht, sign in commas:
            D += sign
            if abs(D) > maxD:
                maxD = abs(D)
        sqrtN = math.sqrt(N)
        ln2H = math.log(H)**2
        print("  %6d  %8d  %6d  %10.4f  %10.6f  %10.4f  %10.4f" %
              (H, N, maxD, maxD/sqrtN, float(maxD)/N, maxD/ln2H, maxD/137.0))

    # === C. FULL SCAN: |S|=4 at many heights ===
    print("\n=== C. |S|=4 AT MULTIPLE HEIGHTS ===\n")
    print("  %6s  %8s  %6s  %10s  %10s  %10s  %10s" %
          ("H", "N", "maxD", "maxD/sqrtN", "maxD/N", "maxD/ln3H", "maxD/137"))
    print("  " + "-" * 75)

    for H in [10, 15, 20, 25, 30, 35]:
        commas = enumerate_commas([2, 3, 5, 7], H, 25)
        N = len(commas)
        if N == 0:
            continue
        D = 0
        maxD = 0
        for ht, sign in commas:
            D += sign
            if abs(D) > maxD:
                maxD = abs(D)
        sqrtN = math.sqrt(N)
        ln3H = math.log(H)**3
        print("  %6d  %8d  %6d  %10.4f  %10.6f  %10.4f  %10.4f" %
              (H, N, maxD, maxD/sqrtN, float(maxD)/N, maxD/ln3H, maxD/137.0))

    # === D. ACROSS |S| AT MATCHED COMMA COUNT ===
    print("\n=== D. ACROSS |S| AT ~MATCHED N ===\n")
    print("  Find H at each |S| that gives N ~ 500-2000 commas")
    print()
    print("  %4s  %6s  %8s  %6s  %10s  %10s" %
          ("|S|", "H", "N", "maxD", "maxD/sqrtN", "C(S)=maxD/lnH^(k-1)"))
    print("  " + "-" * 55)

    targets = [
        (2, [2, 3], 200, 200),
        (3, [2, 3, 5], 30, 50),
        (4, [2, 3, 5, 7], 20, 25),
        (5, [2, 3, 5, 7, 11], 15, 15),
        (6, [2, 3, 5, 7, 11, 13], 12, 12),
    ]

    for k, primes_S, H, a_range in targets:
        commas = enumerate_commas(primes_S, H, a_range)
        N = len(commas)
        if N == 0:
            continue
        D = 0
        maxD = 0
        for ht, sign in commas:
            D += sign
            if abs(D) > maxD:
                maxD = abs(D)
        sqrtN = math.sqrt(N)
        CS = maxD / math.log(H)**(k-1) if H > 1 else 0
        print("  %4d  %6d  %8d  %6d  %10.4f  %10.4f" %
              (k, H, N, maxD, maxD/sqrtN, CS))

    # === E. CUSPIDAL-TO-PHOTON RATIO ===
    print("\n=== E. CUSPIDAL-TO-PHOTON RATIO AT EACH PRIME ===\n")
    print("  %5s  %12s  %12s  %12s" %
          ("p", "2sqrt(p)", "p+1", "ratio"))
    print("  " + "-" * 45)

    running_product = 1.0
    for p in first_primes:
        cusp = 2*math.sqrt(p)
        phot = p + 1
        ratio = cusp / phot
        running_product *= ratio
        print("  %5d  %12.4f  %12d  %12.6f  (product so far: %.6f)" %
              (p, cusp, phot, ratio, running_product))

    # Extended to larger primes
    print("\n  Extended:")
    for p in [17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 97, 137, 167]:
        ratio = 2*math.sqrt(p) / (p+1)
        running_product *= ratio
        print("  %5d  ratio=%.6f  cumulative_product=%.8f" %
              (p, ratio, running_product))

    # === F. RAW D(H) TRAJECTORY AT |S|=2 ===
    print("\n=== F. D(H) TRAJECTORY AT |S|=2, H=100 ===\n")
    commas = enumerate_commas([2, 3], 100, 200)
    D = 0
    maxD = 0
    print("  %6s  %6s  %6s  %8s" % ("index", "D", "maxD", "height"))
    print("  " + "-" * 35)
    for i, (ht, sign) in enumerate(commas):
        D += sign
        if abs(D) > maxD:
            maxD = abs(D)
            print("  %6d  %6d  %6d  %8.2f  <-- NEW MAX" % (i, D, maxD, ht))
        elif i < 5 or i == len(commas)-1:
            print("  %6d  %6d  %6d  %8.2f" % (i, D, maxD, ht))

    # Save
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '169_bottleneck_rh_test.json'), 'w') as fp:
        json.dump({'status': 'complete', 'note': 'see txt for full data'}, fp)

    print("\nSaved to _out/169_bottleneck_rh_test.json")
    print("DONE")
