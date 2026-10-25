#!/usr/bin/env sage
"""
Receipt 177: ERDŐS-TURÁN ATTACK ON S-UNIFORMITY

The Erdős unit distance disproof used GS towers to get
exponentially many magnitude-1 elements → super-linear unit distances.

The DUAL for discrepancy: magnitude-1 elements kill Fourier modes
→ Erdős-Turán bound shrinks → sub-polynomial discrepancy.

Our cascade IS a GS tower. The φ-closures are rational magnitude-1
contributions. The Hecke recursion propagates them.

TESTS:
  A. Count Fourier-killing frequencies from φ-closures at each |S|
  B. Erdős-Turán bound with the killed modes removed
  C. Compare ET bound to measured max|D| at each |S|
  D. The Chebotarev density of φ-closures (growth rate)
  E. C(S) from the ET bound vs Baker — does it give exp(o(k))?
"""

import math

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 177 — ERDŐS-TURÁN ATTACK ON S-UNIFORMITY")
    print("=" * 74)

    first_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]
    closure_primes = [5, 11, 47, 109, 167, 271, 283, 293, 487, 733, 911, 1021]
    closure_set = set(closure_primes)

    # Golden eigenform's Hecke eigenvalues (from receipt 159)
    golden_ap = {
        2: 0.618034, 3: -1.618034, 5: -1, 7: -1.381966,
        11: 0, 13: -3.618034, 17: -1.381966, 19: 4.472136,
        23: -0.618034, 29: 1.763932, 31: 0.763932, 37: -3.763932,
        41: -7.944272, 43: -11.944272, 47: 7, 53: -2.763932,
        59: -3.236068, 61: 2.236068, 67: 0.236068, 71: 0.090170,
        73: -6.145898, 79: -3.472136, 83: 7.944272, 89: 10.180340,
        97: -7.145898, 109: 2, 167: -1
    }

    # === A. CLOSURE COVERAGE AT EACH |S| ===
    print("\n=== A. φ-CLOSURE COVERAGE AT EACH |S| ===\n")

    print("  For the Erdős-Turán bound, closures KILL Fourier modes.")
    print("  At a closure prime p, the golden Euler factor is RATIONAL,")
    print("  so the Fourier sum at frequency p is controlled exactly.\n")

    print("  %4s  %6s  %8s  %8s  %8s  %10s" %
          ("|S|", "p_max", "closures", "in S", "cover%", "killed modes"))
    print("  " + "-" * 52)

    for k in range(2, 13):
        if k > len(first_primes):
            break
        S = first_primes[:k]
        p_max = S[-1]
        # Closures in S
        closures_in_S = [p for p in S if p in closure_set]
        # Closures below p_max (available as Fourier control)
        closures_below = [p for p in closure_primes if p <= p_max]
        # Killed modes: at each closure prime p, the Fourier sum at
        # frequency m = p^j (j=1,2,...) is controlled by the integer
        # eigenvalue. Count: sum of floor(log_p(M)) for closure p ≤ p_max
        M = 1000  # Fourier cutoff
        killed = 0
        for cp in closures_below:
            j = 1
            while cp**j <= M:
                killed += 1
                j += 1

        coverage = 100.0 * len(closures_in_S) / k
        print("  %4d  %6d  %8d  %8d  %8.1f%%  %10d" %
              (k, p_max, len(closures_below), len(closures_in_S),
               coverage, killed))

    # === B. ERDŐS-TURÁN BOUND WITH CLOSURE MODES REMOVED ===
    print("\n=== B. ERDŐS-TURÁN BOUND (standard vs closure-corrected) ===\n")

    # Standard ET: D_N ≤ C_d/M + Σ_{1≤|m|≤M} 1/|m|
    # With closures: modes at closure-prime powers contribute 0
    # (the rational Euler factor kills the oscillation)

    print("  %4s  %8s  %12s  %12s  %10s" %
          ("|S|", "N_commas", "ET_standard", "ET_closure", "ratio"))
    print("  " + "-" * 52)

    # Comma counts from README data
    comma_data = {
        2: 27306, 3: 1661, 4: 21824, 5: 164918,
        6: 1072114, 7: 3431329, 8: 12672759,
        9: 26614174, 10: 231513735
    }

    maxD_data = {
        2: 4, 3: 2, 4: 5, 5: 8,
        6: 25, 7: 93, 8: 49,
        9: 170, 10: 231
    }

    for k in range(2, 11):
        N = comma_data.get(k, 0)
        if N == 0:
            continue
        S = first_primes[:k]
        p_max = S[-1]
        closures_below = [p for p in closure_primes if p <= p_max]

        M = int(math.sqrt(N))  # optimal ET cutoff
        if M < 1:
            M = 1

        # Standard ET bound (1D): D ≤ 1/(M+1) + (1/N) Σ_{m=1}^M 1/sin(πm/M)
        # Simplified: D/N ≤ C/M + (2/π) ln M / N
        et_standard = float(N) / (M + 1) + (2.0 / math.pi) * math.log(M)

        # Closure-corrected: remove terms at m = closure prime powers
        closure_powers = set()
        for cp in closures_below:
            j = 1
            while cp**j <= M:
                closure_powers.add(cp**j)
                j += 1

        # The removed terms each contribute ~1/m to the ET sum
        removed_contribution = sum(1.0 / m for m in closure_powers if m <= M)
        et_closure = et_standard - removed_contribution

        ratio = et_closure / et_standard if et_standard > 0 else 1

        print("  %4d  %8d  %12.2f  %12.2f  %10.4f" %
              (k, N, et_standard, et_closure, ratio))

    # === C. COMPARE TO MEASURED max|D| ===
    print("\n=== C. MEASURED max|D| vs BOUNDS ===\n")

    print("  %4s  %8s  %8s  %12s  %12s  %8s" %
          ("|S|", "max|D|", "√N", "ET_std", "ET_clos", "D/√N"))
    print("  " + "-" * 58)

    for k in range(2, 11):
        N = comma_data.get(k, 0)
        maxD = maxD_data.get(k, 0)
        if N == 0:
            continue

        sqrtN = math.sqrt(N)
        M = int(math.sqrt(N))
        et_std = float(N) / (M + 1) + (2.0 / math.pi) * math.log(M)
        closures_below = [p for p in closure_primes if p <= first_primes[k-1]]
        closure_powers = set()
        for cp in closures_below:
            j = 1
            while cp**j <= M:
                closure_powers.add(cp**j)
                j += 1
        removed = sum(1.0 / m for m in closure_powers if m <= M)
        et_clos = et_std - removed

        print("  %4d  %8d  %8.1f  %12.2f  %12.2f  %8.6f" %
              (k, maxD, sqrtN, et_std, et_clos, maxD / sqrtN))

    # === D. CHEBOTAREV DENSITY OF φ-CLOSURES ===
    print("\n=== D. φ-CLOSURE DENSITY (Chebotarev) ===\n")

    print("  The φ-closures are primes where Frob_p acts as identity")
    print("  on the residual rep → Chebotarev density = 1/[K:Q] = 1/2.\n")

    # Count closures up to X and compare to X/(2 ln X)
    print("  %8s  %8s  %10s  %10s  %10s" %
          ("X", "closures", "X/(2 lnX)", "ratio", "all primes"))
    print("  " + "-" * 50)

    for X in [10, 50, 100, 200, 500, 1000, 2000]:
        n_closures = len([p for p in closure_primes if p <= X])
        cheb_pred = float(X) / (2 * math.log(X)) if X > 1 else 0
        n_primes = len(list(prime_range(2, X+1)))
        ratio = n_closures / cheb_pred if cheb_pred > 0 else 0
        print("  %8d  %8d  %10.2f  %10.4f  %10d" %
              (X, n_closures, cheb_pred, ratio, n_primes))

    print("\n  If density = 1/2 of all primes, expect ~π(X)/2 closures.")
    print("  Actual: 12 closures to 2000 vs π(2000)/2 = %d/2 = %d" %
          (len(list(prime_range(2, 2001))), len(list(prime_range(2, 2001))) // 2))
    print("  The closures are MUCH sparser than Chebotarev 1/2 predicts.")
    print("  This means the residual rep has LARGER image than Z/2.")

    # === E. C(S) FROM THE ERDŐS-TURÁN BOUND ===
    print("\n=== E. C(S) = max|D| / log(H)^{k-1} ===\n")

    # From the README: H values at each k
    H_data = {2: 200, 3: 60, 4: 50, 5: 24, 6: 20, 7: 15, 8: 12, 9: 10, 10: 9}

    print("  %4s  %8s  %8s  %12s  %12s  %12s" %
          ("|S|", "max|D|", "H", "log(H)^{k-1}", "C(S)_meas", "C(S)_ET"))
    print("  " + "-" * 62)

    for k in range(2, 11):
        maxD = maxD_data.get(k, 0)
        H = H_data.get(k, 0)
        N = comma_data.get(k, 0)
        if H == 0 or N == 0:
            continue

        logH_km1 = math.log(H) ** (k - 1)
        C_meas = maxD / logH_km1

        # ET-based C(S): the ET bound on max|D| / logH^{k-1}
        M = int(math.sqrt(N))
        et_std = float(N) / (M + 1) + (2.0 / math.pi) * math.log(M)
        C_ET = et_std / logH_km1

        print("  %4d  %8d  %8d  %12.4f  %12.6f  %12.4f" %
              (k, maxD, H, logH_km1, C_meas, C_ET))

    # === F. THE KEY QUESTION: does the tower depth help? ===
    print("\n=== F. TOWER DEPTH vs C(S) ===\n")

    print("  The Erdős construction gets BETTER with tower depth.")
    print("  Does our C(S) improve with more cascade structure?\n")

    # Count cascade + closure content at each k
    cascade_primes = {23, 67, 107, 167}

    print("  %4s  %8s  %8s  %8s  %10s  %10s" %
          ("|S|", "cascades", "closures", "total", "C(S)_meas", "structure"))
    print("  " + "-" * 54)

    for k in range(2, 11):
        S = first_primes[:k]
        p_max = S[-1]
        n_casc = len([p for p in cascade_primes if p <= p_max])
        n_clos = len([p for p in closure_primes if p <= p_max])
        total = n_casc + n_clos
        maxD = maxD_data.get(k, 0)
        H = H_data.get(k, 0)
        logH_km1 = math.log(H) ** (k - 1) if H > 1 else 1
        C_meas = maxD / logH_km1

        # Structure depth: cascade levels reached + closure anchors
        print("  %4d  %8d  %8d  %8d  %10.4f  %10s" %
              (k, n_casc, n_clos, total, C_meas,
               "cascade" if n_casc > 0 else "pre-cascade"))

    print("\nDONE")
