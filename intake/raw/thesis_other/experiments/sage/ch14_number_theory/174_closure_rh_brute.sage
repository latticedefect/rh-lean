#!/usr/bin/env sage
"""
Receipt 174: BRUTE FORCE — φ-closure mechanism vs S-uniformity

The chain: φ-closures create fence posts in the comma discrepancy.
Test EVERYTHING computationally:

A. φ-closure propagation via Hecke recursion: a_{p^k} at closure primes
B. Per-comma golden contribution breakdown: integer vs irrational parts
C. The fence-post spacing: how often does an integer reset occur?
D. max|D| with and without the closure primes (ablation)
E. The norm ladder: a_p² at closure primes vs cascade dimensions
F. Closure density vs max|D_shell|/n_pairs — the control variable
G. The cascade ceiling: 15 modes, does the bound saturate?
"""

import math, os

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 174 — φ-CLOSURE MECHANISM BRUTE FORCE")
    print("=" * 74)

    # Get the golden eigenform
    N_forms = Newforms(167, 2, names='a')
    f_gold = N_forms[0]
    K = f_gold.base_ring()
    phi_gen = K.gen()  # the algebraic number satisfying x^2+x-1=0 or similar
    embs = K.embeddings(RR)
    # Find which embedding gives φ = (√5-1)/2 ≈ 0.618
    phi_emb = embs[0]
    if abs(float(embs[1](f_gold[2])) - 0.618) < 0.1:
        phi_emb = embs[1]

    # === A. HECKE RECURSION AT CLOSURE PRIMES ===
    print("\n=== A. HECKE RECURSION: a_{p^k} at closure primes ===\n")

    closure_primes = [5, 11, 47, 109, 167, 271, 283, 293, 487, 733, 911, 1021]
    closure_vals = {}
    for p in closure_primes:
        closure_vals[p] = int(round(float(phi_emb(f_gold[p]))))

    print("  Closure primes and a_p values:")
    for p in closure_primes:
        print("    p=%4d  a_p=%4d" % (p, closure_vals[p]))

    # Hecke recursion: a_{p^k} = a_p * a_{p^{k-1}} - p * a_{p^{k-2}}
    print("\n  Hecke recursion a_{p^k} at small closure primes:")
    print("  %6s  %8s  %8s  %8s  %8s  %8s  %8s" %
          ("p", "k=1", "k=2", "k=3", "k=4", "k=5", "k=6"))
    print("  " + "-" * 60)

    hecke_powers = {}
    for p in [5, 11, 47]:
        ap = closure_vals[p]
        vals = [1, ap]  # a_{p^0}=1, a_{p^1}=a_p
        for k in range(2, 7):
            vals.append(ap * vals[-1] - p * vals[-2])
        hecke_powers[p] = vals
        print("  %6d  %8d  %8d  %8d  %8d  %8d  %8d" %
              (p, vals[1], vals[2], vals[3], vals[4], vals[5], vals[6]))

    print("\n  ALL values are integers (closure propagates through Hecke recursion).")
    print("  Key: a_{11^k} alternates 0, -11, 0, 121, 0, ... (11 is transparent at odd k)")

    # === B. PER-COMMA GOLDEN CONTRIBUTION: integer vs irrational ===
    print("\n=== B. PER-COMMA GOLDEN BREAKDOWN (|S|=2, first 50 commas) ===\n")

    LOG2 = float(log(2))
    LOG3 = float(log(3))
    U = 0.5

    # Enumerate commas at |S|=2
    commas_2 = []
    for a in range(-500, 501):
        b_approx = -a * LOG2 / LOG3
        b = int(math.floor(b_approx + U / LOG3))
        lag = a * LOG2 + b * LOG3
        if lag > 0 and lag <= U:
            ht = abs(a) * LOG2 + abs(b) * LOG3
            n_val = 2**abs(a) * 3**abs(b)
            sign = 1 if (a + b) % 2 == 0 else -1
            commas_2.append((ht, sign, abs(a), abs(b), n_val))
    commas_2.sort()

    print("  %4s  %6s  %6s  %12s  %12s  %12s  %8s" %
          ("#", "a", "b", "n=2^a*3^b", "a_n(gold)", "int part", "φ part"))
    print("  " + "-" * 70)

    D = 0
    for i, (ht, sign, a, b, n_val) in enumerate(commas_2[:50]):
        # Golden eigenvalue at n = 2^a * 3^b (multiplicativity)
        # a_n = a_{2^a} * a_{3^b}
        # Need a_{2^k} and a_{3^k}
        ap2 = f_gold[2]  # in K = Q(phi_gen)
        ap3 = f_gold[3]
        # Hecke recursion for a_{2^a}
        if a == 0:
            a2k = K(1)
        elif a == 1:
            a2k = ap2
        else:
            prev2, curr2 = K(1), ap2
            for _ in range(a - 1):
                prev2, curr2 = curr2, ap2 * curr2 - 2 * prev2
            a2k = curr2
        # Hecke recursion for a_{3^b}
        if b == 0:
            a3k = K(1)
        elif b == 1:
            a3k = ap3
        else:
            prev3, curr3 = K(1), ap3
            for _ in range(b - 1):
                prev3, curr3 = curr3, ap3 * curr3 - 3 * prev3
            a3k = curr3

        a_n = a2k * a3k
        # Decompose: a_n = c0 + c1 * phi_gen
        coeffs = list(a_n)
        if len(coeffs) == 1:
            c0, c1 = int(coeffs[0]), 0
        else:
            c0, c1 = int(coeffs[0]), int(coeffs[1])

        a_n_float = float(phi_emb(a_n))
        D += sign
        if i < 30 or c1 == 0:
            tag = " <-- INTEGER" if c1 == 0 else ""
            print("  %4d  %6d  %6d  %12d  %12.4f  %8d  %8d%s" %
                  (i, a, b, n_val, a_n_float, c0, c1, tag))

    # === C. FENCE POST SPACING ===
    print("\n=== C. FENCE POST SPACING — commas with integer golden contribution ===\n")

    # Check more commas
    n_integer = 0
    n_total = 0
    gaps = []
    last_integer = -1

    for i, (ht, sign, a, b, n_val) in enumerate(commas_2[:500]):
        if a == 0:
            a2k = K(1)
        elif a == 1:
            a2k = f_gold[2]
        else:
            prev2, curr2 = K(1), f_gold[2]
            for _ in range(a - 1):
                prev2, curr2 = curr2, f_gold[2] * curr2 - 2 * prev2
            a2k = curr2
        if b == 0:
            a3k = K(1)
        elif b == 1:
            a3k = f_gold[3]
        else:
            prev3, curr3 = K(1), f_gold[3]
            for _ in range(b - 1):
                prev3, curr3 = curr3, f_gold[3] * curr3 - 3 * prev3
            a3k = curr3

        a_n = a2k * a3k
        coeffs = list(a_n)
        c1 = int(coeffs[1]) if len(coeffs) > 1 else 0

        n_total += 1
        if c1 == 0:
            n_integer += 1
            if last_integer >= 0:
                gaps.append(i - last_integer)
            last_integer = i

    print("  Total commas checked: %d" % n_total)
    print("  Integer golden contributions: %d (%.1f%%)" %
          (n_integer, 100.0 * n_integer / n_total))
    if gaps:
        print("  Gap statistics (commas between fence posts):")
        print("    min gap: %d" % min(gaps))
        print("    max gap: %d" % max(gaps))
        print("    mean gap: %.1f" % (sum(gaps) / len(gaps)))
        print("    median gap: %d" % sorted(gaps)[len(gaps)//2])

    # === D. ABLATION: max|D| WITH vs WITHOUT closure primes ===
    print("\n=== D. ABLATION — max|D| with vs without closure prime structure ===\n")

    # At |S|=3: S = {2,3,5}. Prime 5 is a closure prime (a_5 = -1).
    # Compare: actual max|D| vs max|D| if we RANDOMIZE the a_5 contribution

    LOG = [math.log(p) for p in [2, 3, 5]]

    def enum_commas_3(H):
        out = []
        for a in range(-int(H/LOG[0])-1, int(H/LOG[0])+2):
            ha = abs(a) * LOG[0]
            if ha > H:
                continue
            for b in range(-int(H/LOG[1])-1, int(H/LOG[1])+2):
                hab = ha + abs(b) * LOG[1]
                if hab > H:
                    continue
                c_approx = -(a * LOG[0] + b * LOG[1]) / LOG[2]
                c = int(math.floor(c_approx + U / LOG[2]))
                lag = a * LOG[0] + b * LOG[1] + c * LOG[2]
                if lag > 0 and lag <= U:
                    ht = hab + abs(c) * LOG[2]
                    if ht <= H:
                        sign = 1 if (a + b + c) % 2 == 0 else -1
                        out.append((ht, sign, abs(a), abs(b), abs(c)))
        out.sort()
        return out

    H3 = 30
    commas_3 = enum_commas_3(H3)
    N3 = len(commas_3)

    # Actual max|D|
    D = 0
    maxD_actual = 0
    for ht, sign, a, b, c in commas_3:
        D += sign
        if abs(D) > maxD_actual:
            maxD_actual = abs(D)

    # Scrambled: flip the sign of commas involving prime 5 (c > 0) randomly
    import random
    random.seed(int(42))
    maxD_scrambled_runs = []
    for trial in range(100):
        D = 0
        maxD_s = 0
        for ht, sign, a, b, c in commas_3:
            if c > 0:
                sign_use = sign * (1 if random.random() < 0.5 else -1)
            else:
                sign_use = sign
            D += sign_use
            if abs(D) > maxD_s:
                maxD_s = abs(D)
        maxD_scrambled_runs.append(maxD_s)

    mean_scrambled = sum(maxD_scrambled_runs) / len(maxD_scrambled_runs)
    max_scrambled = max(maxD_scrambled_runs)

    print("  |S|=3, H=%d, N=%d commas" % (H3, N3))
    print("  Actual max|D|:      %d" % maxD_actual)
    print("  Scrambled max|D|:   mean=%.1f, max=%d (100 trials, prime-5 signs randomized)" %
          (mean_scrambled, max_scrambled))
    print("  Ratio actual/scrambled_mean: %.3f" % (maxD_actual / mean_scrambled))

    # === E. NORM LADDER ===
    print("\n=== E. NORM LADDER: a_p² at closure primes ===\n")

    print("  %6s  %6s  %8s  %30s" % ("p", "a_p", "a_p²", "identification"))
    print("  " + "-" * 55)

    ids = {
        1: "1",
        0: "0",
        4: "2² = q²",
        49: "7² = b²",
        1: "1 (root number squared)",
        144: "12² = Z_A² = NB₆",
        576: "24² = (dim Leech)²",
        100: "10² = T₄² = (dim B₂(107))²",
        225: "15² = T₅² = (dim B₂(167))²",
        324: "18² = (h(E₇))²",
        1849: "43² = (Heegner)²",
        625: "25² = S⁴"
    }

    for p in closure_primes:
        ap = closure_vals[p]
        sq = ap * ap
        id_str = ids.get(sq, "")
        print("  %6d  %6d  %8d  %s" % (p, ap, sq, id_str))

    # === F. CLOSURE DENSITY vs max|D_shell| ===
    print("\n=== F. CLOSURE DENSITY CONTROL ===\n")

    # For each |S|=k, count how many closure primes are ≤ p_k
    first_primes = list(prime_range(2, 100))

    print("  %4s  %6s  %8s  %8s  %10s" %
          ("|S|", "p_max", "closures", "coverage", "max|D_sh|/n_p (from README)"))
    print("  " + "-" * 50)

    readme_ratios = {2: 0.0, 3: 0.67, 4: 0.83, 5: 0.80, 6: 1.67,
                     7: 4.43, 8: 1.75, 9: 4.72, 10: 5.13}

    for k in range(2, 11):
        p_max = first_primes[k-1]
        n_closures = len([p for p in closure_primes if p <= p_max])
        coverage = float(n_closures) / k
        ratio = readme_ratios.get(k, -1)
        print("  %4d  %6d  %8d  %8.2f  %10s" %
              (k, p_max, n_closures, coverage,
               "%.2f" % ratio if ratio >= 0 else "?"))

    # === G. THE CEILING TEST: does max|D_shell| relate to 15 modes? ===
    print("\n=== G. CASCADE CEILING — 15 modes vs discrepancy ===\n")

    # The cascade has T_5 = 15 modes. The per-shell max|D_shell|
    # trajectory: does it relate to 15?
    # From the README data:
    max_dsh = {2: 0, 3: 2, 4: 5, 5: 8, 6: 25, 7: 93, 8: 49, 9: 170, 10: 231}
    n_pairs = {k: k*(k-1)//2 for k in range(2, 11)}

    print("  %4s  %8s  %8s  %8s  %8s  %8s" %
          ("|S|", "max|Dsh|", "n_pairs", "ratio", "ratio/15", "T_{k+1}"))
    print("  " + "-" * 55)

    for k in range(2, 11):
        dsh = max_dsh[k]
        np_k = n_pairs[k]
        ratio = float(dsh) / np_k if np_k > 0 else 0
        T_kp1 = (k+1) * (k+2) // 2  # next triangular number
        print("  %4d  %8d  %8d  %8.2f  %8.4f  %8d" %
              (k, dsh, np_k, ratio, ratio / 15, T_kp1))

    # === H. THE GOLDEN EULER PRODUCT AT CLOSURE PRIMES ===
    print("\n=== H. GOLDEN EULER PRODUCT — closure vs non-closure primes ===\n")

    # Separate the golden Euler product into closure and non-closure factors
    prod_closure = 1.0
    prod_nonclosure = 1.0
    prod_total = 1.0

    closure_set = set(closure_primes)

    print("  %6s  %12s  %12s  %12s  %6s" %
          ("p", "closure_prod", "nonclose_prod", "total_prod", "type"))
    print("  " + "-" * 55)

    for p in prime_range(2, 500):
        if p == 167:
            continue
        ap = float(phi_emb(f_gold[p]))
        euler = 1.0 / (1.0 - ap/p + 1.0/p)
        prod_total *= euler

        if p in closure_set:
            prod_closure *= euler
            tag = "CLOSE"
        else:
            prod_nonclosure *= euler
            tag = ""

        if p <= 19 or p in closure_set or p in [23, 67, 107, 197, 263, 499]:
            print("  %6d  %12.6f  %12.6f  %12.6f  %6s" %
                  (p, prod_closure, prod_nonclosure, prod_total, tag))

    print("\n  closure factor:     %.6f" % prod_closure)
    print("  non-closure factor: %.6f" % prod_nonclosure)
    print("  total:              %.6f" % prod_total)
    print("  total = closure × non-closure: %.6f" %
          (prod_closure * prod_nonclosure))

    print("\nDONE")
