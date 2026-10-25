#!/usr/bin/env sage
"""
Receipt 175: GOLOD-SHAFAREVICH TEST — does our cascade behave like
a class field tower, and does the tower structure control discrepancy?

The Erdős unit distance disproof (OpenAI/Sawin 2026) used:
  - Golod-Shafarevich class field towers
  - Number fields with bounded root discriminant
  - Rich symmetry breaking the square grid bound

Our framework has:
  - Cascade {23, 67, 107, 167} with dims {3, 6, 10, 15}
  - Golden form over Q(√5), disc = 5
  - φ-closures where the tower descends to Q

TESTS:
  A. Class field tower structure: does the cascade match GS criteria?
  B. Root discriminant at each cascade level
  C. Unit distance analogy: comma count vs lattice point count
  D. Discrepancy growth rate: fit max|D| vs n^{1+c/log log n}
  E. Tower depth vs discrepancy: does deeper tower = less discrepancy?
  F. The Erdős exponent: extract the growth rate from our data
"""

import math

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 175 — GOLOD-SHAFAREVICH / ERDŐS TEST")
    print("=" * 74)

    # === A. CASCADE AS CLASS FIELD TOWER ===
    print("\n=== A. CASCADE AS CLASS FIELD TOWER ===\n")

    cascade = [(23, 3), (67, 6), (107, 10), (167, 15)]

    print("  Golod-Shafarevich criterion: a p-class field tower over K")
    print("  is infinite if the p-rank of Cl(K) exceeds 2 + 2√(r+1)")
    print("  where r = rank of unit group.\n")

    print("  %6s  %6s  %8s  %12s  %12s  %12s" %
          ("level", "dim", "genus", "disc(X0)", "root_disc", "dim/genus"))
    print("  " + "-" * 65)

    for p, dim in cascade:
        g = dim  # genus of X_0(p) for prime p > 13
        # genus of X_0(p) = (p-13)/12 + corrections
        g_exact = (p - 1) // 12
        if p % 12 == 1:
            g_exact = (p - 13) // 12 + 1
        # Use Sage
        from sage.modular.arithgroup.all import Gamma0
        g_sage = Gamma0(p).genus()
        # Discriminant of the modular curve
        # Root discriminant ~ p (for X_0(p))
        root_disc = float(p) ** (1.0 / dim) if dim > 0 else 0
        print("  %6d  %6d  %8d  %12d  %12.4f  %12.4f" %
              (p, dim, g_sage, p, root_disc, float(dim) / g_sage if g_sage > 0 else 0))

    print("\n  Root discriminant p^{1/dim} FALLS along the cascade:")
    for p, dim in cascade:
        rd = float(p) ** (1.0 / dim)
        print("    p=%3d, dim=%2d: p^{1/dim} = %.4f" % (p, dim, rd))
    print("  (GS towers have BOUNDED root discriminant — ours falls)")

    # === B. GOLDEN FIELD Q(√5) AT EACH LEVEL ===
    print("\n=== B. GOLDEN FIELD Q(√5) AT EACH CASCADE LEVEL ===\n")

    K5 = QuadraticField(5)
    disc_K5 = K5.discriminant()
    print("  Q(√5): discriminant = %d, root discriminant = %.4f" %
          (disc_K5, float(abs(disc_K5)) ** 0.5))

    print("\n  Splitting behavior of cascade primes in Q(√5):")
    for p, dim in cascade:
        F = K5.ideal(p).factor()
        split_type = "split" if len(F) == 2 else ("inert" if len(F) == 1 and F[0][1] == 1 else "ramified")
        print("    p=%3d: %s  (factors: %s)" % (p, split_type, F))

    # Also check closure primes
    print("\n  Splitting of φ-closure primes in Q(√5):")
    closure_ps = [5, 11, 47, 109, 167, 271, 283, 293, 487, 733, 911, 1021]
    for p in closure_ps:
        F = K5.ideal(p).factor()
        split_type = "split" if len(F) == 2 else ("inert" if len(F) == 1 and F[0][1] == 1 else "ramified")
        leg = kronecker_symbol(5, p) if p != 5 else 0
        print("    p=%4d: %s  (5/p)=%+d" % (p, split_type, leg))

    # === C. UNIT DISTANCE ANALOGY ===
    print("\n=== C. UNIT DISTANCE ANALOGY ===\n")
    print("  Erdős: u(n) = max unit distances among n points in R²")
    print("  Square grid: u(n) ~ n^{1+c/log log n}")
    print("  GS tower:    u(n) ≥ n^{1.014}  (Sawin 2026)\n")
    print("  Framework: D(H,S) = max discrepancy among N(H,S) commas")
    print("  The 'unit distance' = the comma window U = 0.5")
    print("  The 'points' = S-unit integers; the 'graph' = comma adjacency\n")

    # Comma counts from the README data
    comma_data = [
        # (k, H, N, maxD, maxD_shell)
        (2, 200, 27306, 4, 4),      # receipt 170
        (3, 60, 1661, 2, 2),        # receipt 161b
        (4, 50, 21824, 5, 5),
        (5, 24, 164918, 8, 8),
        (6, 20, 1072114, 25, 25),
        (7, 15, 3431329, 93, 93),
        (8, 12, 12672759, 49, 49),
        (9, 10, 26614174, 170, 170),
        (10, 9, 231513735, 231, 231),
    ]

    print("  %4s  %10s  %8s  %12s  %12s" %
          ("|S|", "N(commas)", "max|D|", "max|D|/√N", "max|D|/N^α"))
    print("  " + "-" * 55)

    for k, H, N, maxD, maxDsh in comma_data:
        sqrtN = math.sqrt(N)
        # Try α = 1+c/log log N with c fitted
        if N > 1 and math.log(N) > 0 and math.log(math.log(N)) > 0:
            loglogN = math.log(math.log(N))
            alpha_try = 1.0 + 0.5 / loglogN
            N_alpha = N ** (0.5 / loglogN) if N > 0 else 1
        else:
            N_alpha = 1
        print("  %4d  %10d  %8d  %12.6f  %12.6f" %
              (k, N, maxD, maxD / sqrtN, maxD / N_alpha if N_alpha > 0 else 0))

    # === D. GROWTH RATE EXTRACTION ===
    print("\n=== D. GROWTH RATE: fit max|D| = N^β, extract β ===\n")

    print("  %4s  %12s  %8s  %12s  %12s" %
          ("|S|", "N", "max|D|", "β=log(D)/log(N)", "1+c/loglogN"))
    print("  " + "-" * 55)

    betas = []
    for k, H, N, maxD, maxDsh in comma_data:
        if maxD > 0 and N > 1:
            beta = math.log(maxD) / math.log(N)
            loglogN = math.log(math.log(N))
            erdos_exp = 1.0 / loglogN if loglogN > 0 else 0
            betas.append((k, beta, erdos_exp))
            print("  %4d  %12d  %8d  %12.6f  %12.6f" %
                  (k, N, maxD, beta, erdos_exp))

    if betas:
        mean_beta = sum(b for _, b, _ in betas) / len(betas)
        mean_erdos = sum(e for _, _, e in betas) / len(betas)
        print("\n  mean β = %.6f" % mean_beta)
        print("  mean 1/log log N = %.6f" % mean_erdos)
        print("  Sawin's Erdős exponent: 0.014")
        print("  β vs Erdős: β / (1/loglogN) = %.4f (per-level)" %
              (mean_beta / mean_erdos if mean_erdos > 0 else 0))

    # === E. TOWER DEPTH vs DISCREPANCY ===
    print("\n=== E. TOWER DEPTH vs DISCREPANCY ===\n")

    print("  If the cascade is a class field tower, deeper tower =")
    print("  richer symmetry = more cancellation = less discrepancy.\n")

    # For each |S|=k, how many cascade primes are ≤ p_k?
    all_primes = list(prime_range(2, 50))

    print("  %4s  %6s  %8s  %8s  %12s  %12s" %
          ("|S|", "p_max", "cascade", "tower_d", "max|D|", "max|D|/tower"))
    print("  " + "-" * 55)

    cascade_set = {23, 67, 107, 167}
    for k, H, N, maxD, maxDsh in comma_data:
        p_max = all_primes[k-1] if k <= len(all_primes) else 0
        n_cascade = len([p for p in cascade_set if p <= p_max])
        tower_depth = n_cascade + 1  # base + cascade levels
        print("  %4d  %6d  %8d  %8d  %12d  %12.2f" %
              (k, p_max, n_cascade, tower_depth, maxD, float(maxD) / tower_depth))

    # === F. THE KEY TEST: does our exponent match GS structure? ===
    print("\n=== F. THE GS STRUCTURE TEST ===\n")

    print("  Golod-Shafarevich: tower infinite iff p-rank > 2 + 2√(r+1)")
    print("  For Q(√5): r = rank(O_K*) = 1 (one fundamental unit = φ)")
    print("  Threshold: 2 + 2√2 = 4.83")
    print("  5-rank of Cl(Q(√5)): class number h = %d" % K5.class_number())
    print()

    # Check the Hilbert class field tower over Q(√5)
    print("  The golden unit φ generates O_K* / torsion.")
    print("  The φ-closure primes are where Frob_p acts TRIVIALLY on")
    print("  the Z[φ]-structure => they split completely in the tower.\n")

    # Count split vs inert closure primes
    n_split = 0
    n_inert = 0
    for p in closure_ps:
        leg = kronecker_symbol(5, p) if p != 5 else 0
        if leg == 1:
            n_split += 1
        elif leg == -1:
            n_inert += 1

    print("  φ-closure primes: %d split, %d inert in Q(√5)" %
          (n_split, n_inert))
    print("  (5 ramifies, excluded from count)")

    # === G. THE ERDŐS BOUND ON OUR DATA ===
    print("\n=== G. ERDŐS n^{1+c/loglogn} BOUND ON OUR max|D| DATA ===\n")

    print("  For each k, fit max|D| = N^{α}, compare α to 1/(loglogN).\n")
    print("  %4s  %12s  %8s  %10s  %10s  %10s  %10s" %
          ("|S|", "N", "max|D|", "α", "1/llN", "α·llN", "c_eff"))
    print("  " + "-" * 72)

    c_effs = []
    for k, H, N, maxD, maxDsh in comma_data:
        if maxD > 1 and N > 10:
            alpha = math.log(maxD) / math.log(N)
            llN = math.log(math.log(N))
            c_eff = alpha * llN
            c_effs.append(c_eff)
            print("  %4d  %12d  %8d  %10.6f  %10.6f  %10.6f  %10.4f" %
                  (k, N, maxD, alpha, 1.0/llN, alpha * llN, c_eff))

    if c_effs:
        print("\n  mean c_eff = %.4f" % (sum(c_effs) / len(c_effs)))
        print("  std  c_eff = %.4f" % (
            (sum((c - sum(c_effs)/len(c_effs))**2 for c in c_effs) / len(c_effs))**0.5))
        print("  Sawin's Erdős δ = 0.014")
        print("  Our mean c_eff / Sawin δ = %.2f" %
              (sum(c_effs) / len(c_effs) / 0.014))

    print("\nDONE")
