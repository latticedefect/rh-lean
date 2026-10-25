#!/usr/bin/env sage
"""
Receipt 180: THERMAL PHASE TRANSITION — Z(β) on the comma lattice

The Perelman/Poincaré connection: Ricci flow = heat equation on the
metric. Our Z(β) = Σ e^{-βh}·λ(n) is a heat kernel on the S-unit
lattice. Perelman's reduced volume is monotone → eliminates cigars.
Our |Z|/Z_abs has a minimum → the phase transition / surgery point.

TESTS:
  A. β_min at each |S| = 2..6 (is it universal or |S|-dependent?)
  B. 1/β_min as a function of |S| (framework constant?)
  C. |Z|/Z_abs trajectory — monotone after surgery?
  D. Stability of β_min across H
"""

import math

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 180 — THERMAL PHASE TRANSITION")
    print("=" * 74)

    U = 0.5
    ALL_LOG = [math.log(p) for p in [2, 3, 5, 7, 11, 13]]
    ALL_PRIMES = [2, 3, 5, 7, 11, 13]

    # === A. β_min AT EACH |S| ===
    print("\n=== A. β_min AT EACH |S| ===\n")

    for k in [2, 3, 4, 5, 6]:
        LOG = ALL_LOG[:k]
        PRIMES = ALL_PRIMES[:k]
        H = 60 if k <= 3 else (30 if k <= 4 else 20)

        commas = []
        def enum(idx, ht, lag, parity):
            if idx == k:
                if ht > 0 and 0 < lag <= U and ht <= H:
                    sign = 1 if parity % 2 == 0 else -1
                    commas.append((ht, sign))
                return
            L = LOG[idx]
            a = 0
            while ht + a * L <= H:
                if a == 0:
                    enum(idx+1, ht, lag, parity)
                else:
                    enum(idx+1, ht + a*L, lag + a*L, parity + a)
                    enum(idx+1, ht + a*L, lag - a*L, parity - a)
                a += 1
        enum(0, 0.0, 0.0, 0)
        commas.sort()
        N = len(commas)

        if N < 5:
            print("  k=%d  N=%d  (too few)" % (k, N))
            continue

        D = sum(s for h, s in commas)

        min_ratio = 1.0
        min_beta = 0.0
        for i in range(5000):
            beta = 0.001 * i
            Z = sum(math.exp(-beta * h) * s for h, s in commas)
            Z_abs = sum(math.exp(-beta * h) for h, s in commas)
            ratio = abs(Z) / Z_abs if Z_abs > 0 else 0
            if ratio < min_ratio:
                min_ratio = ratio
                min_beta = beta

        inv_beta = 1.0 / min_beta if min_beta > 0 else float('inf')
        print("  k=%d  S={%s}  H=%d  N=%d  D=%d" %
              (k, ','.join(str(p) for p in PRIMES), H, N, D))
        print("    beta_min=%.4f  1/beta=%.4f  |Z|/Z_abs=%.2e" %
              (min_beta, inv_beta, min_ratio))
        print()

    # === B. STABILITY OF β_min ACROSS H AT |S|=3 ===
    print("=== B. β_min STABILITY ACROSS H AT |S|=3 ===\n")

    LOG3 = ALL_LOG[:3]
    for H in [20, 30, 40, 50, 60, 80]:
        commas = []
        def enum3(idx, ht, lag, parity):
            if idx == 3:
                if ht > 0 and 0 < lag <= U and ht <= H:
                    sign = 1 if parity % 2 == 0 else -1
                    commas.append((ht, sign))
                return
            L = LOG3[idx]
            a = 0
            while ht + a * L <= H:
                if a == 0:
                    enum3(idx+1, ht, lag, parity)
                else:
                    enum3(idx+1, ht + a*L, lag + a*L, parity + a)
                    enum3(idx+1, ht + a*L, lag - a*L, parity - a)
                a += 1
        enum3(0, 0.0, 0.0, 0)
        commas.sort()
        N = len(commas)

        if N < 5:
            print("  H=%d  N=%d  (too few)" % (H, N))
            continue

        D = sum(s for h, s in commas)
        min_ratio = 1.0
        min_beta = 0.0
        for i in range(5000):
            beta = 0.001 * i
            Z = sum(math.exp(-beta * h) * s for h, s in commas)
            Z_abs = sum(math.exp(-beta * h) for h, s in commas)
            ratio = abs(Z) / Z_abs if Z_abs > 0 else 0
            if ratio < min_ratio:
                min_ratio = ratio
                min_beta = beta

        print("  H=%3d  N=%5d  D=%3d  beta_min=%.4f  1/beta=%.4f  |Z|/Z=%.2e" %
              (H, N, D, min_beta, 1/min_beta if min_beta > 0 else 0, min_ratio))

    # === C. |Z|/Z_abs TRAJECTORY AT |S|=3, H=60 ===
    print("\n=== C. |Z|/Z_abs TRAJECTORY (|S|=3, H=60) ===\n")

    commas = []
    H = 60
    def enum3c(idx, ht, lag, parity):
        if idx == 3:
            if ht > 0 and 0 < lag <= U and ht <= H:
                sign = 1 if parity % 2 == 0 else -1
                commas.append((ht, sign))
            return
        L = LOG3[idx]
        a = 0
        while ht + a * L <= H:
            if a == 0:
                enum3c(idx+1, ht, lag, parity)
            else:
                enum3c(idx+1, ht + a*L, lag + a*L, parity + a)
                enum3c(idx+1, ht + a*L, lag - a*L, parity - a)
            a += 1
    enum3c(0, 0.0, 0.0, 0)
    commas.sort()

    print("  %8s  %12s  %12s  %10s" % ("β", "Z(β)", "Z_abs(β)", "|Z|/Z_abs"))
    print("  " + "-" * 46)

    for i in range(0, 31):
        beta = 0.1 * i
        Z = sum(math.exp(-beta * h) * s for h, s in commas)
        Z_abs = sum(math.exp(-beta * h) for h, s in commas)
        ratio = abs(Z) / Z_abs if Z_abs > 0 else 0
        marker = " <-- MIN" if abs(beta - 0.727) < 0.05 else ""
        print("  %8.2f  %12.4f  %12.4f  %10.6f%s" %
              (beta, Z, Z_abs, ratio, marker))

    print("\nDONE")
