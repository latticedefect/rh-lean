#!/usr/bin/env sage
"""
Verification script 03: Lee-Yang on B_2(167) + universal sweep + negative controls.

Reproduces: proof.md Section 3.1 (30/30 table, 746/746 sweep, negative controls).
"""
import numpy as np
import math

def lee_yang_test(T2_matrix, dim, label=""):
    """Run Lee-Yang test on a coupling matrix. Returns (n_roots, n_on_circle, n_off)."""
    T2 = np.array(T2_matrix, dtype=float)
    results = []

    for beta in [0.1, 0.5, 1.0, 2.0, 5.0]:
        weights = {}
        for n in range(2**dim):
            sigma = np.array([1 if (n >> i) & 1 else -1 for i in range(dim)], dtype=float)
            M = int(np.sum(sigma))
            E = float(sigma @ T2 @ sigma)
            boltz = math.exp(beta * E) if beta * E < 500 else float('inf')
            if M not in weights:
                weights[M] = 0.0
            if boltz < float('inf'):
                weights[M] += boltz

        shift = dim
        coeffs = np.zeros(2 * dim + 1)
        for M in sorted(weights.keys()):
            idx = M + shift
            if 0 <= idx < len(coeffs):
                coeffs[idx] = weights[M]

        while len(coeffs) > 1 and coeffs[-1] == 0:
            coeffs = coeffs[:-1]
        while len(coeffs) > 1 and coeffs[0] == 0:
            coeffs = coeffs[1:]

        roots = np.roots(coeffs[::-1])
        roots = roots[np.abs(roots) > 1e-10]
        on = int(np.sum(np.abs(np.abs(roots) - 1.0) < 0.01))
        off = len(roots) - on
        min_imag = float(np.min(np.abs(roots.imag))) if len(roots) > 0 else float('inf')
        results.append((beta, len(roots), on, off, min_imag))

    return results


if __name__ == '__main__':

    print("=" * 70)
    print("SCRIPT 03 — LEE-YANG ON B_2(167) + UNIVERSAL SWEEP")
    print("=" * 70)

    # === PART A: Lee-Yang on B_2(167) ===
    print("\n=== A. LEE-YANG ON B_2(167) ===\n")

    B167 = BrandtModule(167)
    T2 = B167.hecke_matrix(2)
    dim = 15
    T2_np = np.array(T2, dtype=float)

    print("  Eichler: min entry = %d (>= 0: %s)" %
          (int(np.min(T2_np)), "YES" if np.min(T2_np) >= 0 else "NO"))

    print("\n  %6s  %6s  %8s  %5s  %10s" % ("beta", "roots", "on|z|=1", "off", "min|Im|"))
    print("  " + "-" * 45)

    results = lee_yang_test(T2_np, dim)
    total_roots = 0
    total_on = 0
    for beta, nr, on, off, mi in results:
        print("  %6.1f  %6d  %8d  %5d  %10.4f" % (beta, nr, on, off, mi))
        total_roots += nr
        total_on += on

    # === PART B: Universal sweep across primes ===
    print("\n=== B. UNIVERSAL SWEEP (primes p = 11 to 199, dim <= 17) ===\n")

    grand_total = 0
    grand_on = 0
    primes_tested = 0

    for p in primes(11, 200):
        B = BrandtModule(p)
        T = B.hecke_matrix(2)
        d = T.nrows()
        if d > 17:
            continue
        primes_tested += 1
        T_np = np.array(T, dtype=float)

        for beta in [1.0]:
            weights = {}
            for n in range(2**d):
                sigma = np.array([1 if (n >> i) & 1 else -1 for i in range(d)], dtype=float)
                M = int(np.sum(sigma))
                E = float(sigma @ T_np @ sigma)
                boltz = math.exp(beta * E) if beta * E < 500 else float('inf')
                if M not in weights:
                    weights[M] = 0.0
                if boltz < float('inf'):
                    weights[M] += boltz

            shift = d
            coeffs = np.zeros(2 * d + 1)
            for M in sorted(weights.keys()):
                idx = M + shift
                if 0 <= idx < len(coeffs):
                    coeffs[idx] = weights[M]

            while len(coeffs) > 1 and coeffs[-1] == 0:
                coeffs = coeffs[:-1]
            while len(coeffs) > 1 and coeffs[0] == 0:
                coeffs = coeffs[1:]

            roots = np.roots(coeffs[::-1])
            roots = roots[np.abs(roots) > 1e-10]
            on = int(np.sum(np.abs(np.abs(roots) - 1.0) < 0.01))
            off = len(roots) - on
            grand_total += len(roots)
            grand_on += on
            if off > 0:
                print("  p=%d (dim=%d): %d OFF the circle!" % (p, d, off))

    print("  Primes tested: %d" % primes_tested)
    print("  Total roots: %d" % grand_total)
    print("  On |z| = 1: %d" % grand_on)
    print("  Off: %d" % (grand_total - grand_on))

    # === PART C: Negative controls ===
    print("\n=== C. NEGATIVE CONTROLS ===\n")

    rng = np.random.RandomState(42)

    T2_noisy = T2_np.copy()
    noise = rng.randn(dim, dim) * 0.5
    noise = (noise + noise.T) / 2
    T2_noisy = T2_noisy + noise

    print("  Control 1: Random noise added to T_2")
    results_noisy = lee_yang_test(T2_noisy, dim)
    for beta, nr, on, off, mi in results_noisy:
        if abs(beta - 1.0) < 0.01:
            print("    beta=1.0: %d roots, %d on |z|=1, %d OFF" % (nr, on, off))

    T2_flipped = T2_np.copy()
    for i in range(dim):
        for j in range(i+1, dim):
            if T2_flipped[i,j] > 0 and rng.random() < 0.3:
                T2_flipped[i,j] = -T2_flipped[i,j]
                T2_flipped[j,i] = -T2_flipped[j,i]

    print("  Control 2: DH-like sign flips in T_2")
    results_flipped = lee_yang_test(T2_flipped, dim)
    for beta, nr, on, off, mi in results_flipped:
        if abs(beta - 1.0) < 0.01:
            print("    beta=1.0: %d roots, %d on |z|=1, %d OFF" % (nr, on, off))

    print("  Control 3: Original T_2 (Eichler preserved)")
    for beta, nr, on, off, mi in results:
        if abs(beta - 1.0) < 0.01:
            print("    beta=1.0: %d roots, %d on |z|=1, %d OFF" % (nr, on, off))

    print("\n" + "=" * 70)
    print("SCRIPT 03 COMPLETE")
    print("=" * 70)
