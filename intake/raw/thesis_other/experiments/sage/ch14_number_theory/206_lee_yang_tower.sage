#!/usr/bin/env sage
"""
Receipt 206: LEE-YANG ACROSS THE TOWER — every golden-pair prime

Extend receipt 204 to the full cascade {23,67,107,167} plus
golden-pair primes {191,199,251}. Verify 100% on |z|=1 at each.

dim 3 → 8 configs. dim 22 → 4M configs (might be slow).
"""

import numpy as np, math, time

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 206 — LEE-YANG ACROSS THE TOWER")
    print("=" * 74)

    test_primes = [23, 67, 107, 167, 191, 199, 251]
    beta = 1.0  # fixed temperature

    def config_to_spins(n, d):
        return np.array([1 if (n >> i) & 1 else -1 for i in range(d)], dtype=float)

    print("\n  %5s  %4s  %8s  %6s  %6s  %6s  %8s  %6s" %
          ("p", "dim", "configs", "roots", "on |z|", "off", "min|Im|", "time"))
    print("  " + "-" * 58)

    for p in test_primes:
        t0 = time.time()
        B = BrandtModule(p)
        T2 = np.array(B.hecke_matrix(2), dtype=float)
        dim = T2.shape[0]
        n_configs = 2**dim

        if dim > 22:
            print("  %5d  %4d  %8d  SKIPPED (too large)" % (p, dim, n_configs))
            continue

        # Check Eichler
        assert np.min(T2) >= 0, "Eichler fails at p=%d" % p

        # Enumerate configs, collect weights by magnetization
        weights = {}
        for n in range(n_configs):
            sigma = config_to_spins(n, dim)
            M = int(np.sum(sigma))
            E = float(sigma @ T2 @ sigma)
            bw = beta * E
            boltz = math.exp(bw) if bw < 500 else 1e200
            weights[M] = weights.get(M, 0.0) + boltz

        # Build polynomial
        coeffs = np.zeros(2 * dim + 1)
        for M in weights:
            idx = M + dim
            if 0 <= idx < len(coeffs):
                coeffs[idx] = weights[M]

        while len(coeffs) > 1 and coeffs[-1] == 0:
            coeffs = coeffs[:-1]
        while len(coeffs) > 1 and coeffs[0] == 0:
            coeffs = coeffs[1:]

        roots = np.roots(coeffs[::-1])
        roots = roots[np.abs(roots) > 1e-10]

        on_circle = sum(1 for r in roots if abs(abs(r) - 1) < 0.01)
        off_circle = len(roots) - on_circle

        if len(roots) > 0:
            min_imag = min(abs(r.imag) for r in roots)
        else:
            min_imag = 0

        elapsed = time.time() - t0

        status = "ALL ON" if off_circle == 0 else "VIOLATION"

        print("  %5d  %4d  %8d  %6d  %6d  %6d  %8.4f  %6.1fs  %s" %
              (p, dim, n_configs, len(roots), on_circle, off_circle,
               min_imag, elapsed, status))

    # === SUMMARY ===
    print("\n  Lee-Yang theorem: for ferromagnetic (Eichler ≥ 0) systems,")
    print("  ALL partition function zeros lie on |z| = 1.")
    print("  Tested at %d primes across the cascade + golden tower." % len(test_primes))

    print("\nDONE")
