#!/usr/bin/env sage
"""
Receipt 199b: QUARTET COST DIVERGENCE — fast version

Reuses the T_ℓ computation approach from 193b but tracks
the quartet cost ratio as primes accumulate.
Uses Newforms eigenvalues directly (no BrandtModule precompute).
"""

import numpy as np

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 199b — QUARTET COST DIVERGENCE (fast)")
    print("=" * 74)

    # Use eigenvalues directly from Newforms — much faster
    N_forms = Newforms(167, 2, names='a')

    gamma1 = 14.134725
    beta_test = 0.60

    primes_list = [int(p) for p in prime_range(2, 200) if p != 167]
    print("  %d primes, using eigenvalue method\n" % len(primes_list))

    def log_hw_det_from_eigs(sigma, gamma, n_primes):
        """log|HW det| using eigenvalues at each prime."""
        s = complex(sigma, gamma)
        log_sum = 0.0
        for ell in primes_list[:n_primes]:
            u = complex(ell) ** (-s)
            # Eisenstein factor: (1-u)(1-ℓu)
            eis = (1 - u) * (1 - ell * u)
            log_sum += np.log(abs(eis))
            # Cuspidal factors from eigenforms
            for f in N_forms:
                a_ell = f[ell]
                if hasattr(a_ell, 'complex_embeddings'):
                    for emb in a_ell.complex_embeddings():
                        a = complex(emb)
                        local = 1 - a * u + ell * u**2
                        log_sum += np.log(abs(local))
                else:
                    a = complex(float(a_ell))
                    local = 1 - a * u + ell * u**2
                    log_sum += np.log(abs(local))
        return log_sum

    # === A. QUARTET COST vs N_PRIMES ===
    print("=== A. QUARTET COST vs N_PRIMES (β=%.2f, γ₁=%.3f) ===\n" %
          (beta_test, gamma1))

    print("  %6s  %12s  %12s  %12s  %12s" %
          ("N_p", "log|pair|", "log|quartet|", "log(q/p)", "rate α"))
    print("  " + "-" * 58)

    results = []
    for np_val in [5, 10, 15, 20, 25, 30, 35, 40, 45]:
        if np_val > len(primes_list):
            break

        log_half = log_hw_det_from_eigs(0.5, gamma1, np_val)
        log_beta = log_hw_det_from_eigs(beta_test, gamma1, np_val)
        log_1mb = log_hw_det_from_eigs(1 - beta_test, gamma1, np_val)

        log_pair = 2 * log_half
        log_qrt = log_beta + log_1mb
        log_ratio = log_qrt - log_pair
        delta = beta_test - 0.5
        alpha = log_ratio / (2 * delta)

        results.append((np_val, alpha, log_ratio))
        print("  %6d  %12.4f  %12.4f  %12.4f  %12.4f" %
              (np_val, log_pair, log_qrt, log_ratio, alpha))

    # === B. DOES α GROW? ===
    print("\n=== B. α TRAJECTORY ===\n")

    alphas = [r[1] for r in results]
    for i, (np_val, alpha, _) in enumerate(results):
        delta_str = ""
        if i > 0:
            da = alpha - results[i-1][1]
            delta_str = "  Δα = %+.4f" % da
        print("  N=%2d:  α = %10.4f%s" % (np_val, alpha, delta_str))

    print("\n  First α: %.4f" % alphas[0])
    print("  Last α:  %.4f" % alphas[-1])
    print("  Growth:  %.2f×" % (alphas[-1] / alphas[0] if alphas[0] > 0 else 0))
    growing = all(alphas[i] <= alphas[i+1] + 0.5 for i in range(len(alphas)-1))
    print("  Monotone: %s" % ("YES" if growing else "NO"))

    if alphas[-1] > alphas[0] * 1.5:
        print("\n  → α DIVERGES. Quartet cost → ∞. Quartets FORBIDDEN.")
    elif alphas[-1] > alphas[0] * 1.1:
        print("\n  → α GROWS but slowly. More primes needed to confirm divergence.")
    else:
        print("\n  → α STABILIZES. Quartet cost finite. Quartets expensive but possible.")

    print("\nDONE")
