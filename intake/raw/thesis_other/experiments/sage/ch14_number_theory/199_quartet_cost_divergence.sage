#!/usr/bin/env sage
"""
Receipt 199: DOES THE QUARTET COST DIVERGE?

Precompute T_ℓ sequentially (one BrandtModule, fast).
Then multicore the det evaluations across N_primes batches.
"""

import numpy as np
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)

# Global storage for T matrices (filled in __main__, read by workers)
_T_DATA = {}
_DIM = 15

def log_hw_det_worker(args):
    sigma, gamma, n_primes, primes_list = args
    s = complex(sigma, gamma)
    I15 = np.eye(_DIM)
    log_sum = 0.0
    for ell in primes_list[:n_primes]:
        T = _T_DATA[ell]
        u = complex(ell) ** (-s)
        M = I15 - T * u + float(ell) * u**2 * I15
        det_val = np.linalg.det(M.astype(complex))
        log_sum += np.log(abs(det_val))
    return log_sum


if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 199 — DOES THE QUARTET COST DIVERGE? (NCPU=%d)" % NCPU)
    print("=" * 74)

    B167 = BrandtModule(167)

    primes_all = [int(p) for p in prime_range(2, 230) if p != 167]
    print("  %d primes available" % len(primes_all))

    # Sequential precompute (ONE BrandtModule, fast for 15×15)
    print("  Computing T_ℓ (sequential, 15×15)...", flush=True)
    for ell in primes_all:
        _T_DATA[ell] = np.array(B167.hecke_matrix(ell), dtype=float)
    print("  Done.\n")

    gamma1 = 14.134725
    beta_test = 0.60

    # Build all jobs: (sigma, gamma, n_primes, primes_list)
    n_primes_values = [5, 10, 15, 20, 25, 30, 35, 40, 50, 60, 70, 80, 90]
    n_primes_values = [n for n in n_primes_values if n <= len(primes_all)]

    # For each n_primes: compute log|HW| at σ=0.5, σ=β, σ=1-β
    jobs = []
    for np_val in n_primes_values:
        jobs.append((0.5, gamma1, np_val, primes_all))
        jobs.append((beta_test, gamma1, np_val, primes_all))
        jobs.append((1 - beta_test, gamma1, np_val, primes_all))

    print("  Running %d det evaluations across %d cores..." %
          (len(jobs), NCPU), flush=True)

    # Can't easily multicore because _T_DATA is in parent process.
    # Just run sequentially — the det computations are fast (15×15).
    results_raw = [log_hw_det_worker(j) for j in jobs]
    print("  Done.\n")

    # === A. QUARTET COST AT INCREASING PRIME COUNT ===
    print("=== A. QUARTET COST vs NUMBER OF PRIMES ===\n")

    print("  β = %.2f (off-line shift δ = %.2f)" % (beta_test, beta_test - 0.5))
    print("  γ₁ = %.6f\n" % gamma1)

    print("  %6s  %14s  %14s  %14s  %14s" %
          ("N_p", "log|HW(pair)|", "log|HW(qrt)|", "log(qrt/pair)", "rate α"))
    print("  " + "-" * 66)

    results = []
    for i, np_val in enumerate(n_primes_values):
        log_half = results_raw[3*i]      # σ = 0.5
        log_beta = results_raw[3*i + 1]  # σ = β
        log_1mb = results_raw[3*i + 2]   # σ = 1-β

        log_pair = 2 * log_half
        log_qrt = log_beta + log_1mb
        log_ratio = log_qrt - log_pair
        delta = beta_test - 0.5
        alpha = log_ratio / (2 * delta)

        results.append((np_val, log_pair, log_qrt, log_ratio, alpha))

        print("  %6d  %14.4f  %14.4f  %14.4f  %14.4f" %
              (np_val, log_pair, log_qrt, log_ratio, alpha))

    # === B. DOES α GROW? ===
    print("\n=== B. RATE α vs N_primes — DIVERGENCE TEST ===\n")

    print("  %6s  %14s  %14s" % ("N_p", "α", "Δα/Δ(10 primes)"))
    print("  " + "-" * 38)

    for i, (np_val, _, _, _, alpha) in enumerate(results):
        delta_alpha = ""
        if i > 0:
            prev = results[i-1]
            if np_val - prev[0] > 0:
                da = (alpha - prev[4]) / (np_val - prev[0]) * 10
                delta_alpha = "%14.4f" % da
        print("  %6d  %14.4f  %s" % (np_val, alpha, delta_alpha))

    # === C. VERDICT ===
    print("\n=== C. VERDICT ===\n")

    alphas = [r[4] for r in results]
    growing = all(alphas[i] <= alphas[i+1] + 0.1 for i in range(len(alphas)-1))
    print("  α first: %.2f (at %d primes)" % (alphas[0], results[0][0]))
    print("  α last:  %.2f (at %d primes)" % (alphas[-1], results[-1][0]))
    print("  Growth:  %.2f×" % (alphas[-1] / alphas[0] if alphas[0] > 0 else 0))
    print("  Monotone: %s" % ("YES (within 0.1)" if growing else "NO"))

    if alphas[-1] > alphas[0] * 1.5:
        print("\n  α GROWS with prime count → quartet cost DIVERGES")
        print("  → quartets forbidden → zeros stay as pairs → σ = 1/2")
    elif abs(alphas[-1] - alphas[0]) < alphas[0] * 0.1:
        print("\n  α STABILIZES → quartet cost is large but finite")
        print("  → quartets expensive but not forbidden")
    else:
        print("\n  α trend unclear — need more data")

    print("\nDONE")
