#!/usr/bin/env sage
"""
Receipt 188: LI COEFFICIENTS FROM THE BRANDT DATA

Li's criterion: RH ⟺ λ_n > 0 for all n ≥ 1, where
  λ_n = Σ_ρ [1 - (1 - 1/ρ)^n]
summed over nontrivial zeros ρ of ζ(s).

Equivalent formulation (Bombieri-Lagarias):
  λ_n = 1 - 1 - (n/2)ln π + (n/2)ψ(n/2+1) - Σ_ρ [1-(1-1/ρ)^n]
Or via the explicit formula:
  λ_n = n/2 · ln(4π) + n/2 · (ψ(n/2) + 1/n - γ) - 1 - Σ_ρ [1-(1-1/ρ)^n]

Compute λ_n from the cached zeros (036's zeros_cache.json).
Check: are they all positive? How fast do they grow?
Does the Brandt module's structure constrain them?
"""

import math, json, os
from mpmath import mp, mpf, mpc, psi as mppsi, log as mlog, pi as mpi, euler as meuler

mp.dps = 30

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 188 — LI COEFFICIENTS")
    print("=" * 74)

    OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
    zs = json.load(open(os.path.join(OUT, "zeros_cache.json")))
    N_zeros = len(zs)
    print("  Using %d cached zeros of ζ(s)" % N_zeros)

    # === A. COMPUTE λ_n DIRECTLY FROM ZEROS ===
    print("\n=== A. λ_n = Σ_ρ [1 - (1-1/ρ)^n] ===\n")

    # Each zero ρ = 1/2 + iγ (assuming RH for the computation)
    # 1 - 1/ρ = 1 - 1/(1/2+iγ) = 1 - (1/2-iγ)/(1/4+γ²)
    #         = 1 - 2(1/2-iγ)/(1+4γ²)... let me just compute numerically

    print("  %4s  %14s  %14s  %8s" %
          ("n", "λ_n (zeros)", "λ_n (formula)", "positive?"))
    print("  " + "-" * 44)

    li_from_zeros = []
    li_from_formula = []

    for n in range(1, 51):
        # From zeros: λ_n = Σ_ρ [1 - (1-1/ρ)^n]
        # Sum over pairs ρ, 1-ρ (conjugate pairs)
        val_z = mpf(0)
        for gam in zs:
            rho = mpc(0.5, gam)
            rho_bar = mpc(0.5, -gam)
            term = (1 - (1 - 1/rho)**n) + (1 - (1 - 1/rho_bar)**n)
            val_z += term.real  # imaginary parts cancel

        # From Bombieri-Lagarias formula:
        # λ_n = 1 + n/2 · [ln π - ψ(1+n/2)] - Σ ...
        # Actually, the simpler Keiper-Li formula:
        # λ_n = Σ_ρ [1-(1-1/ρ)^n] (just the zero sum)
        # and independently:
        # λ_n = n · [1 - (1-ln(4π))/2] + ... (the "arithmetic" side)

        # For now just use the zero sum. The formula side needs
        # careful handling of the log-derivative of ξ(s).

        pos = "YES" if val_z > 0 else "NO"
        li_from_zeros.append(float(val_z))

        if n <= 20 or n % 10 == 0:
            print("  %4d  %14.8f  %14s  %8s" %
                  (n, float(val_z), "—", pos))

    # === B. GROWTH RATE ===
    print("\n=== B. GROWTH RATE OF λ_n ===\n")

    print("  %4s  %14s  %14s  %14s" %
          ("n", "λ_n", "λ_n/n", "λ_n/(n·ln n)"))
    print("  " + "-" * 50)

    for n in range(1, 51):
        val = li_from_zeros[n-1]
        ratio_n = val / n if n > 0 else 0
        ratio_nln = val / (n * math.log(n)) if n > 1 else 0
        if n <= 15 or n % 5 == 0:
            print("  %4d  %14.8f  %14.8f  %14.8f" %
                  (n, val, ratio_n, ratio_nln))

    # === C. ARE ALL λ_n POSITIVE? ===
    print("\n=== C. POSITIVITY CHECK ===\n")

    all_pos = all(v > 0 for v in li_from_zeros)
    min_val = min(li_from_zeros)
    min_idx = li_from_zeros.index(min_val) + 1

    print("  All λ_n positive (n=1..50): %s" % ("YES" if all_pos else "NO"))
    print("  Minimum λ_n: %.8f at n=%d" % (min_val, min_idx))
    print("  Maximum λ_n: %.8f at n=%d" %
          (max(li_from_zeros), li_from_zeros.index(max(li_from_zeros)) + 1))

    if not all_pos:
        neg = [(i+1, v) for i, v in enumerate(li_from_zeros) if v <= 0]
        print("  NEGATIVE values at n = %s" % [n for n, v in neg])

    # === D. TRUNCATION EFFECT ===
    print("\n=== D. TRUNCATION: how many zeros needed for stable λ_n? ===\n")

    # Compute λ_5 with increasing number of zeros
    print("  λ_5 vs number of zeros used:")
    print("  %8s  %14s  %14s" % ("N_zeros", "λ_5", "change"))
    print("  " + "-" * 40)

    prev = 0
    for nz in [10, 20, 50, 100, 200, 500, len(zs)]:
        nz = min(nz, len(zs))
        val = mpf(0)
        for k in range(nz):
            gam = zs[k]
            rho = mpc(0.5, gam)
            rho_bar = mpc(0.5, -gam)
            term = (1 - (1 - 1/rho)**5) + (1 - (1 - 1/rho_bar)**5)
            val += term.real
        change = float(val) - prev
        print("  %8d  %14.8f  %14.2e" % (nz, float(val), change))
        prev = float(val)

    # === E. CONNECTION TO BRANDT MODULE ===
    print("\n=== E. BRANDT CONNECTION ===\n")

    print("  The explicit formula A = Σ_ρ 2Re(V_ρ V_ρ*) (036 identity-checked)")
    print("  connects the ζ-zeros to the Weil matrix A = B - T_P - A_arch.")
    print()
    print("  Li's λ_n = Σ_ρ [1-(1-1/ρ)^n] weights each zero by a polynomial.")
    print("  The Weil matrix A weights each zero by |V_ρ|² (the mode-zero overlap).")
    print()
    print("  Both are positive iff the same zeros cooperate:")
    print("  A ≥ 0 at every window ⟺ λ_n > 0 for all n ⟺ RH")
    print()
    print("  The Brandt module enters through V_ρ: the mode-zero overlap")
    print("  is computed on the Slepian-type basis, whose concentration")
    print("  properties depend on the prime distribution (T_P in A),")
    print("  which is controlled by the Hecke eigenvalues of B₂(167).")

    print("\nDONE")
