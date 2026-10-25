#!/usr/bin/env sage
"""
Receipt 193b: SEPARATED ASSEMBLY — Eisenstein vs cuspidal

193 crashed to zero at s=1/2 because the EULER PRODUCT doesn't
converge for Re(s) ≤ 1. The crash was the product diverging,
not the ζ-zero emerging (receipt 155: zeros = S→∞ emergence).

FIX: separate the 15-dim determinant into:
  - Eisenstein factor: eigenvalue ℓ+1 → (1-ℓ^{-s})(1-ℓ^{1-s}) → ζ(s)ζ(s-1)
  - Cuspidal factors: eigenvalues a_ℓ(f) → (1-a_ℓ·ℓ^{-s}+ℓ^{1-2s}) → L(f,s)

Use Sage's Newforms to get eigenvalues in the shared eigenbasis.
Track cuspidal partial products separately.
Also: use Sage's L-function evaluator for actual values at s=1/2+iγ₁.
"""

import numpy as np

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 193b — SEPARATED ASSEMBLY")
    print("=" * 74)

    # Get eigenforms
    N_forms = Newforms(167, 2, names='a')
    print("  %d Galois orbits of newforms at level 167" % len(N_forms))

    # === A. EIGENVALUE TABLE ===
    print("\n=== A. HECKE EIGENVALUES AT SMALL PRIMES ===\n")

    primes_test = list(prime_range(2, 50))
    primes_test = [p for p in primes_test if p != 167]

    print("  %5s  %8s" % ("ℓ", "ℓ+1 (Eis)"), end="")
    for i, f in enumerate(N_forms):
        print("  %10s" % ("f_%d" % i), end="")
    print()
    print("  " + "-" * (15 + 12 * len(N_forms)))

    for ell in primes_test[:10]:
        print("  %5d  %8d" % (ell, ell + 1), end="")
        for f in N_forms:
            # Get eigenvalue at ℓ — may be in a number field
            a_ell = f[ell]
            # If in a number field, get all embeddings
            if hasattr(a_ell, 'complex_embeddings'):
                embs = a_ell.complex_embeddings()
                print("  %10s" % ("%.3f+..." % float(embs[0].real())), end="")
            else:
                print("  %10.4f" % float(a_ell), end="")
        print()

    # === B. CUSPIDAL EULER PRODUCT AT s=2 (convergent) ===
    print("\n=== B. CUSPIDAL PARTIAL PRODUCTS AT s = 2 ===\n")

    s_val = 2.0
    primes_ep = list(prime_range(2, 200))
    primes_ep = [p for p in primes_ep if p != 167]

    # For each Galois orbit, track the partial L-function product
    print("  %5s  %5s  %14s  %14s" %
          ("ℓ", "|S|", "|Eis product|", "|Cusp product|"))
    print("  " + "-" * 42)

    eis_prod = complex(1, 0)
    cusp_prods = [complex(1, 0) for _ in N_forms]

    for i, ell in enumerate(primes_ep[:40]):
        u = complex(ell) ** (-s_val)

        # Eisenstein: (1-u)^{-1} (1-ℓu)^{-1} = ζ_ℓ(s) ζ_ℓ(s-1)
        eis_local = (1 - u) * (1 - ell * u)
        eis_prod *= 1.0 / eis_local

        # Cuspidal: for each form, (1 - a_ℓ u + ℓ u²)^{-1}
        for j, f in enumerate(N_forms):
            a_ell = f[ell]
            if hasattr(a_ell, 'complex_embeddings'):
                # Take product over all embeddings (= the norm)
                for emb_val in a_ell.complex_embeddings():
                    a_float = complex(emb_val)
                    local = 1 - a_float * u + ell * u**2
                    cusp_prods[j] *= 1.0 / local
            else:
                a_float = complex(float(a_ell))
                local = 1 - a_float * u + ell * u**2
                cusp_prods[j] *= 1.0 / local

        total_cusp = 1.0
        for cp in cusp_prods:
            total_cusp *= abs(cp)

        if i < 10 or (i+1) % 10 == 0:
            print("  %5d  %5d  %14.6f  %14.6f" %
                  (ell, i+1, abs(eis_prod), total_cusp))

    # === C. ACTUAL L-VALUES VIA SAGE ===
    print("\n=== C. L-VALUES AT s=1 (from Sage, analytic continuation) ===\n")

    for i, f in enumerate(N_forms):
        try:
            L = f.lseries()
            L_at_1 = L(1)
            print("  f_%d: L(f, 1) = %s" % (i, L_at_1))
        except Exception as e:
            print("  f_%d: L-value computation failed: %s" % (i, str(e)[:60]))

    # === D. ζ VALUES FOR COMPARISON ===
    print("\n=== D. ζ VALUES ===\n")

    from mpmath import zeta as mpzeta, mp
    mp.dps = 15

    for s_test in [2.0, 1.5, complex(0.5, 14.134725)]:
        z = mpzeta(s_test)
        print("  ζ(%s) = %s" % (s_test, z))

    # === E. THE FULL FACTORIZATION AT s=2 ===
    print("\n=== E. CHECK: ζ(2)·ζ(1) × ∏L(f,2) vs Hasse-Weil at s=2 ===\n")

    # ζ(2) = π²/6
    zeta2 = float(mpzeta(2))
    # ζ(1) = pole, but the partial Euler product gives the Mertens-like growth
    print("  ζ(2) = %.10f (= π²/6)" % zeta2)
    print("  Eis partial product at 40 primes: %.6f" % abs(eis_prod))
    print("  Cusp partial product at 40 primes: %.6f" % total_cusp)
    print("  Eis × Cusp = %.6f" % (abs(eis_prod) * total_cusp))

    print("\nDONE")
