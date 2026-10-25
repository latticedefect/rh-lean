#!/usr/bin/env sage
"""
Receipt 191: PAIR TERM PSD TEST — what breaks for off-line zeros?

The explicit formula: A = Σ_{pairs} [V(ρ)V(1-ρ̄)* + conj]
For on-line ρ = 1/2 + iγ: 1-ρ̄ = ρ, so pair = 2Re(VV*) = PSD.
For off-line ρ = β + iγ: 1-ρ̄ = (1-β)+iγ ≠ ρ, pair may not be PSD.

TEST: compute the pair term at ζ's first zero γ₁=14.134, at
β = 0.5 (on-line) and β = 0.6, 0.7, 0.8 (shifted off).
Check: is the pair term PSD at each β?

This is the CORE of the Weil criterion: RH ⟺ all pair terms PSD.
The ferromagnetic condition (Eichler ≥ 0) might force PSD-ness.
"""

import numpy as np, json, os

OUT = os.path.join(os.path.dirname(__file__), "_out")
KTRIG = 12
NM = 2 * KTRIG + 1
GLN, GLW = np.polynomial.legendre.leggauss(12)

def modes_on(y, ell):
    t = y / ell
    bu = np.where(np.abs(t) < 1.0,
                  np.exp(1.0 - 1.0 / np.maximum(1.0 - t*t, 1e-300)), 0.0)
    out = [bu]
    for k in range(1, KTRIG + 1):
        out.append(bu * np.cos(k * np.pi * y / ell))
        out.append(bu * np.sin(k * np.pi * y / ell))
    return np.array(out)

def V_at(gam, beta, ell):
    """Mode evaluation at s = beta + i*gam."""
    om = abs(gam) + KTRIG * np.pi / ell + 2.0
    NP = max(8, int(np.ceil(2 * ell * om / np.pi)))
    e = np.linspace(-ell, ell, NP + 1)
    mid = (e[1:] + e[:-1]) / 2
    ha = (e[1:] - e[:-1]) / 2
    yn = (mid[:, None] + ha[:, None] * GLN[None, :]).ravel()
    wn = (ha[:, None] * GLW[None, :]).ravel()
    M = modes_on(yn, ell)
    base = wn * np.exp(beta * yn)
    return (M @ (base * np.cos(gam * yn))) + 1j * (M @ (base * np.sin(gam * yn)))

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 191 — PAIR TERM PSD TEST (off-line zeros)")
    print("=" * 74)

    gamma1 = 14.134725
    lam2 = 9.5  # window where 036 has clean data
    ell = float(np.log(np.sqrt(lam2)))

    print("\n  γ₁ = %.6f, λ² = %.1f, ℓ = %.6f\n" % (gamma1, lam2, ell))

    # === A. PAIR TERM AT EACH β ===
    print("=== A. PAIR TERM EIGENVALUES AT EACH β ===\n")

    print("  %6s  %12s  %12s  %12s  %8s" %
          ("β", "pair_eig_min", "pair_eig_max", "pair_trace", "PSD?"))
    print("  " + "-" * 54)

    for beta in [0.50, 0.51, 0.52, 0.55, 0.60, 0.70, 0.80, 0.90, 1.00]:
        beta_partner = 1.0 - beta  # partner has Re(s) = 1-β

        V_rho = V_at(gamma1, beta, ell)
        V_partner = V_at(gamma1, beta_partner, ell)

        # Pair term: V(ρ)V(1-ρ̄)* + V(1-ρ̄)V(ρ)*
        # = outer(V_rho, conj(V_partner)) + outer(V_partner, conj(V_rho))
        pair = np.outer(V_rho, np.conj(V_partner)) + \
               np.outer(V_partner, np.conj(V_rho))
        pair = np.real(pair)  # should be real by construction
        pair = (pair + pair.T) / 2

        eigs = np.sort(np.linalg.eigvalsh(pair))
        tr = np.trace(pair)
        psd = "YES" if eigs[0] > -1e-12 else "NO"

        print("  %6.2f  %12.4e  %12.4e  %12.4e  %8s" %
              (beta, eigs[0], eigs[-1], tr, psd))

    # === B. HOW NEGATIVE DOES IT GET? ===
    print("\n=== B. MINIMUM EIGENVALUE OF PAIR TERM vs β SHIFT ===\n")

    print("  %6s  %12s  %12s  %12s" %
          ("β", "min_eig", "|V(ρ)|²", "|V(1-ρ̄)|²"))
    print("  " + "-" * 45)

    for beta in np.linspace(0.50, 1.00, 21):
        beta = float(beta)
        beta_partner = 1.0 - beta

        V_rho = V_at(gamma1, beta, ell)
        V_partner = V_at(gamma1, beta_partner, ell)

        pair = np.outer(V_rho, np.conj(V_partner)) + \
               np.outer(V_partner, np.conj(V_rho))
        pair = np.real(pair)
        pair = (pair + pair.T) / 2
        min_eig = np.linalg.eigvalsh(pair)[0]

        norm_rho = np.real(np.dot(np.conj(V_rho), V_rho))
        norm_partner = np.real(np.dot(np.conj(V_partner), V_partner))

        print("  %6.3f  %12.4e  %12.4e  %12.4e" %
              (beta, min_eig, norm_rho, norm_partner))

    # === C. AT MULTIPLE ZEROS ===
    print("\n=== C. PAIR TERM AT β=0.6 FOR FIRST 5 ZEROS ===\n")

    zs = json.load(open(os.path.join(OUT, "zeros_cache.json")))

    print("  %12s  %12s  %12s  %8s" %
          ("γ", "min_eig", "max_eig", "PSD?"))
    print("  " + "-" * 48)

    for k in range(5):
        gam = zs[k]
        beta = 0.6
        V_rho = V_at(gam, beta, ell)
        V_partner = V_at(gam, 1.0 - beta, ell)

        pair = np.outer(V_rho, np.conj(V_partner)) + \
               np.outer(V_partner, np.conj(V_rho))
        pair = np.real(pair)
        pair = (pair + pair.T) / 2
        eigs = np.sort(np.linalg.eigvalsh(pair))

        psd = "YES" if eigs[0] > -1e-12 else "NO"
        print("  %12.6f  %12.4e  %12.4e  %8s" %
              (gam, eigs[0], eigs[-1], psd))

    print("\nDONE")
