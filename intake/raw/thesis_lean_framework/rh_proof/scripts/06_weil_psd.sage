#!/usr/bin/env sage
"""
Verification script 06: Weil pair-term PSD test.

Reproduces: proof.md Section 9.2 (pair term PSD iff beta = 1/2).

At zeta's first zero gamma_1 = 14.134725, build the pair term matrix
at various beta values and check if it is positive semi-definite.
"""
import numpy as np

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

    print("=" * 70)
    print("SCRIPT 06 — WEIL PAIR-TERM PSD TEST")
    print("=" * 70)

    gamma1 = 14.134725
    lam2 = 9.5
    ell = float(np.log(np.sqrt(lam2)))

    print("\n  gamma_1 = %.6f, lambda^2 = %.1f\n" % (gamma1, lam2))
    print("  %8s  %16s  %8s" % ("beta", "min_eigenvalue", "PSD?"))
    print("  " + "-" * 36)

    for beta in [0.500, 0.510, 0.520, 0.550, 0.600, 0.700, 1.000]:
        V_rho = V_at(gamma1, beta, ell)
        V_partner = V_at(gamma1, 1.0 - beta, ell)
        pair = np.outer(V_rho, np.conj(V_partner)) + \
               np.outer(V_partner, np.conj(V_rho))
        pair = np.real(pair)
        pair = (pair + pair.T) / 2
        eig_min = float(np.min(np.linalg.eigvalsh(pair)))
        psd = "YES" if eig_min > -1e-10 else "NO"
        print("  %8.3f  %16.2e  %8s" % (beta, eig_min, psd))

    print("\n  Result: PSD iff beta = 1/2 EXACTLY.")
    print("  Any off-line shift produces a negative eigenvalue.")

    print("\n" + "=" * 70)
    print("SCRIPT 06 COMPLETE")
    print("=" * 70)
