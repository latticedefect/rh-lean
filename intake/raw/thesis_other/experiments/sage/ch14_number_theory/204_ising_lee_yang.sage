#!/usr/bin/env sage
"""
Receipt 204: ISING MODEL ON B₂(167) — Lee-Yang zeros directly

The Ising partition function on the Brandt graph:
  Z(β, z) = Σ_{σ∈{±1}^15} exp(β Σ T₂(i,j)σ_iσ_j) · z^{Σσ_i}

With Eichler couplings T₂(i,j) ≥ 0 = ferromagnetic.
Lee-Yang theorem: ALL zeros of Z in the complex z-plane lie on |z|=1.

2^15 = 32768 configurations. Z is a polynomial in z of degree 15.
Find its roots. Check: are they on |z| = 1?

The Curie temperature: where the zeros first touch the real axis.
"""

import numpy as np
import math

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 204 — ISING ON B₂(167): LEE-YANG ZEROS")
    print("=" * 74)

    B167 = BrandtModule(167)
    T2 = np.array(B167.hecke_matrix(2), dtype=float)
    dim = 15

    print("  %d vertices, 2^%d = %d configurations" % (dim, dim, 2**dim))
    print("  T₂ entries ≥ 0: %s (Eichler)" %
          ("YES" if np.min(T2) >= 0 else "NO"))

    # Enumerate all 2^15 configurations
    # σ_i ∈ {-1, +1}. Encode as bits: bit i = 0 → σ_i = -1, bit i = 1 → σ_i = +1

    def config_to_spins(n, dim):
        return np.array([1 if (n >> i) & 1 else -1 for i in range(dim)], dtype=float)

    # For each configuration: compute energy and magnetization
    print("  Computing energies and magnetizations...", flush=True)

    # Z(β, z) = Σ_config e^{β·E_config} · z^{M_config}
    # where E = Σ_{i,j} T₂(i,j) σ_i σ_j (the Ising energy with + sign for ferromagnetic)
    # M = Σ_i σ_i (magnetization, ranges from -15 to +15)

    # Group by magnetization: Z(β, z) = Σ_{M=-15}^{15} c_M(β) · z^{(M+15)/2}
    # Actually z^M where M ∈ {-15,...,15}. Multiply by z^15 to get a polynomial:
    # z^15 · Z(β, z) = Σ c_M(β) · z^{M+15} = polynomial of degree 30 in z.

    # Or: use z = e^h. Then Z = Σ w_M · z^M where w_M = Σ_{configs with mag M} e^{βE}.

    # Collect weights by magnetization
    max_mag = dim  # magnetization ranges from -dim to +dim in steps of 2

    for beta in [0.1, 0.5, 1.0, 1.5, 2.0, 3.0, 5.0]:
        # Compute w_M for each magnetization value
        weights = {}  # M → Σ e^{βE} over configs with that M

        for n in range(2**dim):
            sigma = config_to_spins(n, dim)
            M = int(np.sum(sigma))
            E = float(sigma @ T2 @ sigma)  # quadratic form
            boltzmann = math.exp(beta * E) if beta * E < 500 else float('inf')

            if M not in weights:
                weights[M] = 0.0
            if boltzmann < float('inf'):
                weights[M] += boltzmann

        # Build polynomial in z: Z(β, z) = Σ w_M · z^M
        # Shift: let u = z, then Z = Σ w_M · u^M for M ∈ {-15,-13,...,13,15}
        # Multiply by u^15: u^15 · Z = Σ w_M · u^{M+15} = polynomial degree 30

        mag_values = sorted(weights.keys())
        shift = dim  # shift by dim to make non-negative powers

        # Build coefficient array for polynomial in u
        coeffs = np.zeros(2 * dim + 1)
        for M in mag_values:
            idx = M + shift
            if 0 <= idx < len(coeffs):
                coeffs[idx] = weights[M]

        # Find roots of the polynomial
        # Remove leading/trailing zeros
        while len(coeffs) > 1 and coeffs[-1] == 0:
            coeffs = coeffs[:-1]
        while len(coeffs) > 1 and coeffs[0] == 0:
            coeffs = coeffs[1:]

        if len(coeffs) < 2:
            print("  β=%.1f: degenerate polynomial" % beta)
            continue

        roots = np.roots(coeffs[::-1])  # np.roots wants highest degree first
        # The roots of u^15·Z(z) include u=0 (from the shift) — remove those
        roots = roots[np.abs(roots) > 1e-10]

        # Check: are roots on |z| = 1?
        root_radii = np.abs(roots)
        on_circle = np.sum(np.abs(root_radii - 1.0) < 0.01)
        off_circle = len(roots) - on_circle

        # Find the root closest to the real axis (smallest |Im|)
        if len(roots) > 0:
            real_parts = roots.real
            imag_parts = roots.imag
            closest_real = roots[np.argmin(np.abs(imag_parts))]
            min_imag = np.min(np.abs(imag_parts))
        else:
            min_imag = float('inf')
            closest_real = 0

        print("  β=%4.1f: %d roots, %d on |z|=1 (%d off), min|Im|=%.4f, closest=%.3f%+.3fi" %
              (beta, len(roots), on_circle, off_circle, min_imag,
               closest_real.real, closest_real.imag))

    # === THE CURIE POINT ===
    print("\n=== CURIE POINT: where do zeros first touch the real axis? ===\n")

    print("  Sweep β to find where min|Im(root)| → 0:\n")
    print("  %6s  %10s  %10s  %10s" %
          ("β", "min|Im|", "closest Re", "on |z|=1?"))
    print("  " + "-" * 40)

    for beta_val in np.linspace(0.1, 5.0, 20):
        beta = float(beta_val)
        weights = {}
        for n in range(2**dim):
            sigma = config_to_spins(n, dim)
            M = int(np.sum(sigma))
            E = float(sigma @ T2 @ sigma)
            bw = beta * E
            if bw < 500:
                boltzmann = math.exp(bw)
            else:
                boltzmann = 1e200
            weights[M] = weights.get(M, 0.0) + boltzmann

        coeffs = np.zeros(2 * dim + 1)
        for M in sorted(weights.keys()):
            idx = M + dim
            if 0 <= idx < len(coeffs):
                coeffs[idx] = weights[M]

        while len(coeffs) > 1 and coeffs[-1] == 0:
            coeffs = coeffs[:-1]
        while len(coeffs) > 1 and coeffs[0] == 0:
            coeffs = coeffs[1:]

        if len(coeffs) < 2:
            continue

        roots = np.roots(coeffs[::-1])
        roots = roots[np.abs(roots) > 1e-10]

        if len(roots) == 0:
            continue

        # Roots on/near |z|=1
        circle_roots = roots[np.abs(np.abs(roots) - 1.0) < 0.05]
        if len(circle_roots) > 0:
            min_imag = np.min(np.abs(circle_roots.imag))
            closest = circle_roots[np.argmin(np.abs(circle_roots.imag))]
            on_c = "YES"
        else:
            min_imag = np.min(np.abs(roots.imag))
            closest = roots[np.argmin(np.abs(roots.imag))]
            on_c = "no"

        print("  %6.2f  %10.4f  %10.4f  %10s" %
              (beta, min_imag, closest.real, on_c))

    print("\nDONE")
