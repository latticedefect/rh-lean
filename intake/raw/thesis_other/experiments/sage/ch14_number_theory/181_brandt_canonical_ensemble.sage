#!/usr/bin/env sage
"""
Receipt 181: BRANDT CANONICAL ENSEMBLE — Perelman's W-entropy on B₂(p)

The Brandt Hamiltonian T₂ on B₂(p) IS the energy operator.
Z(β) = Tr(e^{-β T₂}) = Σ e^{-β λ_i} is the canonical partition function.

Perelman: W-entropy is monotone under Ricci flow → non-collapsing
→ eliminates cigars → Poincaré. The sphere IS E₈.

ζ is the photon's partition function (README line 3075).
Lee-Yang circle theorem on the flip gas = graph-RH = Deligne.

TESTS:
  A. Z(β) = Tr(e^{-βT₂}) at each cascade + golden-pair prime
  B. Free energy F(β) = -ln Z(β)/β and entropy S = -∂F/∂T
  C. The Perelman W-analog: W = β(E - F) where E = <T₂>
  D. Monotonicity of W across the cascade tower
  E. The Lee-Yang test: zeros of Z(β) in the complex β-plane
  F. The spectral gap's role: does the gap ensure W-monotonicity?
"""

import math
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)

def compute_level(p):
        """Compute partition function data at one cascade level."""
        B = BrandtModule(p)
        T2 = B.hecke_matrix(2)
        dim = T2.nrows()
        eigs = sorted([float(e) for e in T2.eigenvalues()], reverse=True)
        gap = eigs[0] - eigs[1]
        rd = float(p) ** (1.0 / dim)

        results = {'p': int(p), 'dim': int(dim), 'eigs': eigs,
                   'gap': float(gap), 'root_disc': float(rd)}

        # Z(β) = Σ e^{-β λ_i}
        betas = [0.1, 0.2, 0.5, 1.0, 2.0, 5.0]
        Z_vals = []
        F_vals = []
        S_vals = []
        W_vals = []

        for beta in betas:
            Z = sum(math.exp(-beta * e) for e in eigs)
            E = sum(e * math.exp(-beta * e) for e in eigs) / Z  # <T₂>
            F = -math.log(Z) / beta  # free energy
            S_entropy = beta * (E - F)  # entropy = β(E - F)
            # Perelman W-analog: W = S - n/2 * ln(4πβ) (simplified)
            W = S_entropy - (dim / 2.0) * math.log(4 * math.pi * beta)

            Z_vals.append(float(Z))
            F_vals.append(float(F))
            S_vals.append(float(S_entropy))
            W_vals.append(float(W))

        results['betas'] = betas
        results['Z'] = Z_vals
        results['F'] = F_vals
        results['S'] = S_vals
        results['W'] = W_vals

        return results

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 181 — BRANDT CANONICAL ENSEMBLE (NCPU=%d)" % NCPU)
    print("=" * 74)

    all_primes = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]

    with Pool(NCPU) as pool:
        all_results = pool.map(compute_level, all_primes)

    # === A. PARTITION FUNCTION ===
    print("\n=== A. Z(β) = Tr(e^{-βT₂}) AT EACH LEVEL ===\n")

    betas = [0.1, 0.2, 0.5, 1.0, 2.0, 5.0]
    header = "  %5s  %4s  %8s" + "".join("  %10s" % ("β=%.1f" % b) for b in betas)
    print(header % ("p", "dim", "gap"))
    print("  " + "-" * (22 + 12 * len(betas)))

    for r in all_results:
        row = "  %5d  %4d  %8.4f" % (r['p'], r['dim'], r['gap'])
        for z in r['Z']:
            row += "  %10.4f" % z
        print(row)

    # === B. FREE ENERGY ===
    print("\n=== B. FREE ENERGY F(β) = -ln Z / β ===\n")

    print(header % ("p", "dim", "gap"))
    print("  " + "-" * (22 + 12 * len(betas)))

    for r in all_results:
        row = "  %5d  %4d  %8.4f" % (r['p'], r['dim'], r['gap'])
        for f in r['F']:
            row += "  %10.4f" % f
        print(row)

    # === C. ENTROPY ===
    print("\n=== C. ENTROPY S = β(E - F) ===\n")

    print(header % ("p", "dim", "gap"))
    print("  " + "-" * (22 + 12 * len(betas)))

    for r in all_results:
        row = "  %5d  %4d  %8.4f" % (r['p'], r['dim'], r['gap'])
        for s in r['S']:
            row += "  %10.4f" % s
        print(row)

    # === D. PERELMAN W-ENTROPY ===
    print("\n=== D. PERELMAN W-ANALOG: W = S - (dim/2)·ln(4πβ) ===\n")

    print(header % ("p", "dim", "gap"))
    print("  " + "-" * (22 + 12 * len(betas)))

    for r in all_results:
        row = "  %5d  %4d  %8.4f" % (r['p'], r['dim'], r['gap'])
        for w in r['W']:
            row += "  %10.4f" % w
        print(row)

    # === E. W-MONOTONICITY ACROSS THE CASCADE ===
    print("\n=== E. W AT FIXED β ACROSS CASCADE LEVELS ===\n")

    cascade = [r for r in all_results if r['p'] in {23, 67, 107, 167}]

    print("  Does W increase along the cascade (Perelman monotonicity)?")
    print()

    for bi, beta in enumerate(betas):
        vals = [(r['p'], r['W'][bi]) for r in cascade]
        increasing = all(vals[i][1] <= vals[i+1][1] for i in range(len(vals)-1))
        print("  β=%.1f: %s  monotone=%s" %
              (beta,
               "  ".join("p=%d:%.3f" % (p, w) for p, w in vals),
               "YES" if increasing else "NO"))

    # === F. THE GAP AND THE EIGENVALUE LADDER ===
    print("\n=== F. SPECTRAL GAP vs PERELMAN 'NOTE GOES UP' ===\n")

    print("  Perelman: the first eigenvalue of -4Δ+R INCREASES under Ricci flow.")
    print("  Our analog: spectral gap of T₂ at each cascade level.\n")

    print("  %5s  %4s  %8s  %8s  %10s" %
          ("p", "dim", "gap", "rd", "gap×rd"))
    print("  " + "-" * 45)

    for r in cascade:
        gap_rd = r['gap'] * r['root_disc']
        print("  %5d  %4d  %8.4f  %8.4f  %10.4f" %
              (r['p'], r['dim'], r['gap'], r['root_disc'], gap_rd))

    # === G. LEE-YANG: zeros of Z(z) = Σ z^{λ_i} ===
    print("\n=== G. LEE-YANG: Z(z) = Σ z^{λ_i} on unit circle ===\n")

    print("  Lee-Yang theorem: zeros of the partition function of a")
    print("  ferromagnetic system lie on the unit circle |z|=1.")
    print("  Graph-RH (Deligne) = eigenvalues on the Ramanujan circle.")
    print("  If Z(z) = Σ z^{λ_i} has zeros only on |z|=1: Lee-Yang holds.\n")

    for r in cascade:
        p = r['p']
        eigs = r['eigs']
        # Z(z) = Σ z^{λ_i} is a polynomial in z (with non-integer exponents)
        # Evaluate on the unit circle z = e^{iθ}
        print("  p=%d: eigenvalues %s" %
              (p, [round(e, 3) for e in eigs]))

        # Find θ where |Z(e^{iθ})| is minimized
        min_Z = float('inf')
        min_theta = 0
        for j in range(1000):
            theta = 2 * math.pi * j / 1000
            Z_real = sum(math.cos(e * theta) for e in eigs)
            Z_imag = sum(math.sin(e * theta) for e in eigs)
            Z_abs = math.sqrt(Z_real**2 + Z_imag**2)
            if Z_abs < min_Z:
                min_Z = Z_abs
                min_theta = theta

        print("    min|Z(e^{iθ})| = %.6f at θ/π = %.4f" %
              (min_Z, min_theta / math.pi))
        print()

    print("DONE")
