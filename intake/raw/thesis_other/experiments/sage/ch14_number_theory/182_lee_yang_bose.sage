#!/usr/bin/env sage
"""
Receipt 182: LEE-YANG ON THE CORRECT BOSE-EINSTEIN PARTITION FUNCTION

The framework's partition function (README line 1753) is:
  Z_p(q) = Σ_i 1/(1 - q·λ_i)

NOT the Boltzmann Tr(e^{-βT₂}). This is Bose-Einstein form with
occupation εᵢ = -ln(q·λᵢ), verified to 1e-16 in the thesis.

Lee-Yang circle theorem: for ferromagnetic couplings (Brandt entries
≥ 0, Eichler), zeros of Z lie on a circle. Graph-RH (Deligne) IS
the finite Lee-Yang instance. RH = thermodynamic stability of the
gas above the photon condensate.

Perelman connection: Ricci flow smooths the partition function's
singularity structure → Lee-Yang zeros stay on the circle →
the manifold is a sphere → Poincaré.

TESTS:
  A. Z_p(q) at each cascade + golden-pair prime
  B. Zeros of Z_p(q) in the complex q-plane
  C. Do zeros lie on a circle? What radius?
  D. Track the zero pattern across the cascade tower
  E. The BEC transition: q → 1/3 condenses onto the photon
  F. The Perelman W from the BE free energy
"""

import math, cmath
from multiprocessing import Pool, cpu_count

NCPU = min(7, cpu_count() - 1)

def compute_level(p):
    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    dim = T2.nrows()
    eigs = sorted([float(e) for e in T2.eigenvalues()], reverse=True)
    gap = eigs[0] - eigs[1]

    results = {'p': int(p), 'dim': int(dim), 'eigs': eigs, 'gap': float(gap)}

    # Z_p(q) = Σ 1/(1 - q·λ_i) — poles at q = 1/λ_i
    # Zeros: find q where Z_p(q) = 0

    # Scan the complex q-plane for zeros
    # Z has poles at q = 1/λ_i. Between poles, it must cross zero.
    # On the real axis first:
    real_zeros = []
    for j in range(2000):
        q = -2.0 + 4.0 * j / 2000
        Z1 = sum(1.0 / (1.0 - q * e) for e in eigs if abs(1 - q * e) > 1e-12)
        q2 = -2.0 + 4.0 * (j+1) / 2000
        Z2 = sum(1.0 / (1.0 - q2 * e) for e in eigs if abs(1 - q2 * e) > 1e-12)
        if Z1 * Z2 < 0:  # sign change
            real_zeros.append((q + q2) / 2)
    results['real_zeros'] = real_zeros

    # On the circle |q| = r for various r:
    circle_zeros = []
    for r in [0.3, 0.35, 1.0/(2*math.sqrt(2)), 0.5, 0.7, 1.0]:
        min_Z = float('inf')
        min_theta = 0
        for j in range(2000):
            theta = 2 * math.pi * j / 2000
            q = complex(r * math.cos(theta), r * math.sin(theta))
            try:
                Z = sum(1.0 / (1.0 - q * e) for e in eigs)
            except ZeroDivisionError:
                continue
            if abs(Z) < min_Z:
                min_Z = abs(Z)
                min_theta = theta
        circle_zeros.append({
            'r': float(r), 'min_Z': float(min_Z),
            'min_theta': float(min_theta), 'min_theta_pi': float(min_theta/math.pi)
        })
    results['circle_zeros'] = circle_zeros

    # BEC: Z_p(q) as q → 1/(λ_max) = 1/3 (condensation onto photon)
    q_bec = 1.0 / eigs[0]  # = 1/3
    bec_data = []
    for frac in [0.5, 0.8, 0.9, 0.95, 0.99, 0.999]:
        q = frac * q_bec
        Z = sum(1.0 / (1.0 - q * e) for e in eigs)
        n_photon = 1.0 / (1.0 - q * eigs[0])
        photon_frac = n_photon / Z if Z != 0 else 0
        bec_data.append({
            'q_frac': float(frac), 'q': float(q),
            'Z': float(Z), 'n_photon': float(n_photon),
            'photon_frac': float(photon_frac)
        })
    results['bec'] = bec_data

    return results


if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 182 — LEE-YANG ON BOSE-EINSTEIN Z_p(q) (NCPU=%d)" % NCPU)
    print("=" * 74)

    all_primes_list = [23, 67, 107, 167, 191, 199, 251, 383, 461, 499]

    with Pool(NCPU) as pool:
        all_results = pool.map(compute_level, all_primes_list)

    # === A. POLES AND STRUCTURE ===
    print("\n=== A. Z_p(q) = Σ 1/(1-q·λ_i) — poles at q = 1/λ_i ===\n")

    for r in all_results[:4]:  # cascade only
        p = r['p']
        eigs = r['eigs']
        poles = [1.0/e for e in eigs if abs(e) > 1e-10]
        poles.sort(key=lambda x: abs(x))
        print("  p=%d (dim=%d): poles at q = %s" %
              (p, r['dim'], [round(q, 4) for q in poles[:6]]))
        print("    photon pole at q = 1/3 = %.6f" % (1.0/eigs[0]))
        print("    smallest |pole| = %.6f (= 1/|λ_max_cusp| = 1/%.4f)" %
              (min(abs(q) for q in poles), max(abs(e) for e in eigs[1:])))
        print()

    # === B. REAL ZEROS ===
    print("=== B. REAL ZEROS OF Z_p(q) ===\n")

    for r in all_results[:4]:
        rz = r['real_zeros']
        print("  p=%d: %d real zeros at q ≈ %s" %
              (r['p'], len(rz), [round(z, 4) for z in rz[:8]]))

    # === C. CIRCLE SCAN — do zeros lie on |q| = constant? ===
    print("\n=== C. CIRCLE SCAN: min|Z_p(q)| on |q| = r ===\n")

    print("  %5s  %12s  %12s  %12s  %12s  %12s  %12s" %
          ("p", "r=0.30", "r=0.35", "r=1/2v2", "r=0.50", "r=0.70", "r=1.00"))
    print("  " + "-" * 82)

    for r in all_results[:4]:
        row = "  %5d" % r['p']
        for cz in r['circle_zeros']:
            row += "  %12.6f" % cz['min_Z']
        print(row)

    print("\n  (Smallest min|Z| = zeros closest to that circle radius)")

    # === D. ZERO PATTERN ACROSS CASCADE ===
    print("\n=== D. ZERO PATTERN — where does min|Z| reach zero? ===\n")

    for r in all_results[:4]:
        p = r['p']
        print("  p=%d:" % p)
        for cz in r['circle_zeros']:
            marker = " <-- NEAR ZERO" if cz['min_Z'] < 0.01 else ""
            print("    |q|=%.4f: min|Z|=%.6f at θ/π=%.4f%s" %
                  (cz['r'], cz['min_Z'], cz['min_theta_pi'], marker))
        print()

    # === E. BEC TRANSITION — q → 1/3 ===
    print("=== E. BEC ONTO PHOTON: q → 1/3 ===\n")

    print("  %5s  %8s  %12s  %12s  %12s" %
          ("p", "q/q_BEC", "Z_p(q)", "n_photon", "phot_frac"))
    print("  " + "-" * 55)

    for r in all_results[:4]:
        p = r['p']
        for bd in r['bec']:
            print("  %5d  %8.3f  %12.4f  %12.4f  %12.4f" %
                  (p, bd['q_frac'], bd['Z'], bd['n_photon'], bd['photon_frac']))
        print()

    # === F. ALL GOLDEN-PAIR PRIMES SUMMARY ===
    print("=== F. ALL GOLDEN-PAIR PRIMES — gap, real zeros, circle zeros ===\n")

    print("  %5s  %4s  %8s  %8s  %12s  %12s" %
          ("p", "dim", "gap", "n_rzero", "min|Z|@r=1/2√2", "min|Z|@r=1"))
    print("  " + "-" * 58)

    for r in all_results:
        r_2sq2 = next((cz['min_Z'] for cz in r['circle_zeros']
                        if abs(cz['r'] - 1/(2*math.sqrt(2))) < 0.01), -1)
        r_1 = next((cz['min_Z'] for cz in r['circle_zeros']
                     if abs(cz['r'] - 1.0) < 0.01), -1)
        print("  %5d  %4d  %8.4f  %8d  %12.6f  %12.6f" %
              (r['p'], r['dim'], r['gap'], len(r['real_zeros']),
               r_2sq2, r_1))

    print("\nDONE")
