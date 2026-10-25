#!/usr/bin/env sage
"""
Receipt 176: BRANDT GRAPH AS UNIT DISTANCE GRAPH

The Erdős unit distance disproof used class field towers (GS)
to break the square grid bound. Our Brandt modules ARE the
quaternion class groups — the class field tower is literal.

Tests:
  A. Brandt graph structure at each cascade level {23, 67, 107, 167}
  B. Edge count (unit distances) vs vertex count (dim)
  C. Eigenvalue spectrum and Ramanujan bound at each level
  D. The golden eigenvalue's embedding through the tower
  E. Root discriminant vs spectral gap
  F. Discrepancy on the Brandt graph itself
  G. Octonion decomposition: 15 = 1 + 14, the G₂ structure
"""

import math

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 176 — BRANDT GRAPH AS UNIT DISTANCE GRAPH")
    print("=" * 74)

    cascade = [23, 67, 107, 167]
    cascade_dims = {23: 3, 67: 6, 107: 10, 167: 15}

    # === A. BRANDT GRAPH STRUCTURE ===
    print("\n=== A. BRANDT GRAPH STRUCTURE AT EACH CASCADE LEVEL ===\n")

    brandt_data = {}

    for p in cascade:
        B = BrandtModule(p)
        T2 = B.hecke_matrix(2)
        dim = T2.nrows()

        # Adjacency: nonzero off-diagonal entries
        edges = 0
        for i in range(dim):
            for j in range(i+1, dim):
                if T2[i][j] > 0:
                    edges += 1

        # Total weight
        total_weight = sum(sum(int(T2[i][j]) for j in range(dim)) for i in range(dim))

        # Row sums (should all = q+1 = 3)
        row_sums = [sum(int(T2[i][j]) for j in range(dim)) for i in range(dim)]

        # Eigenvalues
        eigs = sorted([float(e) for e in T2.eigenvalues()], reverse=True)

        # Spectral gap
        gap = eigs[0] - eigs[1] if len(eigs) > 1 else 0
        ramanujan = 2 * math.sqrt(2)

        brandt_data[p] = {
            'dim': dim, 'edges': edges, 'eigs': eigs,
            'gap': gap, 'row_sums': row_sums, 'T2': T2
        }

        print("  p = %d, dim = %d:" % (p, dim))
        print("    T₂ row sums: %s (all = q+1 = 3: %s)" %
              (row_sums, "YES" if all(s == 3 for s in row_sums) else "NO"))
        print("    Edges (T₂[i,j]>0, i<j): %d / %d possible = %.3f density" %
              (edges, dim*(dim-1)//2, float(edges) / (dim*(dim-1)//2)))
        print("    Eigenvalues: %s" % [round(e, 6) for e in eigs])
        print("    Spectral gap (λ₁-λ₂): %.6f" % gap)
        print("    Ramanujan bound 2√q: %.6f" % ramanujan)
        print("    Ramanujan satisfied: %s" % (eigs[1] <= ramanujan + 1e-10))
        print()

    # === B. EDGE COUNT vs VERTEX COUNT (unit distance scaling) ===
    print("=== B. EDGE COUNT SCALING ===\n")

    print("  Erdős: u(n) ≤ n^{4/3} (upper), u(n) ≥ n^{1+c/loglogn} (old lower)")
    print("  Sawin 2026: u(n) ≥ n^{1.014}\n")

    print("  %6s  %6s  %6s  %10s  %10s  %12s" %
          ("p", "n=dim", "edges", "edges/n", "n^{4/3}", "log(e)/log(n)"))
    print("  " + "-" * 58)

    for p in cascade:
        d = brandt_data[p]
        n = d['dim']
        e = d['edges']
        n43 = n ** (4.0/3)
        expo = math.log(e) / math.log(n) if n > 1 and e > 0 else 0
        print("  %6d  %6d  %6d  %10.4f  %10.2f  %12.6f" %
              (p, n, e, float(e)/n, n43, expo))

    # === C. EIGENVALUE SPECTRUM AND THE GOLDEN EMBEDDING ===
    print("\n=== C. EIGENVALUE SPECTRUM THROUGH THE TOWER ===\n")

    phi = (math.sqrt(5) - 1) / 2  # ≈ 0.618
    neg_phi = -(math.sqrt(5) + 1) / 2  # ≈ -1.618

    for p in cascade:
        d = brandt_data[p]
        eigs = d['eigs']
        print("  p=%d (dim=%d):" % (p, d['dim']))

        # Find which eigenvalues are close to φ and -1/φ
        for e in eigs:
            tags = []
            if abs(e - 3.0) < 0.001:
                tags.append("PHOTON (q+1)")
            if abs(e - phi) < 0.01:
                tags.append("φ = golden")
            if abs(e - neg_phi) < 0.01:
                tags.append("-1/φ = anti-golden")
            if abs(e + 1.0) < 0.01:
                tags.append("-1")
            tag_str = "  ← " + ", ".join(tags) if tags else ""
            print("    λ = %+10.6f%s" % (e, tag_str))
        print()

    # === D. ROOT DISCRIMINANT vs SPECTRAL GAP ===
    print("=== D. ROOT DISCRIMINANT vs SPECTRAL GAP ===\n")

    print("  %6s  %6s  %12s  %12s  %12s  %12s" %
          ("p", "dim", "root_disc", "gap", "2√2", "gap/2√2"))
    print("  " + "-" * 65)

    for p in cascade:
        d = brandt_data[p]
        rd = float(p) ** (1.0 / d['dim'])
        gap = d['gap']
        r2 = 2 * math.sqrt(2)
        print("  %6d  %6d  %12.6f  %12.6f  %12.6f  %12.6f" %
              (p, d['dim'], rd, gap, r2, gap / r2))

    # === E. DISCREPANCY ON THE BRANDT GRAPH ===
    print("\n=== E. SIGNED WALK DISCREPANCY ON BRANDT GRAPH ===\n")

    for p in cascade:
        d = brandt_data[p]
        T2 = d['T2']
        dim = d['dim']

        # Liouville-like walk: start at vertex 0, follow T₂ edges
        # Sign = (-1)^step. Track partial sum.
        # Actually: compute T₂^k for k=1..20, track trace
        T_power = matrix(ZZ, T2)
        traces = []
        signed_traces = []
        for k in range(1, 21):
            T_power = T_power * T2
            tr = int(T_power.trace())
            signed_tr = int((-1)**k * tr)
            traces.append(tr)
            signed_traces.append(signed_tr)

        # Running sum of signed traces
        D = 0
        maxD = 0
        for st in signed_traces:
            D += st
            if abs(D) > maxD:
                maxD = abs(D)

        print("  p=%d (dim=%d):" % (p, dim))
        print("    Tr(T₂^k) for k=1..10: %s" % traces[:10])
        print("    (-1)^k Tr(T₂^k):      %s" % signed_traces[:10])
        print("    Running signed sum max|D|: %d" % maxD)
        print()

    # === F. THE OCTONION DECOMPOSITION ===
    print("=== F. OCTONION DECOMPOSITION: 1 + dim G₂ ===\n")

    print("  The SU(4) adjoint = 15 branches under U(3) as 1 + 14")
    print("  14 = dim G₂ = Aut(Oct)")
    print("  The 1 = photon (constant eigenvector, eigenvalue q+1)\n")

    for p in cascade:
        d = brandt_data[p]
        dim = d['dim']
        eigs = d['eigs']

        # Count: 1 photon (eigenvalue 3) + rest cuspidal
        n_photon = sum(1 for e in eigs if abs(e - 3.0) < 0.001)
        n_cuspidal = dim - n_photon

        # Identify golden pair
        n_golden = sum(1 for e in eigs if abs(e - phi) < 0.01 or abs(e - neg_phi) < 0.01)

        print("  p=%d: dim=%d = %d (photon) + %d (cuspidal)" %
              (p, dim, n_photon, n_cuspidal))
        print("    golden pair: %d eigenvalues near φ or -1/φ" % n_golden)
        print("    cuspidal decomp: %d = dim G₂ × %.4f" %
              (n_cuspidal, float(n_cuspidal) / 14 if n_cuspidal > 0 else 0))
        print()

    # === G. CASCADE TOWER SUMMARY ===
    print("=== G. CASCADE TOWER SUMMARY ===\n")

    print("  %6s  %6s  %6s  %10s  %10s  %10s  %6s  %8s" %
          ("p", "dim", "genus", "root_disc", "gap", "edges", "φ?", "C(k+1,2)"))
    print("  " + "-" * 72)

    for i, p in enumerate(cascade):
        d = brandt_data[p]
        from sage.modular.arithgroup.all import Gamma0
        g = Gamma0(p).genus()
        rd = float(p) ** (1.0 / d['dim'])
        n_golden = sum(1 for e in d['eigs'] if abs(e - phi) < 0.01)
        Ck = (i+2) * (i+3) // 2  # C(k+1, 2) for k = i+1
        print("  %6d  %6d  %6d  %10.4f  %10.4f  %10d  %6s  %8d" %
              (p, d['dim'], g, rd, d['gap'], d['edges'],
               "YES" if n_golden > 0 else "no", Ck))

    print("\n  Root disc falls: %.2f → %.2f → %.2f → %.2f" %
          tuple(float(p) ** (1.0 / brandt_data[p]['dim']) for p in cascade))
    print("  Dims = C(k+1,2): %s" %
          [brandt_data[p]['dim'] for p in cascade])

    print("\nDONE")
