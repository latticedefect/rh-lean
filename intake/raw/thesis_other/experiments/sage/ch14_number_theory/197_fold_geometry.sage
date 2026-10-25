#!/usr/bin/env sage
"""
Receipt 197: THE FOLD GEOMETRY — the Brandt graph's crease structure

The fold: photon (constant eigenvector, eigenvalue 3) folds to
gluon (cuspidal eigenvectors, eigenvalues on Ramanujan circle).
The crease at σ = 1/2 ↔ |u| = 1/√2.

Compute:
  A. The Brandt graph's adjacency structure (who connects to whom)
  B. Spectral embedding: vertices in the cuspidal eigenplane
  C. The fold decomposition: how the photon projects onto each mode
  D. The crease's geometry: the G₂ subspace
  E. The Erdős analog: unit-distance structure in the spectral embedding
"""

import numpy as np

if __name__ == '__main__':

    print("=" * 74)
    print("RECEIPT 197 — THE FOLD GEOMETRY")
    print("=" * 74)

    B167 = BrandtModule(167)
    T2 = np.array(B167.hecke_matrix(2), dtype=float)
    dim = 15

    # === A. ADJACENCY STRUCTURE ===
    print("\n=== A. BRANDT GRAPH ADJACENCY (T₂ on B₂(167)) ===\n")

    print("  T₂ matrix (15×15, entries = edge weights):\n")
    for i in range(dim):
        row = "  "
        for j in range(dim):
            row += "%3d" % int(T2[i][j])
        print(row)

    print("\n  Row sums: %s (all = q+1 = 3)" %
          [int(sum(T2[i])) for i in range(dim)])
    print("  Diagonal: %s" % [int(T2[i][i]) for i in range(dim)])
    print("  Nonzero off-diagonal entries: %d / %d" %
          (sum(1 for i in range(dim) for j in range(dim)
               if i != j and T2[i][j] > 0),
           dim * (dim - 1)))

    # === B. SPECTRAL EMBEDDING ===
    print("\n=== B. SPECTRAL DECOMPOSITION ===\n")

    evals_c, evecs_c = np.linalg.eig(T2)
    evals = np.real(evals_c)
    evecs = np.real(evecs_c)
    idx = np.argsort(-evals)  # sort descending
    evals = evals[idx]
    evecs = evecs[:, idx]

    print("  Eigenvalues (sorted):")
    for k in range(dim):
        phi_check = ""
        if abs(evals[k] - 0.618034) < 0.001:
            phi_check = " ← φ (golden)"
        elif abs(evals[k] + 1.618034) < 0.001:
            phi_check = " ← -1/φ (anti-golden)"
        elif abs(evals[k] - 3.0) < 0.001:
            phi_check = " ← photon (q+1)"
        print("    λ_%d = %+10.6f%s" % (k, evals[k], phi_check))

    # Photon eigenvector (should be all-ones/√15)
    v_photon = evecs[:, 0]
    print("\n  Photon eigenvector (should be ∝ all-ones):")
    print("    %s" % [round(float(x), 4) for x in v_photon])
    print("    uniformity: max/min = %.4f" %
          (max(abs(v_photon)) / min(abs(v_photon))))

    # === C. THE FOLD: photon → cuspidal decomposition ===
    print("\n=== C. THE FOLD DECOMPOSITION ===\n")

    # The fold = projecting the photon direction onto each cuspidal mode
    # photon = v₀, cuspidal = v₁...v₁₄
    # The fold coefficient c_k = <v₀, T₂ v_k> / (λ₀ - λ_k) measures
    # how much the photon "sees" each cuspidal mode through T₂

    print("  %4s  %10s  %12s  %12s  %12s" %
          ("mode", "eigenvalue", "gap from 3", "fold cost", "|v_k · 1|"))
    print("  " + "-" * 52)

    ones = np.ones(dim) / np.sqrt(dim)
    for k in range(dim):
        gap = evals[0] - evals[k]
        fold_cost = gap  # the spectral fold cost
        overlap = abs(np.dot(evecs[:, k], ones))
        print("  %4d  %10.6f  %12.6f  %12.6f  %12.6f" %
              (k, evals[k], gap, fold_cost, overlap))

    # === D. SPECTRAL EMBEDDING IN THE GOLDEN PLANE ===
    print("\n=== D. SPECTRAL EMBEDDING IN φ × (-1/φ) PLANE ===\n")

    # Find the golden and anti-golden eigenvectors
    golden_idx = None
    antigolden_idx = None
    for k in range(dim):
        if abs(evals[k] - 0.618034) < 0.001:
            golden_idx = k
        if abs(evals[k] + 1.618034) < 0.001:
            antigolden_idx = k

    if golden_idx is not None and antigolden_idx is not None:
        v_gold = evecs[:, golden_idx]
        v_anti = evecs[:, antigolden_idx]

        print("  Vertices in the golden plane (v_φ, v_{-1/φ}):\n")
        print("  %4s  %10s  %10s  %10s" %
              ("j", "x (φ-dir)", "y (-1/φ-dir)", "radius"))
        print("  " + "-" * 35)

        for j in range(dim):
            x = v_gold[j]
            y = v_anti[j]
            r = np.sqrt(x**2 + y**2)
            print("  %4d  %10.6f  %10.6f  %10.6f" % (j, x, y, r))

        # Unit distances in this embedding?
        print("\n  Pairwise distances in the golden plane:")
        dists = []
        for i in range(dim):
            for j in range(i+1, dim):
                d = np.sqrt((v_gold[i]-v_gold[j])**2 +
                           (v_anti[i]-v_anti[j])**2)
                dists.append((i, j, d))

        dists.sort(key=lambda x: x[2])
        print("  %4s  %4s  %10s" % ("i", "j", "distance"))
        print("  " + "-" * 22)
        for i, j, d in dists[:15]:
            print("  %4d  %4d  %10.6f" % (i, j, d))

        # Are there repeated distances (unit distance structure)?
        dist_vals = [d for _, _, d in dists]
        print("\n  Distinct distances: %d / %d pairs" %
              (len(set(round(d, 6) for d in dist_vals)), len(dist_vals)))

    # === E. THE CREASE IN THE FULL SPECTRAL SPACE ===
    print("\n=== E. THE CREASE: |eigenvalue|/2√2 FOR EACH MODE ===\n")

    ramanujan = 2 * np.sqrt(2)
    print("  %4s  %10s  %10s  %10s  %10s" %
          ("mode", "λ_k", "|λ_k|/2√2", "fold frac", "on crease?"))
    print("  " + "-" * 46)

    for k in range(dim):
        ratio = abs(evals[k]) / ramanujan
        fold_frac = (evals[0] - evals[k]) / (evals[0] + ramanujan)
        on_crease = abs(ratio - 1.0) < 0.05
        print("  %4d  %10.6f  %10.6f  %10.6f  %10s" %
              (k, evals[k], ratio, fold_frac, "YES" if on_crease else ""))

    print("\n  Modes near the crease (|λ|/2√2 ≈ 1): the deepest folds")
    print("  Modes far from crease (|λ|/2√2 ≪ 1): the shallow folds")
    print("  Photon (|λ|/2√2 = 1.06): JUST OUTSIDE the crease")

    print("\nDONE")
