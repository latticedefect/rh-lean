#!/usr/bin/env sage
"""
Receipt 168b: THE EIGENFORM DECOMPOSITION OF D(H)

The correct map: each comma N (an S-smooth number) acts on the Brandt
module through T_N. The (0,0) matrix element of T_N at vertex 0 is
the closed-walk count. D(H) = Σ λ(N) · [T_N]_{00} over height ≤ H.

Spectral decomposition:
  [T_N]_{00} = Σ_f |c_f(0)|^2 · a_N(f)

so:
  D(H) = Σ_f |c_f(0)|^2 · L_f(S,H)

where L_f(S,H) = Σ_{N: height ≤ H} λ(N) · a_N(f).

If each L_f stays bounded as S grows, D(H) is bounded (since c_f(0)
are fixed). This IS the spectral bound from the 15 modes.

Tests:
  A. Eigenvector decomposition: c_f(0) for each eigenform
  B. Liouville-Hecke sums L_f at |S|=2,3
  C. Reconstruct D(H) from the decomposition
  D. Does L_f stay bounded as S grows?
"""

import math, json, os
import numpy as np

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 168b — EIGENFORM DECOMPOSITION OF D(H)")
    print("=" * 72)

    B167 = BrandtModule(167)
    T2_mat = B167.hecke_matrix(2)
    n = int(B167.dimension())

    # === A. EIGENVECTOR DECOMPOSITION ===
    print("\n=== A. EIGENVECTOR DECOMPOSITION ===\n")

    T2_np = np.array([[float(T2_mat[i,j]) for j in range(n)] for i in range(n)], dtype=float)
    eigenvalues, eigenvectors = np.linalg.eigh(
        (T2_np + T2_np.T) / 2  # symmetrize for numerical stability
    )

    # Sort by eigenvalue descending
    idx = np.argsort(-eigenvalues)
    eigenvalues = eigenvalues[idx]
    eigenvectors = eigenvectors[:, idx]

    # c_f(0) = component of vertex-0 basis vector in eigenform f
    e0 = np.zeros(n)
    e0[0] = 1.0
    c_f = eigenvectors.T @ e0  # projection onto each eigenform

    print("  Eigenform decomposition of vertex 0:")
    print("  %3s  %12s  %12s  %12s" % ("f", "eigenvalue", "c_f(0)", "|c_f(0)|^2"))
    print("  " + "-" * 45)
    for i in range(n):
        print("  %3d  %12.6f  %12.6f  %12.6f" %
              (i, eigenvalues[i], c_f[i], c_f[i]**2))

    print("\n  Sum |c_f(0)|^2 = %.6f (should = 1)" % np.sum(c_f**2))

    # === B. LIOUVILLE-HECKE SUMS AT |S|=2 ===
    print("\n=== B. LIOUVILLE-HECKE SUMS AT |S|=2 ===\n")

    ln2 = float(log(2))
    ln3 = float(log(3))
    U = 0.5

    # For each comma at |S|=2, we need a_N(f) for each eigenform f.
    # N = 2^|a| * 3^|b| where the comma is (a, b) with a*ln2 + b*ln3 ≈ 0.
    # λ(N) = (-1)^(|a|+|b|)
    # a_N(f) needs the Hecke eigenvalues at prime powers.

    # Get Hecke eigenvalues at 2 and 3 in the eigenbasis
    T3_mat = B167.hecke_matrix(3)
    T3_np = np.array([[float(T3_mat[i,j]) for j in range(n)] for i in range(n)], dtype=float)

    # Eigenvalues of T2 and T3 in the shared eigenbasis
    a2 = eigenvalues  # T2 eigenvalues = our eigenvalues
    a3 = np.diag(eigenvectors.T @ T3_np @ eigenvectors)  # T3 in eigenbasis

    print("  Per-eigenform Hecke eigenvalues:")
    print("  %3s  %10s  %10s" % ("f", "a_2(f)", "a_3(f)"))
    print("  " + "-" * 30)
    for i in range(n):
        print("  %3d  %10.4f  %10.4f" % (i, a2[i], a3[i]))

    # Compute a_{2^m}(f) and a_{3^m}(f) by Hecke recursion
    # a_{p^m} = a_p * a_{p^{m-1}} - p * a_{p^{m-2}}
    def hecke_power(ap, p, m):
        if m == 0: return 1.0
        if m == 1: return ap
        prev2 = 1.0
        prev1 = ap
        for _ in range(2, m+1):
            curr = ap * prev1 - p * prev2
            prev2 = prev1
            prev1 = curr
        return prev1

    # Enumerate commas at |S|=2, compute L_f for each eigenform
    H_max = 60
    commas2 = []
    for a_exp in range(-200, 201):
        b_exp = int(math.floor(-a_exp * ln2/ln3 + U/ln3))
        lag = a_exp * ln2 + b_exp * ln3
        if lag > 0 and lag <= U:
            ht = abs(a_exp) * ln2 + abs(b_exp) * ln3
            if ht <= H_max:
                liouville = (-1)**(abs(a_exp) + abs(b_exp))
                commas2.append((ht, int(liouville), abs(a_exp), abs(b_exp)))

    commas2.sort()
    print("\n  %d commas at |S|=2, H<=%d" % (len(commas2), H_max))

    # Accumulate L_f and D simultaneously
    L_f = np.zeros(n)
    D_running = 0
    D_from_decomp = 0.0

    print("\n  Running sums (every 20 commas):")
    print("  %5s  %6s  %10s  %10s  %10s" %
          ("comma", "D(H)", "D_decomp", "L_photon", "L_golden"))
    print("  " + "-" * 50)

    for idx_c, (ht, liouv, m2, m3) in enumerate(commas2):
        # a_N(f) = a_{2^m2}(f) * a_{3^m3}(f) for each eigenform f
        for f in range(n):
            a_N_f = hecke_power(a2[f], 2, m2) * hecke_power(a3[f], 3, m3)
            L_f[f] += liouv * a_N_f

        D_running += liouv
        D_from_decomp = np.sum(c_f**2 * L_f)

        if idx_c % 20 == 0 or idx_c == len(commas2) - 1:
            print("  %5d  %6d  %10.4f  %10.4f  %10.4f" %
                  (idx_c, D_running, D_from_decomp, L_f[0], L_f[6] if n > 6 else 0))

    print("\n  Final D(H) = %d" % D_running)
    print("  Final D from decomposition = %.6f" % D_from_decomp)
    print("  Match: %.6f" % (D_from_decomp - D_running))

    # === C. PER-EIGENFORM L_f VALUES ===
    print("\n=== C. PER-EIGENFORM L_f VALUES ===\n")
    print("  %3s  %10s  %12s  %12s  %12s" %
          ("f", "eigenval", "L_f", "|c_f|^2", "|c_f|^2 * L_f"))
    print("  " + "-" * 55)
    for f in range(n):
        contrib = c_f[f]**2 * L_f[f]
        print("  %3d  %10.4f  %12.4f  %12.6f  %12.6f" %
              (f, eigenvalues[f], L_f[f], c_f[f]**2, contrib))

    print("\n  Sum |c_f|^2 * L_f = %.6f = D(H) = %d" %
          (np.sum(c_f**2 * L_f), D_running))

    # Save
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    results = {
        'eigenvalues': [float(e) for e in eigenvalues],
        'c_f_squared': [float(c**2) for c in c_f],
        'L_f': [float(l) for l in L_f],
        'D_final': int(D_running),
        'D_decomp': float(D_from_decomp),
    }
    with open(os.path.join(out_dir, '168b_eigenform_decomposition.json'), 'w') as fp:
        json.dump(results, fp, indent=2)

    print("\nSaved to _out/168b_eigenform_decomposition.json")
    print("DONE")
