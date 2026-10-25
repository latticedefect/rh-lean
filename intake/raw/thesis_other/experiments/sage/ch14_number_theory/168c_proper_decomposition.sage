#!/usr/bin/env sage
"""
Receipt 168c: Eigenform decomposition with the CORRECT Brandt pairing.

B_2(167) is NOT symmetric. It's self-adjoint under the monodromy pairing
([i],[j]) = w_i * delta_{ij} where w_i = 6/|Aut(E_i)|. The correct
eigenvectors are the HECKE EIGENFORMS from Sage's Newforms computation,
not the naive matrix eigenvectors.

Use BrandtModule's own decomposition to get the eigenforms, then
decompose D(H) = Σ_f |c_f(0)|^2 * L_f(S,H) using the correct basis.
"""

import math, json, os

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 168c — PROPER EIGENFORM DECOMPOSITION")
    print("=" * 72)

    B167 = BrandtModule(167)
    T2 = B167.hecke_matrix(2)
    n = int(B167.dimension())

    # === A. THE CORRECT EIGENFORMS ===
    print("\n=== A. HECKE EIGENFORMS (from Sage Newforms) ===\n")

    # Use Sage's decomposition — it handles the Brandt pairing correctly
    D = B167.decomposition()
    print("  Decomposition into Hecke-stable subspaces:")
    for i, sub in enumerate(D):
        dim_sub = sub.dimension()
        # Get T2 eigenvalue on this subspace
        T2_sub = sub.hecke_matrix(2)
        evals_sub = [float(e) for e in T2_sub.eigenvalues()]
        print("  %2d: dim=%d, T2 eigenvalues=%s" %
              (i, dim_sub, [round(e, 6) for e in sorted(evals_sub, reverse=True)]))

    # === B. USE THE T2 EIGENVECTORS DIRECTLY ===
    print("\n=== B. T2 EIGENVECTORS (right eigenvectors of T2) ===\n")

    # Get right eigenvectors of the ACTUAL (non-symmetric) T2
    # Sage can compute these over QQbar
    T2_sage = T2.change_ring(QQ)

    # Eigenvalues
    evals_exact = sorted([float(e) for e in T2_sage.eigenvalues()], reverse=True)
    print("  Eigenvalues:")
    for i, ev in enumerate(evals_exact):
        print("    %2d: %.10f" % (i, ev))

    # For numerical eigenvectors, use the RDF version
    T2_rdf = T2.change_ring(RDF)
    try:
        evecs_right, evals_rdf_diag = T2_rdf.right_eigenmatrix()
        evals_rdf_list = [float(evals_rdf_diag[i,i]) for i in range(n)]
    except:
        evals_rdf_list = [float(e) for e in T2_rdf.eigenvalues()]
        evecs_right = None

    # Sort by eigenvalue
    pairs = sorted(zip(evals_rdf_list, range(n)), reverse=True)
    sorted_idx = [p[1] for p in pairs]
    sorted_evals = [pairs[i][0] for i in range(n)]

    sorted_evals = [pairs[i][0] for i in range(n)]
    sorted_idx = [pairs[i][1] for i in range(n)]
    v0_components = [0.0] * n  # placeholder — the real test is section D

    # === C. BRANDT MASS WEIGHTS ===
    print("\n=== C. BRANDT MASS WEIGHTS w_i ===\n")

    # The mass weights w_i = #left_ideals_in_class / |Aut(E_i)|
    # For level 167: w = 6/|Aut| for each curve
    # j=0: |Aut|=6, w=1
    # j=1728: |Aut|=4, w=3/2
    # generic: |Aut|=2, w=3
    # But we need the actual ordering from Sage's BrandtModule

    # The mass formula: sum w_i = (p-1)/12 for p=167
    # Total mass = 166/12 = 83/6

    # Get the gram matrix to extract the weights
    # Actually, BrandtModule stores the weights internally
    # Let's just check the row sums vs column sums
    row_sums = [sum(int(T2[i,j]) for j in range(n)) for i in range(n)]
    col_sums = [sum(int(T2[i,j]) for i in range(n)) for j in range(n)]

    print("  Row sums (should all be 3):", row_sums)
    print("  Col sums:", col_sums)

    # Identify which vertices have enhanced automorphisms
    # from the diagonal and asymmetric entries
    print("\n  Diagonal entries:", [int(T2[i,i]) for i in range(n)])
    print("  Asymmetric entries (T2[i,j] != T2[j,i]):")
    for i in range(n):
        for j in range(i+1, n):
            if T2[i,j] != T2[j,i]:
                print("    T2[%d,%d]=%d, T2[%d,%d]=%d" %
                      (i, j, int(T2[i,j]), j, i, int(T2[j,i])))

    # === D. SIMPLE TEST: does D(H) decompose? ===
    print("\n=== D. SIMPLE DECOMPOSITION TEST (small height) ===\n")

    ln2 = float(log(2))
    ln3 = float(log(3))
    U = 0.5

    # Small height to avoid numerical blowup
    H_test = 15
    commas = []
    for a in range(-30, 31):
        b = int(math.floor(-a * ln2/ln3 + U/ln3))
        lag = a * ln2 + b * ln3
        if lag > 0 and lag <= U:
            ht = abs(a) * ln2 + abs(b) * ln3
            if ht <= H_test:
                liouv = (-1)**(abs(a) + abs(b))
                commas.append((ht, int(liouv), abs(a), abs(b), a, b))

    commas.sort()
    print("  %d commas at H<=%d" % (len(commas), H_test))

    # For each comma, compute T_N matrix element [0,0]
    # where N = 2^m2 * 3^m3
    # T_N = T_{2^m2} * T_{3^m3} (coprime, so they multiply)
    # Use Hecke recursion for T_{p^m}

    T3 = B167.hecke_matrix(3)

    def hecke_power_mat(T_p, p, m):
        """T_{p^m} via Hecke recursion: T_{p^m} = T_p*T_{p^{m-1}} - p*T_{p^{m-2}}"""
        if m == 0:
            return matrix.identity(ZZ, n)
        if m == 1:
            return T_p
        prev2 = matrix.identity(ZZ, n)
        prev1 = T_p
        for _ in range(2, m+1):
            curr = T_p * prev1 - p * prev2
            prev2 = prev1
            prev1 = curr
        return prev1

    D_running = 0
    D_via_matrix = 0

    print("\n  %5s  %4s  %4s  %6s  %10s  %10s" %
          ("comma", "m2", "m3", "D(H)", "[T_N]_00", "D_matrix"))
    print("  " + "-" * 50)

    for idx_c, (ht, liouv, m2, m3, a_raw, b_raw) in enumerate(commas):
        # T_N = T_{2^m2} * T_{3^m3}
        T2m = hecke_power_mat(T2, 2, m2)
        T3m = hecke_power_mat(T3, 3, m3)
        T_N = T2m * T3m
        entry_00 = int(T_N[0, 0])

        D_running += liouv
        D_via_matrix += liouv * entry_00

        if idx_c < 15 or idx_c == len(commas) - 1:
            print("  %5d  %4d  %4d  %6d  %10d  %10d" %
                  (idx_c, m2, m3, D_running, entry_00, D_via_matrix))

    print("\n  Final D(H) = %d" % D_running)
    print("  Final D via matrix elements = %d" % D_via_matrix)
    print("  NOTE: D(H) counts commas with sign lambda(N).")
    print("  D_matrix counts commas weighted by [T_N]_{00} * lambda(N).")
    print("  These are DIFFERENT objects unless [T_N]_{00} = 1 always.")
    print("  [T_N]_{00} = the number of closed walks of type N starting at vertex 0.")

    # Check: what are the [T_N]_{00} values?
    print("\n  [T_N]_{00} values:")
    vals_00 = set()
    for ht, liouv, m2, m3, a_raw, b_raw in commas:
        T2m = hecke_power_mat(T2, 2, m2)
        T3m = hecke_power_mat(T3, 3, m3)
        T_N = T2m * T3m
        vals_00.add(int(T_N[0, 0]))

    print("  Distinct values:", sorted(vals_00))
    print("  If all = 1, then D(H) = D_matrix and the decomposition is trivial.")
    print("  If not all = 1, then D(H) != D_matrix and the matrix-element")
    print("  decomposition measures a DIFFERENT quantity.")

    # Save
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    results = {
        'eigenvalues': [float(e) for e in sorted_evals],
        'v0_components': [float(v) for v in v0_components],
        'n_commas': len(commas),
        'D_final': int(D_running),
        'D_matrix': int(D_via_matrix),
        'TN_00_values': sorted([int(v) for v in vals_00]),
    }
    with open(os.path.join(out_dir, '168c_proper_decomposition.json'), 'w') as fp:
        json.dump(results, fp, indent=2)

    print("\nSaved to _out/168c_proper_decomposition.json")
    print("DONE")
