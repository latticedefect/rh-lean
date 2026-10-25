"""
Time mirror test — proper projection.

Since [W, T₂] = 0, they are simultaneously diagonalizable.
Each T₂ eigenvector has a definite W eigenvalue (+1 or -1).
Which eigenvalues are time-symmetric vs time-antisymmetric?

2026-06-25
"""

print("=" * 70)
print("TIME MIRROR: SIMULTANEOUS DIAGONALIZATION OF T₂ AND W")
print("=" * 70)

phi = (1 + sqrt(RDF(5))) / 2

levels = [167, 197, 263, 349]
names = ['vacuum', 'electron', 'muon', 'tau']

for p, name in zip(levels, names):
    print(f"\n{'─' * 60}")
    print(f"Level p = {p} ({name})")
    print(f"{'─' * 60}")

    B = BrandtModule(p)
    T2 = B.hecke_matrix(2)
    W = B.hecke_matrix(p)
    n = T2.nrows()

    # Simultaneous eigenbasis: since [W,T₂]=0, find T₂ eigenvectors
    # and check their W eigenvalue
    T2_rdf = T2.change_ring(RDF)
    W_rdf = W.change_ring(RDF)

    # Get T₂ eigenvalues and eigenvectors
    eig_data = T2_rdf.eigenmatrix_right()
    eigenvalues_T2 = eig_data[0]  # diagonal matrix
    eigenvectors_T2 = eig_data[1]  # columns are eigenvectors

    print(f"  {'λ(T₂)':>10s}  {'W·v/v':>8s}  {'W label':>8s}  {'sector':>12s}")
    print(f"  {'─'*10}  {'─'*8}  {'─'*8}  {'─'*12}")

    w_plus_eigs = []
    w_minus_eigs = []

    for i in range(n):
        lam = eigenvalues_T2[i, i]
        v = eigenvectors_T2.column(i)

        # Apply W to this eigenvector
        Wv = W_rdf * v

        # Since v is a T₂ eigenvector and [W,T₂]=0, Wv should be ±v
        # Check the ratio Wv/v (should be constant ±1)
        # Find first nonzero component
        ratio = None
        for j in range(n):
            if abs(v[j]) > 1e-8:
                ratio = Wv[j] / v[j]
                break

        if ratio is not None:
            w_label = "+1" if ratio > 0 else "-1"
            w_val = round(ratio)
        else:
            w_label = "?"
            w_val = 0

        # Identify sector
        sector = ""
        if abs(lam - 3.0) < 0.01:
            sector = "Eisenstein"
        elif p == 167:
            if abs(lam - 1/phi) < 0.01 or abs(lam + phi) < 0.01:
                sector = "orbit-a"

        if w_val == 1:
            w_plus_eigs.append(lam)
        else:
            w_minus_eigs.append(lam)

        print(f"  {lam:>10.4f}  {float(ratio):>8.4f}  {w_label:>8s}  {sector:>12s}")

    print(f"\n  W=+1 eigenvalues ({len(w_plus_eigs)}): {[f'{e:.4f}' for e in sorted(w_plus_eigs)]}")
    print(f"  W=-1 eigenvalues ({len(w_minus_eigs)}): {[f'{e:.4f}' for e in sorted(w_minus_eigs)]}")

    if p == 167:
        print(f"\n  KEY CHECK: orbit-a {{1/φ, -φ}} = {{0.6180, -1.6180}}")
        a_in_plus = any(abs(e - 1/phi) < 0.01 or abs(e + phi) < 0.01 for e in w_plus_eigs)
        a_in_minus = any(abs(e - 1/phi) < 0.01 or abs(e + phi) < 0.01 for e in w_minus_eigs)
        print(f"  Golden pair in W=+1? {a_in_plus}")
        print(f"  Golden pair in W=-1? {a_in_minus}")

print(f"\n{'=' * 70}")
