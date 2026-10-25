"""
293_level_vs_index_growth.sage (2026-09-04) — which direction has UNBOUNDED spectra?
Decides Tom's question ("why not at every prime instead of 167") against
RHClose/BoundedSpectrumObstruction.not_hermitian_door_of_bounded_spectrum, which kills any tower
whose spectra are uniformly bounded.
Direction L (LEVEL): Hecke index n fixed, level q running over primes.
Direction H (HECKE INDEX): level q = 167 fixed, index n running over primes.
Reports row sums and spectral radii for both.
"""
import os, json
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, "_out", "293_level_vs_index_growth")

def specrad(M):
    return max(abs(CDF(e)) for e in Matrix(QQ, M).eigenvalues())

print("=== DIRECTION L: Hecke index n FIXED, level q -> infinity over primes ===")
print("%6s %5s %8s %12s %12s" % ("q", "dim", "n", "row sums", "spec.radius"))
rowsL = []
for q in [11, 13, 17, 19, 23, 31, 47, 71, 167, 251, 383]:
    B = BrandtModule(q)
    for n in [2, 3]:
        if q % n == 0: continue
        M = B.hecke_matrix(n)
        rs = sorted(set(sum(M.row(i)) for i in range(M.nrows())))
        sr = specrad(M)
        rowsL.append({"q": int(q), "dim": int(M.nrows()), "n": int(n),
                      "rowsums": [int(x) for x in rs], "specrad": float(sr)})
        print("%6d %5d %8d %12s %12.6f" % (q, M.nrows(), n, rs, sr))

print()
print("=== DIRECTION H: level q = 167 FIXED, Hecke index n -> infinity over primes ===")
print("%6s %5s %8s %12s %12s %12s" % ("q", "dim", "n", "row sums", "spec.radius", "2*sqrt(n)"))
rowsH = []
B = BrandtModule(167)
for n in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]:
    M = B.hecke_matrix(n)
    rs = sorted(set(sum(M.row(i)) for i in range(M.nrows())))
    sr = specrad(M)
    rowsH.append({"n": int(n), "rowsums": [int(x) for x in rs], "specrad": float(sr)})
    print("%6d %5d %8d %12s %12.6f %12.6f" % (167, M.nrows(), n, rs, sr, float(2*sqrt(n))))

print()
print("VERDICT")
srL = [r["specrad"] for r in rowsL if r["n"] == 2]
print("  L (n=2, q from 11 to 383): spectral radii = %s" % [round(x, 4) for x in srL])
print("      -> bounded by sigma_1(2) = 3 at EVERY level: %s" % all(x <= 3 + 1e-9 for x in srL))
srH = [r["specrad"] for r in rowsH]
print("  H (q=167, n from 2 to 47): spectral radii = %s" % [round(x, 3) for x in srH])
print("      -> strictly increasing: %s ; last/first = %.3f" %
      (all(srH[i] < srH[i+1] for i in range(len(srH)-1)), srH[-1]/srH[0]))
json.dump({"levelDirection": rowsL, "heckeDirection": rowsH}, open(OUT + ".json", "w"), indent=1)
print("saved", OUT + ".json")
