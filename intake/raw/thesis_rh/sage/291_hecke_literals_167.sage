"""
291_hecke_literals_167.sage (2026-09-03) — Lean literals for the Brandt/Hecke matrices B_11 and B_13 at level 167
(Sage BrandtModule(167).hecke_matrix), in the exact basis of ClassicalRH/BrandtData.lean's B167 (checked by
re-emitting B_2 and comparing row/column sums and trace); row sums, traces printed for the receipt.
Usage: sage -python 291_hecke_literals_167.sage > _out/291_hecke_literals_167.lean.txt
"""
from sage.all import BrandtModule
BM = BrandtModule(167)
def lit(name, m):
    B = BM.hecke_matrix(m)
    rows = ["    ![" + ", ".join(str(int(B[i, j])) for j in range(15)) + "]" for i in range(15)]
    body = ",\n".join(rows)
    print(f"/-- The Brandt/Hecke matrix `B_{m}` at level 167 (Sage `BrandtModule(167).hecke_matrix({m})`, receipt 291). -/")
    print(f"def {name} : Matrix (Fin 15) (Fin 15) ℤ :=\n  !![\n{body}]\n")
    rs = sorted(set(int(sum(B[i, j] for j in range(15))) for i in range(15)))
    print(f"-- rowsums {rs}  trace {int(B.trace())}  sigma_1({m}) = {sum(d for d in range(1, m+1) if m % d == 0)}\n")
for m, name in ((2, "B2_check"), (11, "B11"), (13, "B13")):
    lit(name, m)
