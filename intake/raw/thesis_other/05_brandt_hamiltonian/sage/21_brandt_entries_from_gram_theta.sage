# 21_brandt_entries_from_gram_theta.sage  (2026-08-30)
# The Brandt operator from Gram forms. For BrandtModule(167):
#  (a) per right-ideal class: reduced-norm Gram matrix, det, ideal norm, det/Nrd^4, unit count of the right order,
#      first theta coefficients (normalised theta series, Sage convention sum q^{Nrd(x)/Nrd(I)});
#  (b) reconstruct hecke_matrix(2) from the q^2 coefficients of the theta series of conj(I_i)*I_j under the
#      candidate normalisations 1, 1/w_j, 1/(2 w_j), 1/w_i, 1/(2 w_i); report which matches T_2 or T_2^T;
#  (c) the monodromy pairing D = diag(|Aut|/2): check B D = D B^T and symmetry of D^{-1/2} B D^{1/2};
#  (d) the maximal order's own Gram matrix and determinant.
# NOTE (2026-08-30): the reconstruction block (b) below used conj(I_i)*I_j at Sage's normalised theta index 2 and
# does not reproduce hecke_matrix(2). The correct identity is B_n(p)_ij = r_ij(n)/(2 w_j) on the Hom-lattices
# L_ij = I_i * conj(I_j), verified 225/225 at n in {2,3,5,7,11,13} in 16_riemann_hypothesis/sage/68. Block (b) is
# kept as raw data only; blocks (a), (c), (d) — Gram determinants, propagated monodromy pairing, order Gram — stand.
import json, os
p = 167
B = BrandtModule(p)
T2 = B.hecke_matrix(2)
R = B.right_ideals()
n = len(R)
lines = ["p = %d, dim = %d" % (p, n), ""]
units = []
rows = []
for k, I in enumerate(R):
    G = I.gram_matrix(); d = G.det(); nrm = I.norm()
    th = I.theta_series(6).list()
    u = int(R[k].right_order().unit_ideal().theta_series(3)[1])
    units.append(u)
    rows.append({"k": k, "Nrd": int(nrm), "det_gram": int(d), "det_over_Nrd4": str(d / nrm**4), "units": u,
                 "theta": [int(x) for x in th[:6]]})
lines.append(" k  Nrd(I)  det(Gram)   det/Nrd^4   units  theta[0..5]")
for r in rows:
    lines.append("%2d  %6d  %10d  %10s  %4d  %s" % (r["k"], r["Nrd"], r["det_gram"], r["det_over_Nrd4"], r["units"], r["theta"]))
lines.append("")
lines.append("distinct det/Nrd^4 values: %s" % sorted(set(r["det_over_Nrd4"] for r in rows)))
lines.append("unit counts: %s ; sum |Aut|/2 = %s" % (units, sum(u/2 for u in units)))
# (b) reconstruction
M = matrix(ZZ, n, n)
for i in range(n):
    for j in range(n):
        J = R[i].conjugate() * R[j]
        M[i, j] = J.theta_series(3)[2]
checks = {}
for name in ["1", "1/w_j", "1/(2w_j)", "1/w_i", "1/(2w_i)"]:
    Mn = matrix(QQ, n, n)
    for i in range(n):
        for j in range(n):
            f = {"1": 1, "1/w_j": 1/QQ(units[j]), "1/(2w_j)": 1/QQ(2*units[j]),
                 "1/w_i": 1/QQ(units[i]), "1/(2w_i)": 1/QQ(2*units[i])}[name]
            Mn[i, j] = M[i, j] * f
    checks[name] = (bool(Mn == T2), bool(Mn.transpose() == T2))
lines.append("")
lines.append("raw q^2 theta coefficients of conj(I_i)*I_j (rows i, cols j):")
lines.append(str(M))
lines.append("")
lines.append("normalisation -> (== T2, == T2^T): %s" % checks)
# (c) monodromy pairing
# monodromy weights by propagation from B itself (B_ij w_j = B_ji w_i), normalised to min 1
w = [None]*n; w[0] = QQ(1); changed = True
while changed:
    changed = False
    for i in range(n):
        for j in range(n):
            if w[i] is not None and w[j] is None and T2[i,j] != 0 and T2[j,i] != 0:
                w[j] = w[i] * T2[j,i] / T2[i,j]; changed = True
m = min(w); w = [x/m for x in w]
D = diagonal_matrix(QQ, w)
BD_DBT = bool(T2 * D == D * T2.transpose())
Dh = diagonal_matrix([sqrt(x) for x in w]); Dhi = diagonal_matrix([1/sqrt(x) for x in w])
S = Dhi * T2 * Dh
sym = bool(S == S.transpose())
lines.append("")
lines.append("monodromy pairing D (propagated from B; = |Aut|/2 up to scale) = %s" % w)
lines.append("B D == D B^T : %s ; D^{-1/2} B D^{1/2} symmetric: %s" % (BD_DBT, sym))
ev = sorted([RR(x) for x in S.change_ring(RDF).eigenvalues()])
lines.append("eigenvalues of S: %s" % [round(x, 4) for x in ev])
lines.append("inertia (n+, n-, n0): (%d, %d, %d)" % (sum(1 for x in ev if x > 1e-9), sum(1 for x in ev if x < -1e-9), sum(1 for x in ev if abs(x) <= 1e-9)))
# (d) the order's Gram
O = B.order_of_level_N() if hasattr(B, "order_of_level_N") else R[0].left_order()
GO = O.unit_ideal().gram_matrix()
lines.append("")
lines.append("maximal order Gram (reduced norm form on a Z-basis):")
lines.append(str(GO))
lines.append("det = %s ; LLL-reduced Gram: %s" % (GO.det(), str(GO.LLL_gram())))
lines.append("charpoly(T2) = %s" % T2.charpoly().factor())
os.makedirs("_out", exist_ok=True)
open("_out/21_brandt_entries_from_gram_theta.txt", "w").write("\n".join(lines) + "\n")
json.dump({"rows": rows, "raw_q2": [[int(x) for x in r] for r in M.rows()], "checks": {k: list(v) for k, v in checks.items()},
           "units": units, "BD_eq_DBT": BD_DBT, "S_symmetric": sym, "S_eigenvalues": [float(x) for x in ev]},
          open("_out/21_brandt_entries_from_gram_theta.json", "w"), indent=1)
print("\n".join(lines))
