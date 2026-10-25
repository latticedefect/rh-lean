"""
161_sharp_ramanujan_167.sage

Sharp Ramanujan/Deligne bound lambda^2 <= 8 (|lambda| <= 2*sqrt(2)) for the
14 cuspidal eigenvalues of the Brandt matrix B167 (excluding the Eisenstein
eigenvalue 3). DelignePSD167.lean already proves the TRIVIAL bound
(3*D - B*D is PSD, giving lambda <= 3 for every eigenvalue, one-sided, not
sharp). This script computes the sharp two-sided bound on the 14-dimensional
cuspidal complement via a rank-one-corrected LDL^T certificate.

Date: 2026-07-06.
"""

B167 = matrix(ZZ, 15, 15, [
[1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],
[1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
[0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
[0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
[0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],
[0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
[0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],
[0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
[0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
[0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
[0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],
[0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],
[0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],
[0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]
])

w = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]
D = diagonal_matrix(QQ, w)
n = 15
ones = vector(QQ, [1]*n)

print("=== sanity: row sums ===")
row_sums = [sum(B167.row(i)) for i in range(n)]
print("row sums:", row_sums, "all 3:", all(s == 3 for s in row_sums))

print("=== Eichler relation checks ===")
B167_QQ = B167.change_ring(QQ)
eichler_ok = (B167_QQ * D == D * B167_QQ.transpose())
print("B*D == D*B^T:", eichler_ok)

Bt_eq = (B167_QQ.transpose() == D.inverse() * B167_QQ * D)
print("B^T == D^{-1}*B*D:", Bt_eq)

v = D.inverse() * ones
print("v = D^{-1}*1:", list(v))
left_eig_ok = (v * B167_QQ == 3 * v)
print("v^T*B == 3*v^T:", left_eig_ok)

vT1 = v * ones
print("v^T*1 =", vT1)

P = (ones.column() * v.row()) / vT1
print("P^2 == P:", P * P == P)
print("B*P == 3*P:", B167_QQ * P == 3 * P)
print("P*B == 3*P:", P * B167_QQ == 3 * P)

print("=== exact eigenvalues of B167 (QQbar) ===")
eigs = B167_QQ.eigenvalues()
print("num eigenvalues:", len(eigs))
eigs_qqbar = [QQbar(e) for e in eigs]
eigs_sorted = sorted(eigs_qqbar, key=lambda z: (z.real(), z.imag()))
for e in eigs_sorted:
    print("  ", e, " |lambda|^2 =", (e.abs()^2).radical_expression() if hasattr(e.abs()^2,'radical_expression') else e.abs()^2)

non_eisenstein = [e for e in eigs_qqbar if e != QQbar(3)]
print("count non-Eisenstein:", len(non_eisenstein))
sq_norms = [e.abs()^2 for e in non_eisenstein]
sharp_ok = all(s <= 8 for s in sq_norms)
print("all |lambda|^2 <= 8 on cuspidal part:", sharp_ok)
print("max |lambda|^2 on cuspidal part:", max(sq_norms))
print("min |lambda|^2 on cuspidal part:", min(sq_norms))

print("=== golden pair check (roots of x^2+x-1) ===")
golden_candidates = [e for e in non_eisenstein if (e^2 + e - 1) == 0]
print("golden pair:", golden_candidates)

print("=== kernel of M167 = 3D - BD ===")
M167 = 3*D - B167_QQ*D
ker = M167.right_kernel()
print("kernel dimension:", ker.dimension())
print("kernel basis:", ker.basis())
print("M167 * v =", M167 * v, " (expect 0 vector)")

print("=== N167 uncorrected = 8D - B^2 D ===")
B2 = B167_QQ * B167_QQ
N167 = 8*D - B2*D
print("N167 symmetric:", N167 == N167.transpose())
N167_eigs = N167.eigenvalues()
print("N167 eigenvalues:", sorted(N167_eigs))
print("N167 all >= 0 (PSD)?:", all(e >= 0 for e in N167_eigs))

print("=== N167 corrected = 8D - B^2 D + (6/83) J ===")
J = matrix(QQ, n, n, lambda i,j: 1)
corr = QQ(6)/QQ(83)
N167c = N167 + corr * J
print("N167c symmetric:", N167c == N167c.transpose())
N167c_eigs = N167c.eigenvalues()
print("N167c eigenvalues:", sorted(N167c_eigs))
print("N167c all >= 0 (PSD)?:", all(e >= 0 for e in N167c_eigs))
print("N167c kernel dim:", N167c.right_kernel().dimension())
print("N167c kernel basis:", N167c.right_kernel().basis())

#######################################################################
# Exact rational LDL^T decomposition of N167c (no pivoting, natural order)
#######################################################################

Lrows = [[QQ(1) if i == j else QQ(0) for j in range(n)] for i in range(n)]
Dv = [QQ(0)] * n
Awork = [[N167c[i, j] for j in range(n)] for i in range(n)]

for k in range(n):
    Dv[k] = Awork[k][k]
    if Dv[k] == 0:
        continue
    for i in range(k + 1, n):
        Lrows[i][k] = Awork[i][k] / Dv[k]
    for i in range(k + 1, n):
        for j in range(k + 1, n):
            Awork[i][j] = Awork[i][j] - Lrows[i][k] * Dv[k] * Lrows[j][k]

Lm = matrix(QQ, Lrows)
Dm = diagonal_matrix(QQ, Dv)
recon = Lm * Dm * Lm.transpose()
ldl_reconstructs = bool(recon == N167c)
ldl_pivots_nonneg = bool(all(d >= 0 for d in Dv))
print("=== LDL^T of N167c ===")
print("LDL^T reconstructs N167c:", ldl_reconstructs)
print("LDL^T pivots all >= 0:", ldl_pivots_nonneg)
print("LDL^T pivots:", Dv)
print("LDL^T zero-pivot count:", sum(1 for d in Dv if d == 0))

import json
ldl_out = {
    "description": "8*D167 - B167^2*D167 + (6/83)*J, LDL^T witness (script 161)",
    "weights": [int(wi) for wi in w],
    "correction_numerator": int(6),
    "correction_denominator": int(83),
    "N167c_num": [[int(QQ(N167c[i, j]).numerator()) for j in range(n)] for i in range(n)],
    "N167c_den": [[int(QQ(N167c[i, j]).denominator()) for j in range(n)] for i in range(n)],
    "L_num": [[int(QQ(Lrows[i][j]).numerator()) for j in range(n)] for i in range(n)],
    "L_den": [[int(QQ(Lrows[i][j]).denominator()) for j in range(n)] for i in range(n)],
    "D_num": [int(QQ(d).numerator()) for d in Dv],
    "D_den": [int(QQ(d).denominator()) for d in Dv],
    "ldl_reconstructs_N167c": ldl_reconstructs,
    "ldl_pivots_all_nonneg": ldl_pivots_nonneg,
    "zero_pivot_count": int(sum(1 for d in Dv if d == 0)),
    "eigenvalues_note": "all 14 non-Eisenstein eigenvalues of B167 satisfy |lambda|^2 <= 8 (max 6.966...); Eisenstein (lambda=3) deflated to kernel via rank-1 correction (6/83)*J",
}
with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/161_sharp_ramanujan_167_ldl.json", "w") as f:
    json.dump(ldl_out, f, indent=2)
print("wrote LDL receipt")
