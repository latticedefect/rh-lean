"""
81_deligne_psd_witness_167.sage

Exact integer characteristic polynomial of the Eichler-symmetrized Brandt
matrix M167 = 3*D - B167*D at level 167, Hecke index q=2, where D = diag(w)
is the diagonal matrix of Eichler/monodromy weights (from
68_brandt_theta_degree_form.json: w = [2,1,1,1,1,1,1,1,1,1,1,3,1,1,1]) and
B167 is the 15x15 Brandt matrix from ClassicalRH/BrandtData.lean.

Purpose: kernel-checkable Deligne/Ramanujan-instance PSD witness for
lean_rh_v428 (audit W0, task 3), ported in spirit from
thesis_final/15_self_energy_synthesis/paper/lean_ym_sp/YMClay/DelignePSDWitness.lean.

Checks (all exact, integer arithmetic):
- B167*D == D*B167^T (Eichler relation)
- M167 = 3*D - B167*D is symmetric
- charpoly(M167) coefficients, constant term first
- Descartes alternation: coeffs[i] * (-1)^i <= 0 for all i (sufficient for
  "no root < 0" since M167 is symmetric of odd degree 15 with all-nonneg
  eigenvalues expected)
- constant term = 0, linear term != 0 (simple root at 0, Eisenstein mode)
- exact eigenvalues (QQbar) all >= 0, confirming PSD directly as well

Second block: exact rational LDL^T decomposition of M167 (no pivoting,
natural class order). This gives a DIRECT PSD certificate usable in Lean
without touching Matrix.charpoly at all: M167 = L * diag(D) * L^T with L
unit lower triangular (rational entries) and D >= 0 (14 strictly positive
pivots + one zero pivot, matching kernel dimension 1 / rank 14). PSD then
follows from `Matrix.PosSemidef.mul_mul_conjTranspose_same` applied to the
nonneg-diagonal PSD fact, entirely at the level of matrix arithmetic
(`native_decide` over ℚ), never invoking eigenvalues or root-finding.

Date: 2026-07-01.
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
D = diagonal_matrix(ZZ, w)

eichler_ok = (B167 * D == D * B167.transpose())
print("Eichler relation B*D == D*B^T:", eichler_ok)

M167 = 3*D - B167 * D
print("M167 symmetric:", M167 == M167.transpose())

R.<x> = PolynomialRing(ZZ)
cp = M167.charpoly(x)
coeffs_low_to_high = list(cp)  # Sage list(poly) gives coeffs, constant first
print("degree:", cp.degree())
print("coeffs (const term first):")
print(coeffs_low_to_high)

alt_ok = all(coeffs_low_to_high[i] * (-1)**i <= 0 for i in range(len(coeffs_low_to_high)))
print("Descartes alternation c_i*(-1)^i <= 0 for all i:", alt_ok)
print("constant term c_0:", coeffs_low_to_high[0])
print("linear term c_1:", coeffs_low_to_high[1])

eigs = M167.eigenvalues()
print("eigenvalues:", sorted(eigs))
print("all eigenvalues >= 0:", all(e >= 0 for e in eigs))
print("kernel dimension:", M167.right_kernel().dimension())

import json
out = {
    "eichler_relation_holds": bool(eichler_ok),
    "M167_symmetric": bool(M167 == M167.transpose()),
    "charpoly_degree": int(cp.degree()),
    "charpoly_coeffs_const_first": [int(c) for c in coeffs_low_to_high],
    "descartes_alternation_holds": bool(alt_ok),
    "constant_term": int(coeffs_low_to_high[0]),
    "linear_term": int(coeffs_low_to_high[1]),
    "eigenvalues_sorted": [str(e) for e in sorted(eigs)],
    "all_eigenvalues_nonneg": bool(all(e >= 0 for e in eigs)),
    "kernel_dimension": int(M167.right_kernel().dimension()),
    "weights": [int(wi) for wi in w],
}
with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/81_deligne_psd_witness_167.json", "w") as f:
    json.dump(out, f, indent=2)
print("wrote receipt")

#######################################################################
# Second block: exact rational LDL^T decomposition (no pivoting)
#######################################################################

Mq = matrix(QQ, 15, 15, [[M167[i, j] for j in range(15)] for i in range(15)])

Lrows = [[QQ(1) if i == j else QQ(0) for j in range(15)] for i in range(15)]
Dv = [QQ(0)] * 15
Awork = [[Mq[i, j] for j in range(15)] for i in range(15)]

for k in range(15):
    Dv[k] = Awork[k][k]
    if Dv[k] == 0:
        continue
    for i in range(k + 1, 15):
        Lrows[i][k] = Awork[i][k] / Dv[k]
    for i in range(k + 1, 15):
        for j in range(k + 1, 15):
            Awork[i][j] = Awork[i][j] - Lrows[i][k] * Dv[k] * Lrows[j][k]

Lm = matrix(QQ, Lrows)
Dm = diagonal_matrix(QQ, Dv)
recon = Lm * Dm * Lm.transpose()
ldl_reconstructs = bool(recon == Mq)
ldl_pivots_nonneg = bool(all(d >= 0 for d in Dv))
print("LDL^T reconstructs M167:", ldl_reconstructs)
print("LDL^T pivots all >= 0:", ldl_pivots_nonneg)
print("LDL^T pivots:", Dv)
print("LDL^T zero-pivot count:", sum(1 for d in Dv if d == 0))

ldl_out = {
    "weights": [int(wi) for wi in w],
    "M167_int": [[int(M167[i, j]) for j in range(15)] for i in range(15)],
    "L_num": [[int(QQ(Lrows[i][j]).numerator()) for j in range(15)] for i in range(15)],
    "L_den": [[int(QQ(Lrows[i][j]).denominator()) for j in range(15)] for i in range(15)],
    "D_num": [int(QQ(d).numerator()) for d in Dv],
    "D_den": [int(QQ(d).denominator()) for d in Dv],
    "ldl_reconstructs_M167": ldl_reconstructs,
    "ldl_pivots_all_nonneg": ldl_pivots_nonneg,
    "zero_pivot_count": int(sum(1 for d in Dv if d == 0)),
}
with open("/Users/tbids/Projects/New Physics/thesis_final/16_riemann_hypothesis/sage/_out/81_deligne_psd_witness_167_ldl.json", "w") as f:
    json.dump(ldl_out, f, indent=2)
print("wrote LDL receipt")
