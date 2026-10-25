"""BTV / anomaly nullspace from the papers' printed coefficients, exact over QQ. 2026-09-03.
Rows on (n0, n_half, n1, n0'): vacuum energy 2110.06258 eq. (13); a (16a); c (16b).
Cross-check against 2509.09346 eq. (12): beta_{Lambda/G}, beta_1, beta_2, beta_{1/G}.
Companion of thesis receipt 04_substrate/sage/45_turok_krein_anomaly_tests.sage (slide-sourced there)."""
M = matrix(QQ, [[1, -2, 2, 2], [1, 11/2, 62, -28], [1, 3, 12, -8]])
print("rows E_k(13), a(16a), c(16b) on (n0, n_half, n1, n0'):"); print(M)
print("rank =", M.rank(), "; right kernel =", M.right_kernel().basis())
v = M.right_kernel().basis()[0]; v = v / v[2]
print("ray with n1 = 1: (n0 : n_half : n1 : n0') =", tuple(v), "  i.e. (n1 : n_half : n0 : n0') =", (v[2], v[1], v[0], v[3]))
sm = vector(QQ, [0, 48, 12, 36]); print("M * (0,48,12,36) =", M*sm)
btv = {"beta_Lambda/G": vector(QQ, [1, -2, 2, 2]), "beta_1": vector(QQ, [3/2, 9/2, 18, -12]),
       "beta_2": vector(QQ, [-1/2, -11/4, -31, 14]), "beta_1/G": vector(QQ, [0, 1, -4, 1])}
for k, r in btv.items(): print(f"{k:14s} . (0,48,12,36) = {r*sm}")
print("beta_1 / c-row  =", set(btv["beta_1"][i]/M[2][i] for i in range(4)))
print("beta_2 / a-row  =", set(btv["beta_2"][i]/M[1][i] for i in range(4)))
print("beta_L/G / E-row=", set(btv["beta_Lambda/G"][i]/M[0][i] for i in range(4)))
print("G~* = 12 pi / (beta_1/G weight) =", 12*pi/(btv["beta_1/G"]*sm))

# ---- explicit evaluation of BTV eq. 12 on the fixed point (added 2026-09-03) ----
n1, n12, n0, n0p = 12, 48, 0, 36
print("beta_{Lambda/G} = n0 - 2 n_{1/2} + 2 n1 + 2 n0' =", n0 - 2*n12 + 2*n1 + 2*n0p)
print("beta_{1/G}      = n_{1/2} - 4 n1 + n0'       =", n12 - 4*n1 + n0p)
print("bosonic dof 2 n1 + 2 n0' + n0 =", 2*n1 + 2*n0p + n0, " fermionic 2 n_{1/2} =", 2*n12)
