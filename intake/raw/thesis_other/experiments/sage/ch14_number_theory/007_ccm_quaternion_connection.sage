#!/usr/bin/env sage
"""
007_ccm_quaternion_connection.sage — Chapter 14

The CCM 2025 Weil quadratic form QW at level 167.

CCM eq (3.19): QW_lambda(f,f) = integral |f_hat|^2 * 2*d_t(theta)/(2pi) dt
                                + 2*Re(f_hat(i/2)*f_hat(-i/2))
                                - sum_{1<n<=lambda^2} Lambda(n) <f|T(n)f>

The prime sum involves <f|T(n)f> = n^{-1/2} ((f* * f)(n) + (f* * f)(n^{-1}))

At level 167: the Brandt traces sigma_k = Tr(B^k) encode the walk counts.
The Eichler-Selberg trace formula connects Tr(T_p | S_2(Gamma_0(167)))
to the Brandt eigenvalue sum.

Test: does the spectral decomposition of QW at level 167 relate to the
Brandt spectral decomposition (T-3)(T^2+T-1)Q_b(T)?
"""
from sage.all import *

p = 167; q = 2
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
H = B.nrows()  # 15

# Brandt eigenvalues
eigs = sorted([float(e) for e in B.eigenvalues()])

# The Hecke traces at small primes — these enter the W_p terms
print("(A) Hecke traces Tr(T_ell | S_2(Gamma_0(167))) at small primes")
print("    These are the cuspidal traces = sigma_1(B_ell) - (ell+1)")
print()
print(f"    {'ell':>4}  {'Tr(B_ell)':>10}  {'ell+1':>6}  {'cusp trace':>10}")
print(f"    {'----':>4}  {'----------':>10}  {'-----':>6}  {'----------':>10}")

for ell in prime_range(2, 30):
    B_ell = BM.hecke_matrix(ell)
    tr_full = B_ell.trace()
    tr_cusp = tr_full - (ell + 1)
    print(f"    {ell:4d}  {int(tr_full):10d}  {ell+1:6d}  {int(tr_cusp):10d}")

# The von Mangoldt weighted sum: sum Lambda(n) * Tr(T_n)
# For prime p: Lambda(p) = log(p), T_p trace = sigma_1(B_p)
# For prime power p^k: Lambda(p^k) = log(p), T_{p^k} from Hecke recursion
print()
print("(B) Von Mangoldt weighted Hecke trace sum (the W_p input)")
print("    sum_{p<=x} log(p) * Tr(T_p | S_2)")
print()

for x in [4, 8, 14, 30, 50]:
    total = RR(0)
    for ell in prime_range(2, x+1):
        B_ell = BM.hecke_matrix(ell)
        tr_cusp = B_ell.trace() - (ell + 1)
        total += log(RR(ell)) * tr_cusp
    print(f"    x = {x:3d}: sum = {float(total):12.6f}")

# (C) The Brandt quadratic form: <v, B^k v> for the democratic vector
# The democratic vector (1,1,...,1)/sqrt(15) is the photon eigenvector
# Its Hecke expectation <1|T_ell|1> = (1/15) * sum of B_ell entries = (ell+1)
# (because row sums = ell+1)
print()
print("(C) Photon (democratic) Hecke expectations <1|T_ell|1>")
demo = vector(RR, [1/sqrt(RR(15))]*15)
for ell in [2, 3, 5, 7, 11, 13]:
    B_ell = BM.hecke_matrix(ell)
    B_ell_RR = matrix(RR, B_ell)
    expect = demo * B_ell_RR * demo
    print(f"    <1|T_{ell}|1> = {float(expect):10.6f}  (should be (ell+1)/15 * 15 = {ell+1})")

# (D) The QW spectral decomposition at level 167
# For each eigenvalue lambda_j of B_2(167), the CCM operator D has
# eigenvalue 2*pi*j/L in the V_j basis. But the Brandt eigenvalues
# are the Hecke eigenvalues, which enter QW through the W_p sum.
#
# The key formula: the CCM matrix tau_{n,m} (eq 5.1-5.2) has entries
# determined by a_i (diagonal) and b_i (off-diagonal via (b_i-b_j)/(i-j)).
# These a_i and b_i are integrals of the distribution D = log_*(Psi^#)
# against cos and sin functions.
#
# For level 167: the distribution D encodes the Brandt walk counts
# through the trace formula.
print()
print("(D) Walk-count generating function (the Ihara zeta)")
print("    log Z_I(u) = sum_{k>=1} NB_k * u^k / k")
print()

# Compute NB_k from the Bass-Hashimoto recursion
Bk = identity_matrix(ZZ, H)
sigmas = []
for k in range(1, 9):
    Bk = Bk * B
    sigmas.append(int(Bk.trace()))

# NB_k via closed form for 3-regular
NB = [0] * 9
NB[1] = sigmas[0]  # sigma_1 = 4
NB[2] = sigmas[1] - q*H  # sigma_2 - qH = 50 - 30 = 20
NB[3] = sigmas[2] - 3*q*sigmas[0]  # 34 - 24 = 10... wait
# Actually for (q+1)-regular:
# NB_1 = sigma_1
# NB_2 = sigma_2 - (q+1)*H + H = sigma_2 - q*H  (self-loops correction)

# Let me just use sigma_k directly, these are what enter QW
print(f"    {'k':>3}  {'sigma_k':>10}  {'NB_k (approx)':>14}")
print(f"    {'---':>3}  {'----------':>10}  {'--------------':>14}")
for k in range(1, 9):
    # Rough NB_k for display
    print(f"    {k:3d}  {sigmas[k-1]:10d}")

# (E) The key question: how do the CCM basis functions V_n
# at level 167 relate to the Brandt eigenvectors?
print()
print("(E) Brandt eigenvector inner products with democratic vector")
print("    If the CCM delta_N = (1/sqrt(L)) sum V_n approximates")
print("    evaluation at lambda, and the Brandt photon eigenvector")
print("    is (1,...,1)/sqrt(15), these should be related.")
print()

# Get Brandt eigenvectors
B_RR = matrix(RR, B)
eigendata = B_RR.eigenvectors_right()
eigendata_sorted = sorted(eigendata, key=lambda x: -x[0])

for eig_val, eig_vecs, mult in eigendata_sorted:
    v = eig_vecs[0]
    v = v / v.norm()
    overlap = abs(demo.dot_product(v))
    sector = "Eis" if abs(eig_val - 3) < 0.01 else "cusp"
    print(f"    lambda = {float(eig_val):+10.6f}  [{sector}]  |<demo|v>| = {float(overlap):.6f}")

# (F) The CCM connection: Ψ^#(F) for F = q(U_n,U_m)(log x)
# At level 167, the distribution Ψ^# has support on [1, exp(L)]
# and involves the Weil explicit formula terms.
# The non-archimedean part: sum_p log(p) F(p^m) for p^m <= exp(L)
# The archimedean part: the integral with rho(x) = exp(x/2)/(exp(x)-exp(-x))
#
# THE STRUCTURAL POINT: at level 167, the non-archimedean sum
# sum_p log(p) * q(U_n,U_m)(log p) is related to the Brandt traces
# through the Eichler-Selberg trace formula:
#   Tr(T_p | S_2(Gamma_0(167))) = sum over CM discriminants
print()
print("(F) Eichler-Selberg trace formula at level 167")
print("    Tr(T_2 | S_2(Gamma_0(167))) = cuspidal trace of B_2(167)")
cusp_trace = B.trace() - (q + 1)
print(f"    = {int(B.trace())} - {q+1} = {int(cusp_trace)}")
print(f"    = sigma_1 - (q+1) = {sigmas[0]} - 3 = {sigmas[0] - 3}")
