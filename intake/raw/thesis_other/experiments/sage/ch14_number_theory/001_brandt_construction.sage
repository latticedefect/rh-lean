#!/usr/bin/env sage
# 001_brandt_construction.sage
# Chapter 14 — canonical receipt for B_2(167) construction and basic properties.
# Pure math. No physics labels.

from sage.all import *

p = 167
q = 2

print("="*72)
print(f"RECEIPT 001: Brandt module at p = {p}, q = {q}")
print("="*72)

# 1. Construct the Brandt module
BM = BrandtModule(p)
B = BM.hecke_matrix(q)
H = B.nrows()

print(f"\n1. CONSTRUCTION")
print(f"   H(p) = {H}")
print(f"   Eichler mass formula: (p + 13)/12 = ({p} + 13)/12 = {(p+13)//12}")
assert H == (p + 13) // 12, "Eichler mass formula FAILED"
print(f"   Eichler mass formula: VERIFIED")

# 2. Basic matrix properties
print(f"\n2. MATRIX PROPERTIES")
print(f"   Dimension: {B.nrows()} x {B.ncols()}")
print(f"   Symmetric: {B == B.transpose()}")
row_sums = [sum(B[i,j] for j in range(H)) for i in range(H)]
print(f"   Row sums: {set(row_sums)} (should be {{q+1}} = {{{q+1}}})")
assert all(s == q + 1 for s in row_sums), "Row sum check FAILED"
print(f"   Row sums: VERIFIED")

# 3. Walk-count traces
print(f"\n3. WALK-COUNT TRACES sigma_k = Tr(B^k)")
traces = {}
for k in range(1, 9):
    Bk = B**k
    sk = sum(Bk[i,i] for i in range(H))
    traces[k] = int(sk)
    print(f"   sigma_{k} = {sk}")

# 4. Determinant
det_B = B.determinant()
print(f"\n4. DETERMINANT")
print(f"   det(B) = {det_B}")

# 5. Characteristic polynomial
print(f"\n5. CHARACTERISTIC POLYNOMIAL")
cp = B.charpoly()
print(f"   charpoly = {cp}")

# Factor over Q
R = PolynomialRing(QQ, 'T')
T = R.gen()
cp_qq = R(cp.list())
factors = cp_qq.factor()
print(f"   Factorization over Q:")
for fac, mult in factors:
    print(f"     {fac}  (degree {fac.degree()}, multiplicity {mult})")

# 6. Eigenvalues and spectral sectors
print(f"\n6. EIGENVALUES")
eigs = sorted([float(e) for e in B.eigenvalues()])
print(f"   All 15 eigenvalues (sorted):")
for i, e in enumerate(eigs):
    print(f"     lambda_{i+1:2d} = {e:+.10f}")

# Identify sectors
eis_eig = q + 1  # = 3
cusp_eigs = [e for e in eigs if abs(e - eis_eig) > 0.01]
print(f"\n   Eisenstein eigenvalue: {eis_eig}")
print(f"   Cuspidal eigenvalues: {len(cusp_eigs)} (should be {H-1} = 14)")

# 7. Deligne-Ramanujan verification
print(f"\n7. DELIGNE-RAMANUJAN BOUND at ell = {q}")
bound = 2 * float(sqrt(q))
print(f"   Ramanujan bound: 2*sqrt({q}) = {bound:.10f}")
max_cusp = max(abs(e) for e in cusp_eigs)
print(f"   Max |lambda_cusp| = {max_cusp:.10f}")
all_pass = all(abs(e) <= bound + 1e-12 for e in cusp_eigs)
print(f"   All 14 cuspidal eigenvalues satisfy |lambda| <= 2*sqrt(q): {all_pass}")
assert all_pass, "DELIGNE BOUND VIOLATED"
print(f"   DELIGNE BOUND: VERIFIED")

# 8. Deligne at multiple primes
print(f"\n8. DELIGNE-RAMANUJAN AT MULTIPLE PRIMES")
test_primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29]
all_primes_pass = True
for ell in test_primes:
    B_ell = BM.hecke_matrix(ell)
    ell_eigs = [float(e) for e in B_ell.eigenvalues()]
    ell_eis = ell + 1
    ell_cusp = [e for e in ell_eigs if abs(e - ell_eis) > 0.01]
    ell_bound = 2 * float(sqrt(ell))
    ell_max = max(abs(e) for e in ell_cusp)
    ell_pass = all(abs(e) <= ell_bound + 1e-9 for e in ell_cusp)
    status = "PASS" if ell_pass else "FAIL"
    print(f"   T_{ell:>2}: bound = {ell_bound:>8.4f}, max|cusp| = {ell_max:>8.4f}  [{status}]")
    if not ell_pass:
        all_primes_pass = False

print(f"\n   All {len(test_primes)} primes pass Deligne: {all_primes_pass}")
assert all_primes_pass, "DELIGNE MULTI-PRIME CHECK FAILED"

# 9. Non-backtracking 6-walk count
print(f"\n9. NON-BACKTRACKING 6-WALK COUNT (Bass-Hashimoto)")
s2 = traces[2]
s4 = traces[4]
s6 = traces[6]
NB6 = s6 - 10*s4 + 24*s2 - 8*H
print(f"   N_B6 = sigma_6 - 10*sigma_4 + 24*sigma_2 - 8*H")
print(f"        = {s6} - 10*{s4} + 24*{s2} - 8*{H}")
print(f"        = {s6} - {10*s4} + {24*s2} - {8*H}")
print(f"        = {NB6}")
assert NB6 == 144, f"NB6 should be 144, got {NB6}"
print(f"   N_B6 = 144: VERIFIED")

# 10. Hashimoto discriminant at orbit-a
print(f"\n10. HASHIMOTO DISCRIMINANT (orbit-a)")
trace_a = -1  # from T^2 + T - 1
delta_hash = trace_a**2 - 4*q
print(f"    orbit-a trace = {trace_a}")
print(f"    Delta = trace^2 - 4q = {trace_a}^2 - 4*{q} = {delta_hash}")
print(f"    |Delta| = {abs(delta_hash)}")
print(f"    alpha^(-1) backbone = N_B6 - |Delta| = {NB6} - {abs(delta_hash)} = {NB6 - abs(delta_hash)}")

print(f"\n{'='*72}")
print(f"ALL CHECKS PASSED")
print(f"{'='*72}")
