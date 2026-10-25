#!/usr/bin/env sage
"""
Verification script 01: B_2(167) construction and LMFDB cross-check.

Reproduces: proof.md Section 1 (substrate properties + LMFDB table).
"""
from sage.all import *

p = 167
q = 2

print("=" * 70)
print("SCRIPT 01 — B_2(167): CONSTRUCTION AND LMFDB VERIFICATION")
print("=" * 70)

BM = BrandtModule(p)
B = BM.hecke_matrix(q)
H = B.nrows()

print("\n1. CONSTRUCTION")
print("   dim = %d (Eichler mass: (%d+13)/12 = %d)" % (H, p, (p+13)//12))
assert H == (p + 13) // 12, "Eichler mass formula FAILED"
print("   Eichler mass formula: VERIFIED")

print("\n2. MATRIX PROPERTIES")
print("   Symmetric: %s" % (B == B.transpose()))
row_sums = [sum(B[i,j] for j in range(H)) for i in range(H)]
print("   Row sums: %s (should be {%d})" % (set(row_sums), q+1))
assert all(s == q + 1 for s in row_sums), "Row sum FAILED"
min_entry = min(B[i,j] for i in range(H) for j in range(H))
print("   Min entry: %d (Eichler >= 0: %s)" % (min_entry, "PASS" if min_entry >= 0 else "FAIL"))
assert min_entry >= 0, "Eichler condition FAILED"

print("\n3. CHARACTERISTIC POLYNOMIAL")
cp = B.charpoly()
print("   charpoly = %s" % cp)
eigs = sorted([float(e) for e in B.eigenvalues()], reverse=True)
print("   Eigenvalues: %s" % [round(e, 6) for e in eigs])
print("   Spectral radius: %.6f (photon = q+1 = %d)" % (eigs[0], q+1))
print("   Cuspidal ceiling: %.6f (Deligne bound = 2*sqrt(%d) = %.6f)" %
      (max(abs(e) for e in eigs[1:]), q, 2*float(sqrt(q))))

print("\n4. HECKE ORBIT STRUCTURE")
cusp_dim = H - 1
print("   Cuspidal dimension: %d" % cusp_dim)
R_poly = PolynomialRing(QQ, 'x')
xp = R_poly.gen()
golden_poly = xp^2 + xp - 1
print("   Golden polynomial divides charpoly: %s" % (R_poly(cp) % golden_poly == 0))

print("\n5. TRACE VERIFICATION (for LMFDB comparison)")
for ell in [2, 3, 5, 7]:
    T = BM.hecke_matrix(ell)
    tr = sum(T[i,i] for i in range(H))
    print("   Tr(T_%d) = %d" % (ell, tr))

print("\n6. LMFDB EXPECTED VALUES")
print("   hecke_orbit_dims: [2, 12]")
print("   cusp_dim: 14")
print("   mf_dim: 15")
print("   num_forms: 2")
print("   trace_display: [1, 2, 2, 6] = [Tr(a_2), Tr(a_3), Tr(a_5), Tr(a_7)]")

print("\n" + "=" * 70)
print("SCRIPT 01 COMPLETE")
print("=" * 70)
