#!/usr/bin/env sage
"""
Verification script 02: Eichler condition T_2(i,j) >= 0 at all primes to 997.

Reproduces: proof.md Section 2 (168/168 PASS).
"""
from sage.all import *

print("=" * 70)
print("SCRIPT 02 — EICHLER VERIFICATION: T_2 >= 0 AT ALL PRIMES")
print("=" * 70)

q = 2
passed = 0
failed = 0
total = 0

for p in primes(2, 998):
    total += 1
    B = BrandtModule(p)
    T = B.hecke_matrix(q)
    dim = T.nrows()
    min_e = min(T[i,j] for i in range(dim) for j in range(dim))
    if min_e >= 0:
        passed += 1
    else:
        failed += 1
        print("  FAIL at p = %d: min entry = %d" % (p, min_e))

print("\n  Primes tested: %d (p = 2 to 997)" % total)
print("  PASSED: %d" % passed)
print("  FAILED: %d" % failed)
print("\n  Eichler condition T_2(i,j) >= 0: %s" %
      ("ALL PASS" if failed == 0 else "FAILURES FOUND"))

print("\n" + "=" * 70)
print("SCRIPT 02 COMPLETE: %d/%d PASS" % (passed, total))
print("=" * 70)
