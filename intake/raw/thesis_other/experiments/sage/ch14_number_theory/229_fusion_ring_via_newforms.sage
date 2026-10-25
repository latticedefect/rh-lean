#!/usr/bin/env sage
# 229_fusion_ring_via_newforms.sage
#
# Test the fusion ring closure at the proper level: Hecke eigenvalues of
# the actual orbit-a newform from Newforms(167, 2). The Fibonacci fusion
# rule τ² = 1 + τ at the eigenvalue level is:
#
#   a_p(τ)² = a_p(1) + a_p(τ)   for all primes p
#
# where:
#   - a_p(τ) = the Hecke eigenvalue of the orbit-a newform at p
#   - a_p(1) = the Eisenstein eigenvalue at p = σ_1(p) = p+1 (for prime p)
#
# So the Fibonacci rule predicts:
#   a_p(f_a)² = (p+1) + a_p(f_a)
#   a_p(f_a)² - a_p(f_a) - (p+1) = 0
#   a_p(f_a) = (1 ± √(4p+5)) / 2
#
# This is testable at every prime. If it holds, the orbit-a newform's
# Hecke eigenvalues satisfy the Fibonacci recursion at every prime, which
# would be a real structural result. If not, the fusion ring is only
# abstract on V_a, not realized at the Hecke level.
#
# Also test the Rankin-Selberg decomposition:
#   f ⊗ f = sym²(f) + Λ²(f)
# At weight 2 prime level, sym²(f)_p = a_p(f)² - p (standard).
# So a_p(f)² = sym²(f)_p + p.
# Fibonacci rule would require sym²(f)_p + p = (p+1) + a_p(f)
#                            ⟺ sym²(f)_p = 1 + a_p(f).
# Testable.

from sage.all import *

print("=" * 78)
print("RECEIPT 229: fusion ring closure on orbit-a — at the Hecke eigenvalue")
print("            level via Newforms(167, 2) (the proper test)")
print("=" * 78)

# ---------------------------------------------------------------------
# Step 1: Get the orbit-a newform from Newforms()
# ---------------------------------------------------------------------
print("\nStep 1: Newforms(167, 2) — get the orbit-a newform")
print("-" * 78)

forms = Newforms(167, 2, names='a')
print(f"  Number of Galois orbits: {len(forms)}")

f_golden = None
f_wild = None
for f in forms:
    dim = f.hecke_eigenvalue_field().degree()
    if dim == 2:
        f_golden = f
        print(f"  Golden orbit: Hecke field x^2 + x - 1, dim 2")
    elif dim == 12:
        f_wild = f
        print(f"  Wild orbit: Hecke field x^12 - ..., dim 12")

print(f"\n  Golden newform Hecke field: {f_golden.hecke_eigenvalue_field()}")
print(f"  Golden defining poly: {f_golden.hecke_eigenvalue_field().polynomial()}")

# Extract the golden generator
K_golden = f_golden.hecke_eigenvalue_field()
a0 = K_golden.gen()  # satisfies a0^2 + a0 - 1 = 0
print(f"  Generator a0: defining x^2 + x - 1 = 0, so a0 = 1/φ or -φ")
print(f"  a0^2 = {a0**2}, expect 1 - a0 = {1 - a0}, match? {a0**2 == 1 - a0}")

# ---------------------------------------------------------------------
# Step 2: Compute Hecke eigenvalues a_p(f) for first primes
# ---------------------------------------------------------------------
print("\n\nStep 2: Hecke eigenvalues a_p(f_a) at small primes")
print("-" * 78)

primes_to_test = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
eigenvalues = {}
for p in primes_to_test:
    if p == 167:
        continue  # ramified prime, skip
    a_p = f_golden.coefficient(p)
    eigenvalues[p] = a_p
    print(f"  a_{p}(f_a) = {a_p}")

# ---------------------------------------------------------------------
# Step 3: TEST THE FIBONACCI FUSION RULE AT THE HECKE LEVEL
# ---------------------------------------------------------------------
print("\n\nStep 3: Fibonacci rule test — a_p(f_a)² = (p+1) + a_p(f_a)?")
print("-" * 78)
print(f"  {'p':>3s} | {'a_p':>15s} | {'a_p²':>20s} | {'(p+1) + a_p':>20s} | {'Equal?':>8s}")
print(f"  {'-'*3:>3s} | {'-'*15:>15s} | {'-'*20:>20s} | {'-'*20:>20s} | {'-'*8:>8s}")

fibonacci_holds = True
for p in primes_to_test:
    if p == 167:
        continue
    a_p = eigenvalues[p]
    a_p_sq = a_p**2
    target = (p + 1) + a_p
    matches = (a_p_sq == target)
    if not matches:
        fibonacci_holds = False
    print(f"  {p:>3d} | {str(a_p)[:15]:>15s} | {str(a_p_sq)[:20]:>20s} | {str(target)[:20]:>20s} | {str(matches):>8s}")

print(f"\n  Fibonacci rule a_p(f)² == (p+1) + a_p(f) holds for ALL tested primes? {fibonacci_holds}")

# ---------------------------------------------------------------------
# Step 4: RANKIN-SELBERG DECOMPOSITION
# ---------------------------------------------------------------------
print("\n\nStep 4: Rankin-Selberg / symmetric-square decomposition")
print("-" * 78)
print(f"""
  For a weight-2 newform f at prime level, the symmetric square sym²(f)
  has Hecke eigenvalue at prime p:
      sym²(f)_p = a_p(f)² - p   (standard formula)
  And the tensor product f ⊗ f decomposes (formally):
      f ⊗ f = sym²(f) + Λ²(f)
  where Λ²(f) is the determinant / central character.

  At the level of Hecke traces:
      a_p(f)² = sym²(f)_p + p   (rearranging the formula above)

  Fibonacci rule would require:
      sym²(f)_p + p = (p + 1) + a_p(f)
      sym²(f)_p = 1 + a_p(f)

  Testing whether this holds at the Hecke level:
""")
print(f"  {'p':>3s} | {'a_p':>15s} | {'a_p² - p (=sym²)':>22s} | {'1 + a_p':>15s} | {'Equal?':>8s}")
print(f"  {'-'*3:>3s} | {'-'*15:>15s} | {'-'*22:>22s} | {'-'*15:>15s} | {'-'*8:>8s}")

sym_sq_rule_holds = True
for p in primes_to_test:
    if p == 167:
        continue
    a_p = eigenvalues[p]
    sym_sq_p = a_p**2 - p
    target = 1 + a_p
    matches = (sym_sq_p == target)
    if not matches:
        sym_sq_rule_holds = False
    print(f"  {p:>3d} | {str(a_p)[:15]:>15s} | {str(sym_sq_p)[:22]:>22s} | {str(target)[:15]:>15s} | {str(matches):>8s}")

print(f"\n  sym²(f)_p == 1 + a_p(f) holds for ALL tested primes? {sym_sq_rule_holds}")

# ---------------------------------------------------------------------
# Step 5: What IS a_p(f)² in terms of the Hecke algebra?
# ---------------------------------------------------------------------
print("\n\nStep 5: What relation actually holds for a_p(f)?")
print("-" * 78)
print(f"""
  For the orbit-a newform, a_p satisfies its minimal polynomial over Q,
  which is the same charpoly factor x² + x - 1 (since the Hecke field
  is Q(√5)). Specifically, the two Galois conjugates a_p and a_p' satisfy:

      (a_p)(a_p') = product of roots of charpoly_p
      a_p + a_p' = sum of roots = -(coefficient of x in charpoly_p)

  Sage's a_p is the algebraic number; its square a_p² is computed in the
  Hecke field. Let me also check the relation between a_p and a_2:

  At p=2: a_2 = a0 satisfies a0² + a0 - 1 = 0, so a0² = 1 - a0.
  At higher p: a_p has its own minimal polynomial.

  The question is whether a_p satisfies a Fibonacci-style relation
  AT EVERY p, or only at p=2 (where the orbit-a poly is what defines it).
""")

# Check a_p's minimal polynomial at each prime
print(f"  {'p':>3s} | {'a_p':>15s} | {'a_p min poly':>40s}")
print(f"  {'-'*3:>3s} | {'-'*15:>15s} | {'-'*40:>40s}")
for p in primes_to_test:
    if p == 167:
        continue
    a_p = eigenvalues[p]
    try:
        min_poly = a_p.minpoly()
        print(f"  {p:>3d} | {str(a_p)[:15]:>15s} | {str(min_poly)[:40]:>40s}")
    except Exception as e:
        print(f"  {p:>3d} | error: {e}")

# ---------------------------------------------------------------------
# Step 6: Honest report
# ---------------------------------------------------------------------
print("\n" + "=" * 78)
print("REPORT")
print("=" * 78)
print(f"""
  Test 1 — Fibonacci rule a_p(f)² == (p+1) + a_p(f) at Hecke level:
    Holds for ALL tested primes? {fibonacci_holds}

  Test 2 — sym²(f)_p == 1 + a_p(f) at Hecke level:
    Holds for ALL tested primes? {sym_sq_rule_holds}

  Read the per-prime tables above for the per-prime data.

  No synthesis added. Booleans report the actual algebraic equalities.
""")
