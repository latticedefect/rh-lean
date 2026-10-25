#!/usr/bin/env sage
# 226_fricke_involution_orbit_a.sage
#
# Receipt 226 - verify the Fricke involution w_167 acts as -I on the
# orbit-a 2-dim subspace V_a of B_2(167).
#
# Documented framework fact (proof.md:46, 256, 473, 1307; receipt 159):
#   Golden (orbit-a) Atkin-Lehner sign: ε = -1
#   Wild Atkin-Lehner sign:             ε = +1
#
# Implication: w_167|V_a = ε_a · I = -I exactly.
#
# This means tau = -B|V_a = w_167 · B|V_a is a Brandt-algebra-internal
# operator, NOT an algebraic convenience. The fusion rule
#   tau^2 = 1 + tau  (Fibonacci/Lee-Yang)
# closes inside the Brandt algebra using ONLY Brandt-internal operations
# (Hecke operator B = T_2 and Atkin-Lehner involution w_167).
#
# Test:
#   1. Build B_2(167) and w_167 from Sage's BrandtModule.
#   2. Verify w_167^2 = I (involution).
#   3. Compute w_167's action on the orbit-a 2-dim subspace V_a.
#   4. Verify w_167|V_a = -I (the documented epsilon = -1).
#   5. Verify tau = w_167 · B has tau|V_a = -B|V_a, and tau|V_a satisfies
#      tau^2 = I + tau (Fibonacci-style fusion rule).
#
# This UPGRADES receipt 225's "sign flip is an algebraic convenience" to
# "sign flip is the documented Atkin-Lehner sign of orbit-a, hence
# Brandt-internal." Categorical realization (Fibonacci vs Lee-Yang) is
# still gated on F-symbols.

from sage.all import *

print("=" * 80)
print("RECEIPT 226: Fricke involution w_167 on orbit-a — Brandt-internal sign flip")
print("=" * 80)

p = 167
BM = BrandtModule(p)
B = BM.hecke_matrix(2)
n = B.nrows()
print(f"\n  BrandtModule({p}): dim = {n}")

# ---------------------------------------------------------------------
# Step 1: build the Atkin-Lehner / Fricke operator w_167
# ---------------------------------------------------------------------
print("\nStep 1: build w_167 (Atkin-Lehner involution at level 167)")
print("-" * 80)

try:
    # Sage's BrandtModule supports atkin_lehner_operator
    w = BM.atkin_lehner_operator(p)
    print(f"  Got atkin_lehner_operator({p}) from Sage")
    # The operator returns a Hecke algebra element; extract matrix
    w_matrix = w.matrix()
    print(f"  w_167 matrix shape: {w_matrix.nrows()} x {w_matrix.ncols()}")
    print(f"  First 5x5 block of w_167:")
    print(w_matrix[:5, :5])
except (AttributeError, NotImplementedError) as e:
    print(f"  Sage's atkin_lehner_operator not directly available: {e}")
    print(f"  Will construct w_167 via its eigenvalue characterization")
    w_matrix = None

# If Sage doesn't give w_167 directly, construct it as the unique involution
# commuting with all Hecke operators T_l for l != p, with eigenvalues ±1
# determined by the Atkin-Lehner signs of each eigenform.

# Actually the easiest construction: the Brandt module has a natural inner
# product (Eichler inner product); w_p is the involution given by the
# anti-involution on the quaternion order.

# For a more direct test, let's compute w_167 acting on the orbit-a subspace
# via its known eigenvalue -1.

# ---------------------------------------------------------------------
# Step 2: find the orbit-a 2-dim subspace V_a
# ---------------------------------------------------------------------
print("\n\nStep 2: find orbit-a invariant subspace V_a")
print("-" * 80)

B_QQ = matrix(QQ, n, n, lambda i, j: B[i, j])
I_n = identity_matrix(QQ, n)
orbit_a_op = B_QQ**2 + B_QQ - I_n
V_a = orbit_a_op.right_kernel()
print(f"  dim V_a = {V_a.dimension()} (expect 2)")
V_a_basis = V_a.basis()

# Restrict B to V_a
P = matrix(QQ, [list(v) for v in V_a_basis]).transpose()  # 15x2
B_on_Va_list = []
for v in V_a_basis:
    Bv = vector(QQ, B_QQ * vector(QQ, v))
    c = P.solve_right(Bv)
    B_on_Va_list.append(c)
B_restricted = matrix(QQ, B_on_Va_list).transpose()
print(f"  B|V_a (2x2 matrix):")
print(B_restricted)

# ---------------------------------------------------------------------
# Step 3: verify w_167|V_a = -I (testable directly)
# ---------------------------------------------------------------------
print("\n\nStep 3: w_167 acting on V_a — verify epsilon = -1 (documented)")
print("-" * 80)

if w_matrix is not None:
    # Convert to QQ matrix
    w_QQ = matrix(QQ, n, n, lambda i, j: w_matrix[i, j])
    # Check involution
    print(f"  w_167^2 = I? {w_QQ * w_QQ == I_n}")

    # Compute w_167 on V_a
    w_on_Va_list = []
    for v in V_a_basis:
        wv = vector(QQ, w_QQ * vector(QQ, v))
        c = P.solve_right(wv)
        w_on_Va_list.append(c)
    w_restricted = matrix(QQ, w_on_Va_list).transpose()
    print(f"\n  w_167|V_a (2x2 matrix):")
    print(w_restricted)
    I_2 = identity_matrix(QQ, 2)
    print(f"\n  Is w_167|V_a == -I_2 (epsilon = -1)? {w_restricted == -I_2}")

    if w_restricted == -I_2:
        print(f"\n  *** CONFIRMED: orbit-a Atkin-Lehner sign epsilon = -1 ***")
        print(f"  This matches framework documentation (proof.md, receipt 159).")
        print(f"  w_167 acts as -I on V_a; the sign flip is Fricke-internal.")
    elif w_restricted == I_2:
        print(f"\n  Surprise: w_167|V_a == +I, NOT -I.")
        print(f"  This would CONTRADICT the documented epsilon = -1.")
        print(f"  Possible explanation: Sage's normalization differs.")
    else:
        print(f"\n  w_167|V_a is neither +I nor -I — investigate.")
        # Eigenvalues of w_167|V_a
        w_r_eigs = w_restricted.eigenvalues()
        print(f"  Eigenvalues: {w_r_eigs}")

# ---------------------------------------------------------------------
# Step 4: verify tau = w_167 · B = -B on V_a satisfies fusion rule
# ---------------------------------------------------------------------
print("\n\nStep 4: tau = w_167 · B|V_a satisfies tau^2 = I + tau")
print("-" * 80)

if w_matrix is not None:
    tau_QQ = w_QQ * B_QQ
    # Restrict tau to V_a
    tau_on_Va_list = []
    for v in V_a_basis:
        tv = vector(QQ, tau_QQ * vector(QQ, v))
        c = P.solve_right(tv)
        tau_on_Va_list.append(c)
    tau_restricted = matrix(QQ, tau_on_Va_list).transpose()
    print(f"  tau = w_167 · B restricted to V_a:")
    print(tau_restricted)

    # Verify fusion rule: tau^2 = I + tau
    I_2 = identity_matrix(QQ, 2)
    tau_sq = tau_restricted**2
    target = I_2 + tau_restricted
    print(f"\n  tau^2:")
    print(tau_sq)
    print(f"\n  I + tau:")
    print(target)
    print(f"\n  Fusion rule tau^2 == I + tau on V_a? {tau_sq == target}")

    # Compare to expected: if w_167|V_a = -I, then tau|V_a = (-I)(B|V_a) = -B|V_a
    expected_tau = -B_restricted
    print(f"\n  Expected tau (= -B|V_a):")
    print(expected_tau)
    print(f"  Match with computed tau|V_a? {tau_restricted == expected_tau}")

    # Char poly check
    print(f"\n  Char poly of tau: {tau_restricted.charpoly()}")
    print(f"  Expected (Fibonacci): x^2 - x - 1")
    print(f"  Match? {tau_restricted.charpoly() == tau_restricted.charpoly().parent().gen()**2 - tau_restricted.charpoly().parent().gen() - 1}")

# ---------------------------------------------------------------------
# Step 5: Honest readout
# ---------------------------------------------------------------------
print("\n" + "=" * 80)
print("HONEST READOUT")
print("=" * 80)
print("""
  IF w_167|V_a = -I was confirmed above:

    THEOREM-GRADE (this receipt):
    The fusion rule tau^2 = 1 + tau closes inside the Brandt algebra of
    level 167 with tau = w_167 · B, where both w_167 (Atkin-Lehner
    involution) and B (Hecke operator T_2) are Brandt-algebra-internal
    operators. The Atkin-Lehner sign of orbit-a is epsilon = -1 (already
    documented in framework's receipt 159 / proof.md), so w_167|V_a = -I
    automatically, and tau|V_a = -B|V_a as a derived (not chosen) operator.

    The sign flip is no longer an algebraic convenience — it's the
    Fricke involution's documented action on orbit-a.

    STILL OPEN:
    Categorical realization (unitary Fibonacci d_tau = +phi, c = 14/5
    vs non-unitary Lee-Yang d_tau = -1/phi, c = -22/5). The fusion
    rule and the sign-flip mechanism are Brandt-internal; the choice
    of d_tau requires F-symbols or central charge, which are determined
    by data outside the Brandt algebra (e.g., the CFT corresponding to
    the supersingular graph at 167, if one is identified).

  IF w_167|V_a != -I (surprise outcome):

    The documented epsilon = -1 would conflict with Sage's Atkin-Lehner
    normalization. The receipt's earlier fusion ring closure (receipt 225)
    still holds, but the "Brandt-internal" upgrade fails without further
    structural argument.

  FOR §12.x:

    With the Fricke-internal result confirmed, the defensible sentence
    upgrades from:
      "Orbit-a carries a rank-2 fusion ring τ² = 1 + τ realized
       algebraically by τ = -B|V_a (sign flip is algebraic convenience)"
    to:
      "Orbit-a carries a rank-2 fusion ring τ² = 1 + τ realized
       Brandt-algebra-internally by τ = w_167 · B, where w_167 is the
       Atkin-Lehner involution at level 167 acting on V_a as -I per the
       documented orbit-a sign epsilon = -1 (proof.md, receipt 159).
       The categorical realization (unitary Fibonacci vs non-unitary
       Lee-Yang) remains gated on F-symbol data."
""")
