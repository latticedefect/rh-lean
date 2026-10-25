#!/usr/bin/env sage
# 227_based_ring_structure_constants_orbit_a.sage
#
# Receipt 227 - supersedes receipt 225's "Cayley-Hamilton" framing with the
# actual theorem content per Tom's catch: every 2x2 matrix satisfies its own
# char poly, so "τ² = I + τ by Cayley-Hamilton" is trivially true and carries
# no information. The real theorem-grade content is BASED-RING NON-NEGATIVITY.
#
# THE ACTUAL THEOREM:
#   Given B_2(167) restricted to its 2-dim orbit-a eigenspace V_a, with
#   eigenvalues {-φ, 1/φ}, there are two candidate sign choices for a τ-like
#   operator: +B|V_a and -B|V_a. They give DIFFERENT based-ring structure
#   constants on the rank-2 ring {1, τ}, and exactly ONE of them is a valid
#   based fusion ring (non-negative integer structure constants).
#
#     +B|V_a:  charpoly x² + x - 1, so (+B)² = I - B → structure constants
#              N^1_{ττ} = +1, N^τ_{ττ} = -1.
#              ONE STRUCTURE CONSTANT IS NEGATIVE → INVALID based fusion ring.
#
#     -B|V_a:  τ² = I + τ → structure constants
#              N^1_{ττ} = +1, N^τ_{ττ} = +1.
#              BOTH STRUCTURE CONSTANTS NON-NEGATIVE → VALID golden fusion ring.
#
#   The sign flip τ = -B|V_a is the UNIQUE choice making orbit-a a valid
#   based fusion ring on Q(√5). Non-negativity is a real, non-trivial
#   constraint (Cayley-Hamilton is not).
#
# Combined with receipt 226 (Fricke check, w_167|V_a = +I): the sign flip
# is NOT supplied by any natural Brandt-internal operator; it is an external
# convention required to satisfy fusion-ring non-negativity. The categorical
# realization remains gated on F-symbols.
#
# This is the receipt-225-replacement framing per Tom's correction.

from sage.all import *

print("=" * 80)
print("RECEIPT 227: based-ring structure constants on B_2(167) orbit-a")
print("           — the sign flip is forced by NON-NEGATIVITY, not Cayley-Hamilton")
print("=" * 80)

# ---------------------------------------------------------------------
# Step 1: rebuild B_2(167), find orbit-a subspace V_a, restrict B
# ---------------------------------------------------------------------
print("\nStep 1: B|V_a (orbit-a restriction)")
print("-" * 80)

p = 167
BM = BrandtModule(p)
B = BM.hecke_matrix(2)
n = B.nrows()
B_QQ = matrix(QQ, n, n, lambda i, j: B[i, j])
I_n = identity_matrix(QQ, n)

orbit_a_op = B_QQ**2 + B_QQ - I_n
V_a = orbit_a_op.right_kernel()
V_a_basis = V_a.basis()
P = matrix(QQ, [list(v) for v in V_a_basis]).transpose()

# Restrict B to V_a
B_on_Va_list = []
for v in V_a_basis:
    Bv = vector(QQ, B_QQ * vector(QQ, v))
    c = P.solve_right(Bv)
    B_on_Va_list.append(c)
B_restricted = matrix(QQ, B_on_Va_list).transpose()
print(f"  B|V_a:")
print(B_restricted)

I_2 = identity_matrix(QQ, 2)

# ---------------------------------------------------------------------
# Step 2: structure constants for τ = +B|V_a (the WRONG sign)
# ---------------------------------------------------------------------
print("\n\nStep 2: candidate τ = +B|V_a — read off based-ring structure constants")
print("-" * 80)

tau_plus = B_restricted
tau_plus_sq = tau_plus ** 2
print(f"  τ = +B|V_a")
print(f"  τ² = ")
print(tau_plus_sq)
print(f"  We want to express τ² = a·I + b·τ (so a, b are the structure")
print(f"  constants for the basis {{1, τ}}).")

# Solve τ² = a I + b τ → match entries
# τ² == a · I + b · B|V_a
# If we use the τ = B|V_a basis, and 1 = I, then a = coefficient of I, b = coefficient of τ
# This is unique because {I, τ} is 2-dim basis of the 2x2 matrix algebra (assuming τ != scalar)
# τ² - a·I - b·τ = 0  →  solve
# Match (1,1) and (1,2) entries:
#   (τ²)_{11} = a + b·(τ)_{11}
#   (τ²)_{12} = b·(τ)_{12}
# So b = (τ²)_{12} / (τ)_{12}  (if (τ)_{12} != 0)
if tau_plus[0, 1] != 0:
    b_plus = tau_plus_sq[0, 1] / tau_plus[0, 1]
    a_plus = tau_plus_sq[0, 0] - b_plus * tau_plus[0, 0]
    print(f"\n  Solving τ² = a·I + b·τ:")
    print(f"    b = (τ²)_{{0,1}} / (τ)_{{0,1}} = {tau_plus_sq[0,1]} / {tau_plus[0,1]} = {b_plus}")
    print(f"    a = (τ²)_{{0,0}} - b·(τ)_{{0,0}} = {tau_plus_sq[0,0]} - {b_plus}·{tau_plus[0,0]} = {a_plus}")
    # Verify
    check = a_plus * I_2 + b_plus * tau_plus
    assert check == tau_plus_sq, "Decomposition failed!"
    print(f"\n  Verify: a·I + b·τ matches τ²? {check == tau_plus_sq}")
    print(f"\n  STRUCTURE CONSTANTS for τ = +B|V_a:")
    print(f"    N^1_{{ττ}} = a = {a_plus}")
    print(f"    N^τ_{{ττ}} = b = {b_plus}")
    if b_plus < 0 or a_plus < 0:
        print(f"\n  ★ ONE OR BOTH CONSTANTS IS NEGATIVE.")
        print(f"  ★ This is NOT a valid based fusion ring (requires N^k_{{ij}} ∈ ℤ≥0).")

# ---------------------------------------------------------------------
# Step 3: structure constants for τ = -B|V_a (the RIGHT sign)
# ---------------------------------------------------------------------
print("\n\nStep 3: candidate τ = -B|V_a — read off based-ring structure constants")
print("-" * 80)

tau_minus = -B_restricted
tau_minus_sq = tau_minus ** 2
print(f"  τ = -B|V_a")
print(f"  τ² = ")
print(tau_minus_sq)

if tau_minus[0, 1] != 0:
    b_minus = tau_minus_sq[0, 1] / tau_minus[0, 1]
    a_minus = tau_minus_sq[0, 0] - b_minus * tau_minus[0, 0]
    print(f"\n  Solving τ² = a·I + b·τ:")
    print(f"    b = (τ²)_{{0,1}} / (τ)_{{0,1}} = {tau_minus_sq[0,1]} / {tau_minus[0,1]} = {b_minus}")
    print(f"    a = (τ²)_{{0,0}} - b·(τ)_{{0,0}} = {tau_minus_sq[0,0]} - {b_minus}·{tau_minus[0,0]} = {a_minus}")
    check = a_minus * I_2 + b_minus * tau_minus
    assert check == tau_minus_sq
    print(f"\n  Verify: a·I + b·τ matches τ²? {check == tau_minus_sq}")
    print(f"\n  STRUCTURE CONSTANTS for τ = -B|V_a:")
    print(f"    N^1_{{ττ}} = a = {a_minus}")
    print(f"    N^τ_{{ττ}} = b = {b_minus}")
    if a_minus >= 0 and b_minus >= 0:
        print(f"\n  ★ BOTH STRUCTURE CONSTANTS NON-NEGATIVE.")
        print(f"  ★ This IS a valid based fusion ring on Q(√5).")
        print(f"  ★ Golden fusion rule τ² = 1 + τ with N^1_{{ττ}} = N^τ_{{ττ}} = 1.")

# ---------------------------------------------------------------------
# Step 4: The ACTUAL theorem-grade statement
# ---------------------------------------------------------------------
print("\n\nStep 4: The theorem (replaces 'Cayley-Hamilton' framing of receipt 225)")
print("-" * 80)
print("""
  THEOREM (replaces receipt 225's vacuous Cayley-Hamilton framing):

    Of the two sign choices ±B|V_a for the candidate τ operator on B_2(167)'s
    2-dim orbit-a invariant subspace, exactly ONE yields a valid based
    fusion ring on Q(√5):

      +B|V_a:  structure constants {N^1, N^τ} = {+1, -1}.
               The -1 fails the based-ring non-negativity axiom.
               INVALID.

      -B|V_a:  structure constants {N^1, N^τ} = {+1, +1}.
               Both non-negative. The golden fusion rule
               τ² = 1·𝟙 + 1·τ closes.
               VALID rank-2 based fusion ring.

    The sign flip τ = -B|V_a is the UNIQUE choice satisfying non-negativity.
    This IS the substantive content — the constraint that disqualifies the
    bare +B|V_a is non-trivial (non-negativity of integer structure constants
    is a real axiom of based fusion rings; Cayley-Hamilton trivially holds
    for any 2x2 matrix and carries no information).

  COMBINED WITH RECEIPT 226 (Fricke check):
    The Atkin-Lehner involution w_167 acts as +I on V_a (Sage-verified
    via modular symbols, receipt 226). Therefore τ = w_167 · B|V_a = +B|V_a,
    which is the INVALID sign choice. The sign flip required for the valid
    based fusion ring is NOT supplied by any natural Brandt-internal
    operator on V_a. It is an EXTERNAL CONVENTION — chosen to satisfy
    fusion-ring non-negativity, not derived from a Brandt-internal source.

  CATEGORICAL REALIZATION REMAINS OPEN:
    The based fusion ring τ² = 1 + τ admits two categorical realizations:
      - Unitary Fibonacci: d_τ = +φ, central charge c = 14/5.
      - Non-unitary Lee-Yang: d_τ = -1/φ, central charge c = -22/5.
    The 2x2 operator τ = -B|V_a has BOTH eigenvalues {+φ, -1/φ} (since
    its char poly is x² - x - 1). The categorical choice picks one as d_τ;
    this choice requires F-symbols / associators, which the Brandt algebra
    does not determine. Out of reach of arithmetic alone.

  THE DEFENSIBLE §12.x SENTENCE (final, at the supported tier):

    "Orbit-a of B_2(167) is the golden Q(√5) Hecke eigenspace with T_2
    eigenvalues {-φ, 1/φ}. Of the two sign choices for a τ operator on V_a,
    only τ = -B|V_a gives a valid based fusion ring (structure constants
    {+1, +1}; the alternative τ = +B|V_a yields {+1, -1}, failing
    non-negativity). This sign flip is NOT supplied by the Atkin-Lehner
    involution w_167 (which acts as +I on V_a, receipt 226), so the
    fusion ring is canonical only up to an external sign convention,
    not Brandt-internally forced. The categorical realization
    (unitary Fibonacci d_τ = +φ vs non-unitary Lee-Yang d_τ = -1/φ)
    requires F-symbol data not determined by the Brandt algebra; both
    eigenvalues sit in τ's spectrum by construction."

  TIER:
    - Based fusion ring closure on orbit-a via sign flip (this receipt):
      THEOREM-GRADE.  Non-negativity of {1, 1} is the substantive content.
    - Sign flip as Brandt-internal (receipt 226 result): FALSE.
    - Categorical realization: OPEN, gated on F-symbols.
    - α_G postdiction (thesis §12.1.2 at 0.06%): UNAFFECTED.
""")
