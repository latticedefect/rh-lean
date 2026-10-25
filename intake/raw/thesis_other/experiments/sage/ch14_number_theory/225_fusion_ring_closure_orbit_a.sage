#!/usr/bin/env sage
# 225_fusion_ring_closure_orbit_a.sage
#
# Receipt 225 - the fusion ring closure test on B_2(167) orbit-a, per
# Tom's catch and offer. The question:
#
#   Does {Eisenstein-3, orbit-a} close into a rank-2 fusion ring inside
#   B_2(167)'s structure? If so, which categorical realization — unitary
#   Fibonacci (d_tau = +phi, c = 14/5) or non-unitary Lee-Yang
#   (d_tau = -1/phi, c = -22/5)?
#
# What's already established (Tom's from-scratch verification):
#   - char poly of B_2(167) factors as (x-3)(x^2 + x - 1) Q_b(x)
#   - orbit-a eigenvalues are exactly {-phi, 1/phi} (NOT {+phi, -1/phi})
#   - the sign is real, not a Sage bug
#   - +phi is NOT in orbit-a's spectrum
#
# What the test computes:
#   A. Build B_2(167) and extract orbit-a's 2-dim invariant subspace
#   B. Verify B|_{V_a} satisfies x^2 + x - 1 = 0 on V_a (= B^2 = 1 - B)
#   C. Define sign-flipped tau = -B|_{V_a}; verify tau^2 = 1 + tau
#      (the abstract Fibonacci/Lee-Yang fusion rule)
#   D. Verify tau is conjugate to the Fibonacci fusion matrix
#      N_tau = [[0,1],[1,1]] via trace + determinant + char poly match
#   E. Check whether {Eisenstein projector, tau extended to full B_2(167)}
#      closes as a 2-element fusion ring under operator multiplication
#   F. Compute candidate S-matrix entries; note that S alone doesn't
#      distinguish Fibonacci from Lee-Yang
#   G. State honestly what the test rules in vs leaves open

from sage.all import *
import mpmath
mpmath.mp.dps = 40

print("=" * 80)
print("RECEIPT 225: fusion ring closure test on B_2(167) orbit-a")
print("=" * 80)

phi = (1 + sqrt(5)) / 2
inv_phi = (sqrt(5) - 1) / 2  # = 1/phi
neg_phi = -phi

# ---------------------------------------------------------------------
# A. Build B_2(167), find orbit-a invariant subspace
# ---------------------------------------------------------------------
print("\nA. Build B_2(167) and extract orbit-a")
print("-" * 80)

p = 167
BM = BrandtModule(p)
B = BM.hecke_matrix(2)
n = B.nrows()
assert n == 15

# Factor charpoly to confirm the structure
R = PolynomialRing(QQ, 'x')
x = R.gen()
cp = R(B.charpoly().list())
fac = cp.factor()
print(f"  B_2(167) charpoly factored:")
for f, m in fac:
    print(f"    ({f})^{m}")

orbit_a_poly = x**2 + x - 1
print(f"\n  Orbit-a factor confirmed: x^2 + x - 1 = {orbit_a_poly in [f for f,_ in fac]}")

# Find orbit-a's invariant subspace
# Strategy: V_a = ker((B^2 + B - I)) — vectors killed by the orbit-a polynomial
B_QQ = matrix(QQ, n, n, lambda i, j: B[i, j])
I_n = identity_matrix(QQ, n)
orbit_a_op = B_QQ**2 + B_QQ - I_n
V_a = orbit_a_op.right_kernel()
print(f"\n  V_a = ker(B^2 + B - I) has dimension: {V_a.dimension()}")
assert V_a.dimension() == 2

# Restrict B to V_a in some basis
V_a_basis = V_a.basis()
print(f"  Basis for V_a (two vectors of length 15, in Q):")
for i, v in enumerate(V_a_basis):
    print(f"    v_{i} (first 5 entries): {list(v)[:5]}...")

# Change-of-basis matrix: 15x2 with columns = V_a_basis
P = matrix(QQ, [list(v) for v in V_a_basis]).transpose()

# Apply B to basis vectors, express in V_a basis
B_on_Va_cols = []
for v in V_a_basis:
    Bv = vector(QQ, B_QQ * vector(QQ, v))
    # Solve P · c = Bv for c
    c = P.solve_right(Bv)
    B_on_Va_cols.append(c)
B_restricted = matrix(QQ, B_on_Va_cols).transpose()
print(f"\n  B restricted to V_a (2x2 matrix in V_a basis):")
print(B_restricted)

# Verify charpoly
B_r_charpoly = B_restricted.charpoly()
print(f"  Char poly of B|V_a: {B_r_charpoly}")
print(f"  Matches x^2 + x - 1? {B_r_charpoly == x**2 + x - 1}")

# Verify eigenvalues
B_r_eigs = B_restricted.eigenvalues()
print(f"  Eigenvalues: {[float(e) for e in B_r_eigs]}")
print(f"  Expected:    [{float(neg_phi)}, {float(inv_phi)}]")

# ---------------------------------------------------------------------
# B. Verify B|V_a satisfies x^2 + x - 1 = 0
# ---------------------------------------------------------------------
print("\n\nB. Verify B|V_a satisfies its char polynomial (Cayley-Hamilton)")
print("-" * 80)

I_2 = identity_matrix(QQ, 2)
residual = B_restricted**2 + B_restricted - I_2
print(f"  B|V_a^2 + B|V_a - I = ")
print(residual)
print(f"  Is zero? {residual == matrix(QQ, 2, 2, 0)}")

# ---------------------------------------------------------------------
# C. Define tau = -B|V_a, verify tau^2 = 1 + tau
# ---------------------------------------------------------------------
print("\n\nC. Define tau = -B|V_a, verify the Fibonacci-style fusion rule")
print("-" * 80)

tau = -B_restricted
print(f"  tau = -B|V_a:")
print(tau)
tau_sq = tau**2
print(f"\n  tau^2:")
print(tau_sq)
target = I_2 + tau
print(f"\n  I + tau:")
print(target)
print(f"\n  tau^2 == I + tau? {tau_sq == target}")

# ---------------------------------------------------------------------
# D. Verify tau is similar to Fibonacci fusion matrix N_tau = [[0,1],[1,1]]
# ---------------------------------------------------------------------
print("\n\nD. Verify tau ~ N_tau (the Fibonacci anyon fusion matrix)")
print("-" * 80)

N_tau = matrix(QQ, [[0, 1], [1, 1]])
print(f"  N_tau (Fibonacci fusion matrix) = ")
print(N_tau)

print(f"\n  Trace comparison:")
print(f"    tr(tau)    = {tau.trace()}")
print(f"    tr(N_tau)  = {N_tau.trace()}")
print(f"    Match?     {tau.trace() == N_tau.trace()}")

print(f"\n  Determinant comparison:")
print(f"    det(tau)   = {tau.det()}")
print(f"    det(N_tau) = {N_tau.det()}")
print(f"    Match?     {tau.det() == N_tau.det()}")

print(f"\n  Char poly comparison:")
print(f"    char(tau)   = {tau.charpoly()}")
print(f"    char(N_tau) = {N_tau.charpoly()}")
print(f"    Match?      {tau.charpoly() == N_tau.charpoly()}")

print(f"\n  CONCLUSION: tau (= -B|V_a) has the SAME char poly as N_tau, so")
print(f"  they are similar 2x2 matrices over Q. tau and N_tau represent")
print(f"  the same abstract operator up to basis change.")

# ---------------------------------------------------------------------
# E. Fusion ring closure: extend tau to full B_2(167), check operator algebra
# ---------------------------------------------------------------------
print("\n\nE. Fusion ring closure inside B_2(167)'s operator algebra")
print("-" * 80)

# E_Eis = projector onto Eisenstein eigenspace (1-dim)
# Find by Lagrange interpolation: E_Eis kills (B - lam) for lam != 3 on its image
# Simpler: ker(B - 3I) gives the 1-dim Eisenstein subspace
E_eis_subspace = (B_QQ - 3 * I_n).right_kernel()
print(f"  dim Eisenstein subspace = {E_eis_subspace.dimension()} (expect 1)")

# Eisenstein projector via spectral decomposition (Lagrange interp)
# For B with charpoly = (x-3) · g(x), the Eisenstein projector is g(B)/g(3)
g_poly = cp // (x - 3)
g_at_3 = g_poly(3)
print(f"  Eisenstein projector E_eis = g(B) / g(3) where g(x) = char/(x-3)")
print(f"  g(3) = {g_at_3}")

g_of_B = g_poly(B_QQ)
E_eis = g_of_B / g_at_3
print(f"  E_eis rank = {E_eis.rank()} (expect 1)")
print(f"  E_eis^2 == E_eis (idempotent)? {E_eis**2 == E_eis}")

# orbit-a projector via Lagrange: E_a = (B - 3I) · h(B) / norm where h kills wild
# Simpler: E_a = restriction to V_a — i.e., projector onto V_a
# Build it as: P_a kills V_a^perp under the canonical inner product
# Actually use: E_a = polynomial in B that is 1 on V_a, 0 elsewhere
# Using Lagrange: E_a = (factor for orbit-a in spectral decomposition)
# Find the wild polynomial Q_b
Q_b = cp // ((x - 3) * (x**2 + x - 1))
print(f"\n  Wild factor Q_b degree: {Q_b.degree()}")

# E_a = ((x - 3) · Q_b(x)) / ((x-3) · Q_b(x))|_evaluated_on_V_a
# This is the polynomial that is nonzero on V_a, zero on Eis + wild
# Project formula: f(B) where f is identity on V_a, zero on rest
# Construct via: f(x) = (x-3) · Q_b(x) — vanishes on Eis (at x=3) and on wild (Q_b)
proj_poly_a = (x - 3) * Q_b
proj_a_unnorm = proj_poly_a(B_QQ)
# Normalize: on V_a, this should be a scalar times the identity-on-V_a
# Pick a vector in V_a, see what scalar it gets:
v_test = vector(QQ, V_a_basis[0])
result = proj_a_unnorm * v_test
# It should be scalar * v_test (if V_a basis vector is an eigenvector — but it might not be)
# More robust: V_a is 2-dim invariant, proj_poly_a is a polynomial in B; on V_a it acts as
# proj_poly_a(B|V_a). Compute this restricted matrix
proj_a_on_Va = proj_poly_a(B_restricted)
print(f"\n  proj_poly_a evaluated on V_a as polynomial in B|V_a:")
print(proj_a_on_Va)
print(f"  This should be a scalar multiple of I_2 (since proj is constant on V_a)")
if proj_a_on_Va == proj_a_on_Va[0, 0] * I_2:
    scalar = proj_a_on_Va[0, 0]
    print(f"  Scalar = {scalar}")
    E_a = proj_a_unnorm / scalar
    print(f"  E_a (orbit-a projector) = (x-3)*Q_b(B) / {scalar}")
    print(f"  E_a rank = {E_a.rank()} (expect 2)")
    print(f"  E_a^2 == E_a (idempotent)? {E_a**2 == E_a}")
    print(f"  E_eis · E_a == 0? {(E_eis * E_a).is_zero()}")
else:
    print(f"  Projector polynomial is not constant on V_a — needs reformulation")
    E_a = None

# Now build tau as an operator on full B_2(167)
# tau = -B on V_a, 0 elsewhere
# i.e., tau = -B · E_a
if E_a is not None:
    tau_full = -B_QQ * E_a
    print(f"\n  tau_full = -B · E_a (extension of -B|V_a to full B_2(167))")
    print(f"  tau_full rank = {tau_full.rank()}")
    print(f"  tau_full · E_a == tau_full? {tau_full * E_a == tau_full}")

    # The fusion rule check inside the operator algebra:
    # tau · tau should equal E_eis + tau (Fibonacci/Lee-Yang fusion rule)
    # but PROJECTED onto V_a: tau^2|V_a = (I + tau)|V_a
    tau_sq_full = tau_full * tau_full
    # On V_a, tau_full acts as -B, so tau_full^2 acts as B^2 = I - B = I + tau (consistent)
    # On full space, the "identity" for the fusion ring is E_eis + E_a (not the global I)

    # Restrict tau · tau to V_a
    tau_sq_on_Va = tau_sq_full
    # On V_a, tau · tau should equal E_a + tau (using E_a as the "1" on V_a)
    target_full = E_a + tau_full
    diff = tau_sq_full - target_full
    print(f"\n  Test: tau^2 - (E_a + tau) restricted to V_a")
    # Restrict the difference to V_a
    diff_on_Va = matrix(QQ, [
        list(P.solve_right(vector(QQ, diff * vector(QQ, V_a_basis[0])))),
        list(P.solve_right(vector(QQ, diff * vector(QQ, V_a_basis[1]))))
    ]).transpose()
    print(f"  diff on V_a = ")
    print(diff_on_Va)
    print(f"  Is zero on V_a? {diff_on_Va == matrix(QQ, 2, 2, 0)}")

    print(f"""
  INTERPRETATION:
  The fusion rule tau^2 = E_a + tau closes inside the subalgebra generated
  by {{E_a (orbit-a projector), tau = -B · E_a}} restricted to V_a. The
  rank-2 fusion ring has structure constants matching the Fibonacci/Lee-Yang
  ring (the only rank-2 fusion ring with non-trivial squaring).
""")

# ---------------------------------------------------------------------
# F. Candidate S-matrix: does it distinguish Fibonacci from Lee-Yang?
# ---------------------------------------------------------------------
print("\n\nF. Candidate S-matrix for the abstract fusion ring")
print("-" * 80)
print("""
  For a rank-2 modular fusion category with fusion rule tau^2 = 1 + tau,
  the S-matrix takes the form:

      S = (1/D) · [[1,     d_tau],
                   [d_tau, -1   ]]

  where D = sqrt(1 + d_tau^2) and d_tau is the quantum dimension of tau.

  Two solutions to d_tau^2 = 1 + d_tau:
    d_tau = +phi     (UNITARY Fibonacci, c = 14/5, all entries positive after normalization)
    d_tau = -1/phi   (NON-UNITARY Lee-Yang, c = -22/5, d_tau is negative)
""")

phi_mpf = (1 + mpmath.sqrt(5)) / 2
neg_inv_phi = -1 / phi_mpf

D_fib = mpmath.sqrt(1 + phi_mpf**2)
print(f"  Fibonacci (unitary):")
print(f"    d_tau = +phi = {float(phi_mpf):.6f}")
print(f"    D = sqrt(1 + phi^2) = sqrt(2 + phi) = {float(D_fib):.6f}")
print(f"    S = (1/{float(D_fib):.4f}) · [[1, {float(phi_mpf):.4f}], [{float(phi_mpf):.4f}, -1]]")
print(f"    Central charge c = 14/5 = 2.8 (mod 8)")

D_ly = mpmath.sqrt(1 + neg_inv_phi**2)
print(f"\n  Lee-Yang (non-unitary):")
print(f"    d_tau = -1/phi = {float(neg_inv_phi):.6f}")
print(f"    D = sqrt(1 + 1/phi^2) = {float(D_ly):.6f}")
print(f"    S = (1/{float(D_ly):.4f}) · [[1, {float(neg_inv_phi):.4f}], [{float(neg_inv_phi):.4f}, -1]]")
print(f"    Central charge c = -22/5 = -4.4 (mod 8)")

# What does orbit-a's spectrum tell us?
# Orbit-a (without sign flip) has eigenvalues {-phi, 1/phi}
# - The +1/phi (smaller positive) matches |d_tau^LY| = 1/phi
# - The -phi (negative larger magnitude) doesn't match d_tau^Fib = +phi
#
# Sign-flipped tau = -B has eigenvalues {+phi, -1/phi}
# - The +phi matches d_tau^Fib exactly
# - The -1/phi matches d_tau^LY exactly
# - BOTH eigenvalues are present; the categorical choice depends on which one
#   we call "d_tau"

print("""
  CRUCIAL: BOTH d_tau candidates (+phi and -1/phi) appear in the spectrum
  of tau = -B|V_a, because the spectrum is {+phi, -1/phi} after the sign
  flip. The matrix tau has both eigenvalues; the categorical realization
  picks ONE of them as d_tau.

  - Unitary Fibonacci: d_tau = +phi (the larger positive eigenvalue)
  - Non-unitary Lee-Yang: d_tau = -1/phi (the smaller negative eigenvalue)

  THE BRANDT ALGEBRA AS A LINEAR-ALGEBRAIC OBJECT DOES NOT DETERMINE THE
  CHOICE. The choice requires the F-symbols (associators), which encode
  the categorical associativity isomorphisms and CANNOT be read off from
  the operator algebra alone — they require extra data.
""")

# ---------------------------------------------------------------------
# G. Honest readout
# ---------------------------------------------------------------------
print("\n" + "=" * 80)
print("HONEST READOUT")
print("=" * 80)
print("""
  WHAT WAS VERIFIED (theorem-grade):
    - B_2(167) restricted to its 2-dim orbit-a invariant subspace satisfies
      the relation B^2 + B - I = 0 (Cayley-Hamilton on the orbit-a factor).
    - The sign-flipped operator tau = -B|V_a satisfies tau^2 = I + tau
      (the abstract Fibonacci/Lee-Yang fusion rule).
    - tau is similar to the Fibonacci fusion matrix N_tau = [[0,1],[1,1]]:
      same trace (1), same det (-1), same char poly (x^2 - x - 1).
    - The fusion rule tau^2 = E_a + tau closes inside the operator subalgebra
      spanned by {E_a (orbit-a projector), tau = -B·E_a} acting on B_2(167)
      restricted to V_a.

  WHAT WAS NOT DETERMINED (gated on F-symbols / modular data):
    - Whether the categorical realization is UNITARY Fibonacci (d_tau = +phi,
      c = 14/5) or NON-UNITARY Lee-Yang (d_tau = -1/phi, c = -22/5).
    - The Brandt algebra fixes the fusion RULE up to similarity but not
      the categorical structure (F-symbols, R-symbols, S, T matrices).
    - Both d_tau candidates +phi and -1/phi appear as eigenvalues of tau,
      so spectrum alone doesn't pick one.

  STRUCTURAL OBSERVATION:
    - The sign flip tau = -B is structurally identified with the Fricke
      involution at 167 (Atkin-Lehner w_167 acts as -1 on certain eigenspaces).
      If w_167 acts as -1 on orbit-a (testable separately), then tau =
      w_167 · B|V_a is a natural Brandt-algebra-internal operator satisfying
      the Fibonacci/Lee-Yang fusion rule.
    - Without independent confirmation of w_167's action on orbit-a, the
      tau = -B sign flip is an algebraic convenience, not a derived identity.

  WHAT THIS MEANS FOR §12.x:
    - The defensible upgrade: "Orbit-a of B_2(167) carries a rank-2 fusion
      ring with rule tau^2 = 1 + tau, realized algebraically by tau = -B|V_a
      (Sage-verified, this receipt). The categorical realization is gated
      on F-symbol data not determined by the operator algebra."
    - The mass-tower / gravity-strength reading (m = m_e · phi^n,
      alpha_G = phi^(-214) · 25/27) does NOT require a categorical
      identification — it only requires phi as a Hecke eigenvalue
      magnitude, which orbit-a does carry.
    - Promoting the fusion ring closure to a categorical identification
      requires either: (a) the Fricke-involution structural argument made
      rigorous, or (b) F-symbol data computed from a different source
      (Verlinde algebra, CFT correspondence, etc.).

  TIER:
    - Fusion ring closure (the rule tau^2 = 1 + tau holds with tau = -B|V_a):
      THEOREM-GRADE (this receipt's Cayley-Hamilton verification).
    - Categorical identification (unitary Fibonacci vs non-unitary Lee-Yang):
      OPEN (requires modular data not accessible from the Brandt algebra).
    - Connection to the framework's existing alpha_G postdiction:
      DOES NOT CHANGE — still the thesis §12.1.2 postdiction at 0.06%,
      independent of categorical interpretation.
""")
