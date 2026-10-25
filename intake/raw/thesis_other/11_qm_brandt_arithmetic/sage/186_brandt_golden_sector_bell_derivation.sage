# =============================================================================
# 186_brandt_golden_sector_bell_derivation.sage
#
# Does the actual B_2(167) operator supply the local qubit/Bell algebra that
# receipts 184-185 previously placed beside it?
#
# Construction:
#   G = ker(B^2+B-I), the canonical two-dimensional golden invariant sector.
#   A = B|_G has A^2+A-I=0.
#   Z_g = (2A+I)/sqrt(5) is therefore a symmetric involution.
#   The oriented Brandt metric on G supplies J=[[0,-1],[1,0]].
#   X_g = J Z_g is a second symmetric involution, anticommutes with Z_g,
#   and implements the Galois swap A -> -I-A.
#   Hence {I,Z_g,X_g,J} spans M_2 and G_C is an exact arithmetic qubit.
#
# For two copies, the metric coevaluation vector
#   Omega = (f0 tensor f0 + f1 tensor f1)/sqrt(2)
# is basis-independent under simultaneous orthogonal basis change.  The
# arithmetic axes Z_g,X_g and their +/-45-degree bisectors then give the
# exact Bell correlators and S_CHSH=2sqrt(2).
#
# What remains assumed: physical composition uses G_C tensor G_C; the arithmetic
# pair-Casimir interaction is physically realized; the orientation sign is
# chosen; and the Gleason/projector hypotheses of receipt 185 govern weights.
#
# Date: 2026-09-08
# =============================================================================

from sage.all import *
import json
import os

checks = []


def check(name, condition):
    ok = bool(condition)
    checks.append((name, ok))
    print("[%s] %s" % ("PASS" if ok else "FAIL", name))
    if not ok:
        raise AssertionError(name)


def inner(v, w):
    return sum(v[i].conjugate() * w[i] for i in range(len(v)))


def expect(v, operator):
    return inner(v, operator * v)


def projector(v):
    n = len(v)
    return matrix(v.base_ring(), n, n,
                  lambda i, j: v[i] * v[j].conjugate())


print("=" * 82)
print(" RECEIPT 186: THE GOLDEN SECTOR OF B_2(167) GENERATES THE BELL ALGEBRA")
print("=" * 82)

# -----------------------------------------------------------------------------
# 1. Extract the canonical golden invariant sector from the actual operator
# -----------------------------------------------------------------------------
B = BrandtModule(167).hecke_matrix(2)
N = B.nrows()
I15 = identity_matrix(QQ, N)
golden_polynomial = B ** 2 + B - I15
Gker = golden_polynomial.right_kernel()

print("\n1. ACTUAL GOLDEN SECTOR G = ker(B^2+B-I)")
check("B_2(167) has dimension fifteen", N == 15)
check("golden kernel has dimension two", Gker.dimension() == 2)

# Sage's RREF kernel basis in the fixed Brandt vertex ordering.
R = matrix(QQ, Gker.basis()).transpose()
R_expected = zero_matrix(QQ, 15, 2)
R_expected[4, 0] = 1
R_expected[6, 0] = -1
R_expected[7, 1] = 1
R_expected[8, 1] = -1
check("RREF basis is the two antisymmetric channel pairs", R == R_expected)
check("both basis columns lie in the golden kernel", golden_polynomial * R == 0)

# In this sparse RREF basis, coordinates are read from pivot rows 4 and 7.
BR = B * R
A_Q = matrix(QQ, [[BR[4, j] for j in range(2)],
                  [BR[7, j] for j in range(2)]])
A_expected = matrix(QQ, [[0, -1], [-1, -1]])
check("restricted Brandt operator is exact A=[[0,-1],[-1,-1]]", A_Q == A_expected)
check("restriction intertwines B R = R A", B * R == R * A_Q)
check("restricted operator obeys A^2+A-I=0",
      A_Q ** 2 + A_Q - identity_matrix(QQ, 2) == 0)
check("restricted characteristic polynomial is x^2+x-1",
      A_Q.charpoly() == polygen(QQ, 'x') ** 2 + polygen(QQ, 'x') - 1)

# The Brandt weighted-adjoint metric restricts to 2I on G.
brandt_weights = vector(QQ, list(BrandtModule(167).monodromy_weights()))
D = diagonal_matrix(QQ, brandt_weights)
metric_G = R.transpose() * D.inverse() * R
check("golden RREF basis is orthogonal with Gram matrix 2I",
      metric_G == 2 * identity_matrix(QQ, 2))
check("A is self-adjoint in the restricted Brandt metric",
      A_Q.transpose() * metric_G == metric_G * A_Q)

# -----------------------------------------------------------------------------
# 2. Exact biquadratic coefficient field Q(sqrt(2),sqrt(5))
# -----------------------------------------------------------------------------
Rt = PolynomialRing(QQ, 't')
t = Rt.gen()
# a=sqrt(2)+sqrt(5), with minimal polynomial a^4-14a^2+9.
K = NumberField(t ** 4 - 14 * t ** 2 + 9, 'a', embedding=3.65)
a_gen = K.gen()
s5 = (a_gen + 3 / a_gen) / 2
s2 = (a_gen - 3 / a_gen) / 2

print("\n2. ARITHMETIC PAULI PAIR FROM A AND THE ORIENTED METRIC")
check("constructed sqrt(5) is exact", s5 ** 2 == 5)
check("constructed sqrt(2) is exact", s2 ** 2 == 2)
check("chosen embeddings of sqrt(5),sqrt(2) are positive",
      s5 > 0 and s2 > 0)

# Embed the normalized golden basis and its two-copy tensor back into the
# actual 15-state Brandt module and its 225-state composite.
B_K = matrix(K, B)
R_K = matrix(K, R)
Dinv_K = matrix(K, D.inverse())
F = R_K / s2
check("normalized golden embedding is isometric in the Brandt metric",
      F.transpose() * Dinv_K * F == identity_matrix(K, 2))

R_tensor = R_K.tensor_product(R_K)
check("two-copy golden embedding has rank four", R_tensor.rank() == 4)
check("first-factor Brandt action restricts to A tensor I",
      B_K.tensor_product(identity_matrix(K, 15)) * R_tensor
      == R_tensor * matrix(K, A_Q).tensor_product(identity_matrix(K, 2)))
check("second-factor Brandt action restricts to I tensor A",
      identity_matrix(K, 15).tensor_product(B_K) * R_tensor
      == R_tensor * identity_matrix(K, 2).tensor_product(matrix(K, A_Q)))

A = matrix(K, A_Q)
I2 = identity_matrix(K, 2)
Zg = (2 * A + I2) / s5
J = matrix(K, [[0, -1], [1, 0]])
Xg = J * Zg

check("centered golden operator Z_g is symmetric", Zg.transpose() == Zg)
check("centered golden operator Z_g squares to identity", Zg ** 2 == I2)
check("orientation J is orthogonal", J.transpose() * J == I2)
check("orientation J squares to -identity", J ** 2 == -I2)
check("derived X_g is symmetric", Xg.transpose() == Xg)
check("derived X_g squares to identity", Xg ** 2 == I2)
check("golden axes anticommute", Zg * Xg + Xg * Zg == 0)
check("both golden axes are traceless", Zg.trace() == 0 and Xg.trace() == 0)
check("X_g implements the Galois swap A -> -I-A", Xg * A * Xg == -I2 - A)
check("oriented product recovers J", Xg * Zg == J)
check("reverse product is -J", Zg * Xg == -J)

# {I,Z,X,J} is the full two-by-two matrix algebra.
algebra_vectors = [matrix(K, M).list() for M in [I2, Zg, Xg, J]]
algebra_rank = matrix(K, algebra_vectors).rank()
check("I,Z_g,X_g,J span the full M_2 algebra", algebra_rank == 4)

# The Hilbert-Schmidt metric makes Z and X orthonormal axes.
check("Z_g has unit Hilbert-Schmidt norm", (Zg.transpose() * Zg).trace() / 2 == 1)
check("X_g has unit Hilbert-Schmidt norm", (Xg.transpose() * Xg).trace() / 2 == 1)
check("Z_g and X_g are Hilbert-Schmidt orthogonal",
      (Zg.transpose() * Xg).trace() / 2 == 0)

# -----------------------------------------------------------------------------
# 3. The metric coevaluation state in G tensor G
# -----------------------------------------------------------------------------
print("\n3. CANONICAL METRIC COEVALUATION STATE IN G TENSOR G")
Omega = vector(K, [1 / s2, 0, 0, 1 / s2])
rho = projector(Omega)

check("coevaluation/Bell vector is normalized", inner(Omega, Omega) == 1)
check("coevaluation density is pure", rho ** 2 == rho and rho.trace() == 1)

rho_A = matrix(K, 2, 2,
               lambda i, j: sum(rho[2 * i + k, 2 * j + k] for k in range(2)))
rho_B = matrix(K, 2, 2,
               lambda i, j: sum(rho[2 * k + i, 2 * k + j] for k in range(2)))
check("first golden factor is maximally mixed", rho_A == I2 / 2)
check("second golden factor is maximally mixed", rho_B == I2 / 2)

# The coevaluation state is selected algebraically by the isotropic pair
# coupling built from the complete real arithmetic basis {Z_g,X_g,J}.
I4 = identity_matrix(K, 4)
Casimir_pair = (Zg.tensor_product(Zg)
                + Xg.tensor_product(Xg)
                + J.tensor_product(J))
rho_from_pair = (I4 + Casimir_pair) / 4
H_pair = -Casimir_pair
check("pair Casimir reconstructs the coevaluation projector",
      rho_from_pair == rho)
check("pair-Casimir projector has rank one", rho_from_pair.rank() == 1)
check("pair-Casimir projector is idempotent", rho_from_pair ** 2 == rho_from_pair)
check("pair-Casimir projector has trace one", rho_from_pair.trace() == 1)
check("Omega is the -3 eigenstate of the canonical pair Hamiltonian",
      H_pair * Omega == -3 * Omega)
pair_charpoly = H_pair.charpoly()
pair_variable = pair_charpoly.parent().gen()
check("pair Hamiltonian has one ground eigenvalue -3 and three excited eigenvalues +1",
      pair_charpoly == (pair_variable + 3) * (pair_variable - 1) ** 3)

F_tensor = F.tensor_product(F)
Omega_ambient = F_tensor * Omega
metric_tensor = Dinv_K.tensor_product(Dinv_K)
check("coevaluation state embeds into the actual 225-state two-copy module",
      len(Omega_ambient) == 225)
check("ambient coevaluation state has eight nonzero Brandt-pair coordinates",
      sum(1 for value in Omega_ambient if value != 0) == 8)
check("ambient coevaluation state is normalized in the product Brandt metric",
      (Omega_ambient.column().transpose() * metric_tensor * Omega_ambient.column())[0, 0] == 1)

# Basis independence under simultaneous real orthogonal changes.  Zg and Xg
# themselves are symmetric orthogonal matrices, so they provide exact tests.
for label, O in {"Z_g": Zg, "X_g": Xg, "J": J}.items():
    check("%s is an orthogonal basis change" % label, O.transpose() * O == I2)
    check("Omega is invariant under %s tensor %s" % (label, label),
          O.tensor_product(O) * Omega == Omega)

# The coevaluation trace identity makes the Bell correlations basis-free:
# <Omega|C tensor D|Omega> = (1/2) Tr(C^T D).
test_operators = {"I": I2, "Z": Zg, "X": Xg, "J": J, "A": A}
for c_label, C in test_operators.items():
    for d_label, DD in test_operators.items():
        check("coevaluation trace identity %s,%s" % (c_label, d_label),
              expect(Omega, C.tensor_product(DD)) == (C.transpose() * DD).trace() / 2)

# -----------------------------------------------------------------------------
# 4. CHSH axes and probabilities derived from the golden Pauli pair
# -----------------------------------------------------------------------------
print("\n4. GOLDEN-SECTOR CHSH EXPERIMENT")
Alice = {0: Zg, 1: Xg}
Bob = {0: (Zg + Xg) / s2, 1: (Zg - Xg) / s2}

for x in [0, 1]:
    check("Alice arithmetic observable %d squares to identity" % x,
          Alice[x] ** 2 == I2)
for y in [0, 1]:
    check("Bob arithmetic bisector %d squares to identity" % y,
          Bob[y] ** 2 == I2)

E = {(x, y): expect(Omega, Alice[x].tensor_product(Bob[y]))
     for x in [0, 1] for y in [0, 1]}
check("arithmetic E00=E01=E10=1/sqrt(2)",
      E[0, 0] == 1 / s2 and E[0, 1] == 1 / s2 and E[1, 0] == 1 / s2)
check("arithmetic E11=-1/sqrt(2)", E[1, 1] == -1 / s2)

S = E[0, 0] + E[0, 1] + E[1, 0] - E[1, 1]
check("arithmetic CHSH value is exactly 2*sqrt(2)", S == 2 * s2)

# Bell operator has Omega as its maximal-eigenvalue eigenstate.
CHSH_operator = (Alice[0].tensor_product(Bob[0])
                 + Alice[0].tensor_product(Bob[1])
                 + Alice[1].tensor_product(Bob[0])
                 - Alice[1].tensor_product(Bob[1]))
check("Omega is an exact 2*sqrt(2) eigenvector of the Bell operator",
      CHSH_operator * Omega == 2 * s2 * Omega)
check("Bell operator square has expected action on Omega",
      CHSH_operator ** 2 * Omega == 8 * Omega)

outcomes = [-1, 1]
joint = {}
for x in [0, 1]:
    for y in [0, 1]:
        Psum = zero_matrix(K, 4)
        psum = K(0)
        for aa in outcomes:
            PA = (I2 + aa * Alice[x]) / 2
            for bb in outcomes:
                PB = (I2 + bb * Bob[y]) / 2
                Pab = PA.tensor_product(PB)
                p = expect(Omega, Pab)
                joint[aa, bb, x, y] = p
                Psum += Pab
                psum += p
                check("arithmetic terminal projector is rank one", Pab.rank() == 1)
                check("arithmetic terminal weight is a closed projected path",
                      p == inner(Pab * Omega, Pab * Omega))
                check("arithmetic terminal weight has Born closed form",
                      p == (1 + aa * bb * E[x, y]) / 4)
                check("arithmetic terminal weight is nonnegative", p >= 0)
        check("arithmetic terminal projectors resolve identity x=%d y=%d" % (x, y),
              Psum == identity_matrix(K, 4))
        check("arithmetic terminal weights normalize x=%d y=%d" % (x, y), psum == 1)

for x in [0, 1]:
    for aa in outcomes:
        check("arithmetic Alice marginal is 1/2 x=%d a=%+d" % (x, aa),
              all(sum(joint[aa, bb, x, y] for bb in outcomes) == K(1) / 2
                  for y in [0, 1]))
for y in [0, 1]:
    for bb in outcomes:
        check("arithmetic Bob marginal is 1/2 y=%d b=%+d" % (y, bb),
              all(sum(joint[aa, bb, x, y] for aa in outcomes) == K(1) / 2
                  for x in [0, 1]))

# -----------------------------------------------------------------------------
# 5. Boundary audit
# -----------------------------------------------------------------------------
print("\nDERIVATION STATUS")
print("  EXACT FROM B_2(167): G=ker(B^2+B-I), dim G=2, metric_G=2I")
print("  EXACT FROM A+ORIENTATION: arithmetic Pauli pair Z_g,X_g and Galois swap")
print("  EXACT FROM THE METRIC: coevaluation Omega in G tensor G is maximally entangled")
print("  EXACT: Omega is the unique ground state of the arithmetic pair Casimir")
print("  EXACT: golden axes and bisectors give S_CHSH=2*sqrt(2) and Born table")
print("  ASSUMED: physical composition is the complexified tensor product G_C tensor G_C")
print("  ASSUMED: the arithmetic pair-Casimir interaction is physically realized")
print("  ASSUMED: a choice of orientation sign on G (CHSH value is sign-invariant)")
print("  ASSUMED: receipt 185's projector-measure hypotheses govern observations")

# -----------------------------------------------------------------------------
# 6. Machine-readable output
# -----------------------------------------------------------------------------
out_dir = os.path.join(os.path.dirname(__file__), "_out")
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "186_brandt_golden_sector_bell_derivation.json")

payload = {
    "receipt": int(186),
    "brandt_level": int(167),
    "golden_kernel_dimension": int(Gker.dimension()),
    "golden_basis_support_zero_based": [[int(4), int(6)], [int(7), int(8)]],
    "restricted_operator": [[int(A_Q[i, j]) for j in range(2)] for i in range(2)],
    "restricted_metric": [[int(metric_G[i, j]) for j in range(2)] for i in range(2)],
    "golden_polynomial": "A^2+A-I=0",
    "arithmetic_pauli_relations": ["Z_g^2=I", "X_g^2=I", "{Z_g,X_g}=0"],
    "galois_swap": "X_g A X_g = -I-A",
    "composite_space": "G_C tensor G_C",
    "canonical_state": "metric coevaluation Omega=(f0 tensor f0+f1 tensor f1)/sqrt(2)",
    "pair_hamiltonian": "H_pair=-(Z_g tensor Z_g+X_g tensor X_g+J tensor J)",
    "pair_spectrum": [int(-3), int(1), int(1), int(1)],
    "CHSH": "2*sqrt(2)",
    "marginals": "1/2 exactly",
    "assumptions_not_derived": [
        "physical composition is G_C tensor G_C",
        "the arithmetic pair-Casimir interaction is physically realized",
        "orientation sign on G is physically fixed",
        "Gleason/projector measure hypotheses from receipt 185 govern observations",
    ],
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))
payload["checks_passed"] = int(sum(1 for _, ok in checks if ok))
payload["checks_total"] = int(len(checks))
with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 82)
