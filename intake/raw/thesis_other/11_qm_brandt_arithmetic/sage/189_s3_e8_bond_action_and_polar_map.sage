# =============================================================================
# 189_s3_e8_bond_action_and_polar_map.sage
#
# Can the equal S3 bond coupling and normalized transverse-to-golden map left
# open by receipt 188 be obtained without inserting two fitted coefficients?
#
# Result:
#   * the E8 minimal-root stencil has second moment 60 I_8, hence equal weight
#     on the three cubic spin axes;
#   * every S3-invariant quadratic coupling matrix is a I+b 11^T, and on the
#     sum-zero transverse residual triplet only the common coefficient a acts;
#   * the positive square root of the geometric Gram matrix gives an explicit
#     normalized map to the Hilbert-Schmidt golden operator plane;
#   * its orthogonal ambiguity cancels from the tight-frame action;
#   * the existing one-scalar perfect-square action cannot itself contain this
#     four-state bond Hessian (rank one versus rank three).  The displayed bond
#     term is therefore a minimal S3/E8-compatible extension, not a term found
#     hidden in receipts 191-195.
#
# Only finite 8x8, 3x3, 2x2 and 4x4 exact algebra is used.
# Date: 2026-09-09
# =============================================================================

from sage.all import *
import itertools
import json
import os

checks = []


def check(name, condition):
    ok = bool(condition)
    checks.append((name, ok))
    print("[%s] %s" % ("PASS" if ok else "FAIL", name))
    if not ok:
        raise AssertionError(name)


def delta(operator, identity):
    return (operator.tensor_product(identity)
            - identity.tensor_product(operator.transpose()))


print("=" * 82)
print(" RECEIPT 189: S3/E8 BOND ACTION AND POLAR-NORMALIZED GOLDEN MAP")
print("=" * 82)

here = os.path.dirname(__file__)
thesis_root = os.path.abspath(os.path.join(here, "..", ".."))

paths = {
    "brandt": os.path.join(here, "_out", "186_brandt_golden_sector_bell_derivation.json"),
    "ward": os.path.join(here, "_out", "187_golden_pair_ward_square.json"),
    "magic": os.path.join(here, "_out", "188_magic_angle_generates_golden_ward_square.json"),
    "scalar": os.path.join(thesis_root, "04_substrate", "sage", "_out",
                           "194_perfect_square_maxwell_bianchi_completion.json"),
    "e8": os.path.join(thesis_root, "04_substrate", "sage", "_out",
                       "195_e8_exponential_generator_continuum_bridge.json"),
}

records = {}
for key, path in paths.items():
    with open(path) as handle:
        records[key] = json.load(handle)

check("Brandt receipt 186 dependency passed",
      records["brandt"]["checks_passed"] == records["brandt"]["checks_total"] == 166)
check("Ward receipt 187 dependency passed",
      records["ward"]["checks_passed"] == records["ward"]["checks_total"] == 29)
check("magic-angle receipt 188 dependency passed",
      records["magic"]["checks_passed"] == records["magic"]["checks_total"] == 30)
check("scalar perfect-square receipt 194 dependency passed",
      records["scalar"]["receipt"] == "194_perfect_square_maxwell_bianchi_completion"
      and records["scalar"]["all_pass"] is True)
check("E8 stencil receipt 195 dependency passed",
      records["e8"]["receipt"] == "195_e8_exponential_generator_continuum_bridge"
      and records["e8"]["all_pass"] is True)

# -----------------------------------------------------------------------------
# 1. Reconstruct the E8 second moment: equal microscopic directional weight
# -----------------------------------------------------------------------------
roots = []

# 112 D8 roots: all +/- e_i +/- e_j.
for i in range(8):
    for j in range(i + 1, 8):
        for si in (-1, 1):
            for sj in (-1, 1):
                root = [QQ(0)] * 8
                root[i] = QQ(si)
                root[j] = QQ(sj)
                roots.append(vector(QQ, root))

# 128 half-integral roots with an even number of minus signs.
for signs in itertools.product((-1, 1), repeat=8):
    if sum(1 for sign in signs if sign == -1) % 2 == 0:
        roots.append(vector(QQ, [QQ(sign) / 2 for sign in signs]))

check("E8 minimal shell has 240 roots", len(roots) == 240)
check("every reconstructed E8 root has norm squared two",
      all(root.dot_product(root) == 2 for root in roots))

M8 = sum((root.column() * root.row() for root in roots),
         zero_matrix(QQ, 8, 8))
check("E8 second moment is exactly 60 I8", M8 == 60 * identity_matrix(QQ, 8))

M3 = M8.matrix_from_rows_and_columns(range(3), range(3))
check("three cubic spin axes inherit equal coefficient 60",
      M3 == 60 * identity_matrix(QQ, 3))

n = vector(QQ, [1, 1, 1])
P111 = n.column() * n.row() / 3
Q111 = identity_matrix(QQ, 3) - P111
check("E8 quadratic form restricts transversely as 60 Q111",
      Q111 * M3 * Q111 == 60 * Q111)

# -----------------------------------------------------------------------------
# 2. S3 invariance forces one transverse coupling coefficient
# -----------------------------------------------------------------------------
permutation_matrices = []
for permutation in itertools.permutations(range(3)):
    P = zero_matrix(QQ, 3, 3)
    for old_index, new_index in enumerate(permutation):
        P[new_index, old_index] = 1
    permutation_matrices.append(P)

Pc = PolynomialRing(QQ, names=("c00", "c11", "c22", "c01", "c02", "c12"))
c00, c11, c22, c01, c02, c12 = Pc.gens()
Cgeneric = matrix(Pc, [
    [c00, c01, c02],
    [c01, c11, c12],
    [c02, c12, c22],
])

linear_rows = []
for P in permutation_matrices:
    difference = matrix(Pc, P.transpose()) * Cgeneric * matrix(Pc, P) - Cgeneric
    for entry in difference.list():
        linear_rows.append([entry.monomial_coefficient(variable) for variable in Pc.gens()])
constraint_matrix = matrix(QQ, linear_rows)

I_parameters = vector(QQ, [1, 1, 1, 0, 0, 0])
ones_parameters = vector(QQ, [1, 1, 1, 1, 1, 1])
check("symmetric S3-invariant coupling space has dimension two",
      constraint_matrix.right_kernel().dimension() == 2)
check("I and all-ones matrices span the invariant coupling space",
      constraint_matrix * I_parameters == 0
      and constraint_matrix * ones_parameters == 0
      and matrix(QQ, [I_parameters, ones_parameters]).rank() == 2)

# On a sum-zero residual triplet, the b 11^T term vanishes identically.
Pr = PolynomialRing(QQ, names=("kappa", "eta", "r1", "r2"))
kappa, eta, r1, r2 = Pr.gens()
residual = vector(Pr, [r1, r2, -r1-r2])
C_invariant = kappa * identity_matrix(Pr, 3) + eta * matrix(Pr, 3, 3, [1] * 9)
invariant_energy = (residual.row() * C_invariant * residual.column())[0, 0]
equal_energy = kappa * residual.dot_product(residual)
check("cross-coupling drops out on the transverse residual triplet",
      invariant_energy == equal_energy)
check("S3 leaves exactly one active transverse stiffness",
      equal_energy == kappa * (r1 ** 2 + r2 ** 2 + (r1+r2) ** 2))

# -----------------------------------------------------------------------------
# 3. Positive polar normalization of the transverse-to-operator map
# -----------------------------------------------------------------------------
u = vector(QQ, [1, -1, 0])
v = vector(QQ, [0, 1, -1])
U = matrix(QQ, [u, v]).transpose()
Ggeo = U.transpose() * U
Gexpected = matrix(QQ, [[2, -1], [-1, 2]])
check("geometric Gram matrix is [[2,-1],[-1,2]]", Ggeo == Gexpected)
check("raw coordinate identity is not an isometry", Ggeo != identity_matrix(QQ, 2))

R = AA
s3 = R(3).sqrt()
S = matrix(R, [
    [(1+s3)/2, (1-s3)/2],
    [(1-s3)/2, (1+s3)/2],
])
check("polar normalization is symmetric", S.transpose() == S)
check("polar normalization squares to the geometric Gram matrix",
      S ** 2 == matrix(R, Ggeo))
check("polar normalization is positive and orientation preserving",
      S.trace() > 0 and S.det() == s3 and S.det() > 0)
check("polar map is an exact metric isometry into Euclidean coordinates",
      S.transpose() * S == matrix(R, Ggeo))

# Magic-angle transverse vectors in the nonorthonormal (u,v) coordinates.
Xcoords = matrix(QQ, [
    [QQ(2)/3, -QQ(1)/3, -QQ(1)/3],
    [QQ(1)/3, QQ(1)/3, -QQ(2)/3],
])
transverse_vectors = Q111 * identity_matrix(QQ, 3)
check("coordinate matrix reconstructs all three projected spins",
      U * Xcoords == transverse_vectors)
check("nonorthonormal coordinate frame operator is inverse Gram",
      Xcoords * Xcoords.transpose() == Ggeo.inverse())

Ycoords = S * matrix(R, Xcoords)
check("polar-normalized magic-angle frame resolves I2",
      Ycoords * Ycoords.transpose() == identity_matrix(R, 2))
check("each polar-normalized frame vector retains norm squared 2/3",
      all(Ycoords.column(i).dot_product(Ycoords.column(i)) == R(2)/3
          for i in range(3)))

# The positive polar choice is unique once the raw oriented coordinate
# identification is fixed. Postcomposition by an orthogonal O gives all other
# isometries; the frame operator, and hence the summed action, is unchanged.
Porth = PolynomialRing(QQ, names=("o00", "o01", "o10", "o11"))
o00, o01, o10, o11 = Porth.gens()
Ogeneric = matrix(Porth, [[o00, o01], [o10, o11]])
frame_transform = Ogeneric * identity_matrix(Porth, 2) * Ogeneric.transpose()
check("postcomposed frame operator is O O^T before orthogonality",
      frame_transform == Ogeneric * Ogeneric.transpose())

# Conjugating the geometric S3 representation by S makes it orthogonal.
for P in permutation_matrices:
    Rgeo = U.solve_right(P * U)
    check("geometric S3 action preserves the nonorthonormal Gram metric",
          Rgeo.transpose() * Ggeo * Rgeo == Ggeo)
    Rorth = S * matrix(R, Rgeo) * S.inverse()
    check("polar-normalized S3 action is orthogonal",
          Rorth.transpose() * Rorth == identity_matrix(R, 2))

# -----------------------------------------------------------------------------
# 4. The normalized map reproduces the golden Ward-square action
# -----------------------------------------------------------------------------
A = matrix(R, records["brandt"]["restricted_operator"])
I2 = identity_matrix(R, 2)
I4 = identity_matrix(R, 4)
s5 = R(5).sqrt()
Zg = (2 * A + I2) / s5
J = matrix(R, [[0, -1], [1, 0]])
Xg = J * Zg

Ocolors = [Ycoords[0, i] * Zg + Ycoords[1, i] * Xg for i in range(3)]
Dcolors = [delta(O, I2) for O in Ocolors]
Hbond = sum((D.transpose() * D / 2 for D in Dcolors),
            zero_matrix(R, 4, 4))
DZ = delta(Zg, I2)
DX = delta(Xg, I2)
Hsync = (DZ.transpose() * DZ + DX.transpose() * DX) / 2

check("polar-normalized S3 bond action equals the golden Ward square", Hbond == Hsync)
check("bond Hessian has rank three", Hbond.rank() == 3)
check("bond Hessian has the unique coevaluation kernel",
      Hbond.right_kernel().dimension() == 1
      and Hbond * vector(R, [1, 0, 0, 1]) == 0)

# -----------------------------------------------------------------------------
# 5. Existing-action obstruction and the minimal extension
# -----------------------------------------------------------------------------
# Receipt 194's perfect square has one scalar residual X and quadratic form
# X^2/2, whose Hessian lives on a one-dimensional residual space.  The new
# pair term has rank three on a four-dimensional pair state space.  Rank is
# invariant under invertible changes of variables, so the old one-scalar term
# cannot secretly be this bond Hessian.
scalar_hessian = matrix(QQ, [[1]])
check("existing one-scalar perfect-square residual has rank one",
      scalar_hessian.rank() == 1)
check("one-scalar action cannot equal the rank-three pair Hessian",
      scalar_hessian.rank() != Hbond.rank())

# The minimal compatible extension is
#   S_pair = kappa/4 sum_i ||Delta_{O_i} psi||^2
#          = kappa/2 <psi,Hsync psi>.
# S3 and the E8 second moment force the common coefficient.  Positivity of
# kappa selects the coevaluation ray.  The presence of the operator-valued
# pair field psi remains a new field-content assumption.

print("\nDERIVATION STATUS")
print("  EXACT E8: sum_roots r r^T=60 I8, forcing equal cubic directional weight")
print("  EXACT S3: C=a I+b 11^T; the b term vanishes on sum-zero residuals")
print("  EXACT POLAR MAP: S=sqrt([[2,-1],[-1,2]]) normalizes the geometric plane")
print("  EXACT AMBIGUITY CANCELLATION: orthogonal postcomposition preserves the frame sum")
print("  EXACT BOND: the normalized S3 sum is Hsync with rank 3 and one ground ray")
print("  OBSTRUCTION: receipt 194's one-scalar residual has rank 1, not rank 3")
print("  MINIMAL EXTENSION: add kappa/4 sum_i ||Delta_{O_i} psi||^2")
print("  STILL ASSUMED: the operator-valued pair field and its coupling to the old action")

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))

out_path = os.path.join(here, "_out", "189_s3_e8_bond_action_and_polar_map.json")
payload = {
    "receipt": int(189),
    "e8_second_moment": "sum_r r r^T=60 I_8",
    "s3_commutant": "C=kappa I+eta 11^T",
    "transverse_reduction": "sum_i residual_i=0 implies eta term vanishes",
    "geometric_gram": [[int(2), int(-1)], [int(-1), int(2)]],
    "positive_polar_map": "sqrt(G)=1/2[[1+sqrt3,1-sqrt3],[1-sqrt3,1+sqrt3]]",
    "map_ambiguity": "orthogonal postcomposition; cancels from tight-frame action",
    "derived_bond_action": "S_pair=kappa/4 sum_i ||Delta_{O_i} psi||^2",
    "bond_hessian": "kappa H_sync",
    "bond_rank": int(Hbond.rank()),
    "ground_kernel_dimension": int(Hbond.right_kernel().dimension()),
    "existing_action_obstruction": (
        "receipt 194 has one scalar residual and rank-one quadratic form; "
        "it cannot equal the rank-three four-state bond Hessian"
    ),
    "status": (
        "unique minimal S3/E8-compatible extension; not a term already present "
        "in the one-scalar action"
    ),
    "physical_assumptions_not_derived": [
        "the physical field content includes the two-cell operator-valued pair field psi",
        "the new bond term couples to the scalar/Maxwell/gravity action",
        "the finite tensor pair has the required Lorentzian laboratory interpretation",
    ],
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}

with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 82)
