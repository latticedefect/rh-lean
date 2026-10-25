# =============================================================================
# 188_magic_angle_generates_golden_ward_square.sage
#
# Does the exact cubic magic-angle geometry generate both mismatch channels in
# receipt 187's golden Ward square?
#
# Dependency boundary:
#   - substrate receipt 198: the [111]-transverse face plane maps to the actual
#     golden Brandt sector and its oriented normal is [111];
#   - QM receipts 186-187: that sector supplies Z_g,X_g and the Ward square.
#
# This receipt performs only 3x3, 2x2 and 4x4 exact algebra.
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


def delta(operator, identity):
    return (operator.tensor_product(identity)
            - identity.tensor_product(operator.transpose()))


def hs_inner(left, right):
    return (left.transpose() * right).trace() / 2


print("=" * 82)
print(" RECEIPT 188: THE MAGIC ANGLE GENERATES THE TWO-CHANNEL GOLDEN WARD SQUARE")
print("=" * 82)

here = os.path.dirname(__file__)
root = os.path.abspath(os.path.join(here, "..", ".."))
alignment_path = os.path.join(root, "04_substrate", "sage", "_out",
                              "198_golden_chiral_111_bulk_alignment.json")
brandt_path = os.path.join(here, "_out", "186_brandt_golden_sector_bell_derivation.json")
ward_path = os.path.join(here, "_out", "187_golden_pair_ward_square.json")

with open(alignment_path) as handle:
    alignment = json.load(handle)
with open(brandt_path) as handle:
    brandt = json.load(handle)
with open(ward_path) as handle:
    ward = json.load(handle)

check("substrate dependency is receipt 198 and passed",
      alignment["receipt"] == "198_golden_chiral_111_bulk_alignment"
      and alignment["all_pass"] is True)
check("receipt 198 selected x-y,y-z as the transverse plane",
      alignment["exact_geometry"]["selected_plane"] == ["x-y", "y-z"])
check("receipt 198 obtained [111] as the oriented normal",
      alignment["exact_geometry"]["oriented_normal"] == ["1", "1", "1"])
check("Brandt dependency 186 completed exactly",
      brandt["receipt"] == 186 and brandt["checks_passed"] == brandt["checks_total"] == 166)
check("Ward-square dependency 187 completed exactly",
      ward["receipt"] == 187 and ward["checks_passed"] == ward["checks_total"] == 29)

# -----------------------------------------------------------------------------
# 1. Exact magic-angle decomposition of the three cubic spin axes
# -----------------------------------------------------------------------------
I3 = identity_matrix(QQ, 3)
n = vector(QQ, [1, 1, 1])
P111 = n.column() * n.row() / 3
Q111 = I3 - P111
spin_axes = [I3.column(i) for i in range(3)]
longitudinal = [P111 * e for e in spin_axes]
transverse = [Q111 * e for e in spin_axes]

check("P111 is the exact [111] rank-one projector",
      P111 ** 2 == P111 and P111.rank() == 1)
check("Q111 is the exact transverse rank-two projector",
      Q111 ** 2 == Q111 and Q111.rank() == 2 and P111 * Q111 == 0)
check("each spin has magic-angle longitudinal norm squared 1/3",
      all(v.dot_product(v) == QQ(1) / 3 for v in longitudinal))
check("each spin has transverse norm squared 2/3",
      all(v.dot_product(v) == QQ(2) / 3 for v in transverse))
check("magic-angle fractions are complementary",
      all(longitudinal[i].dot_product(longitudinal[i])
          + transverse[i].dot_product(transverse[i]) == 1 for i in range(3)))
check("transverse spin projections sum to zero",
      sum(transverse, zero_vector(QQ, 3)) == zero_vector(QQ, 3))
check("distinct transverse projections have inner product -1/3",
      all(transverse[i].dot_product(transverse[j]) == -QQ(1) / 3
          for i in range(3) for j in range(i + 1, 3)))
check("transverse projections are separated by 120 degrees",
      all(transverse[i].dot_product(transverse[j]) ** 2
          == QQ(1) / 4
          * transverse[i].dot_product(transverse[i])
          * transverse[j].dot_product(transverse[j])
          for i in range(3) for j in range(i + 1, 3)))

frame3 = sum((v.column() * v.row() for v in transverse),
             zero_matrix(QQ, 3, 3))
check("three magic-angle transverse vectors form a tight frame",
      frame3 == Q111)

# -----------------------------------------------------------------------------
# 2. Orthonormal coordinates on the selected transverse plane
# -----------------------------------------------------------------------------
R = AA
s2 = R(2).sqrt()
s5 = R(5).sqrt()
s6 = R(6).sqrt()
b1 = vector(R, [1 / s2, -1 / s2, 0])
b2 = vector(R, [1 / s6, 1 / s6, -2 / s6])
E = matrix(R, [b1, b2]).transpose()
Q111_R = matrix(R, Q111)

check("chosen transverse basis is orthonormal", E.transpose() * E == identity_matrix(R, 2))
check("chosen basis resolves the [111]-transverse projector", E * E.transpose() == Q111_R)

coordinates = [E.transpose() * vector(R, v) for v in transverse]
frame2 = sum((c.column() * c.row() for c in coordinates),
             zero_matrix(R, 2, 2))
check("magic-angle vectors give the identity frame in two coordinates",
      frame2 == identity_matrix(R, 2))
check("coordinate norms retain the exact 2/3 fraction",
      all(c.dot_product(c) == R(2) / 3 for c in coordinates))
check("coordinate vectors sum to zero",
      sum(coordinates, zero_vector(R, 2)) == zero_vector(R, 2))

# -----------------------------------------------------------------------------
# 3. Map the tight frame into the Brandt golden operator plane
# -----------------------------------------------------------------------------
A = matrix(R, brandt["restricted_operator"])
I2 = identity_matrix(R, 2)
I4 = identity_matrix(R, 4)
Zg = (2 * A + I2) / s5
J = matrix(R, [[0, -1], [1, 0]])
Xg = J * Zg

check("reconstructed Brandt axes are Hilbert-Schmidt orthonormal",
      hs_inner(Zg, Zg) == 1 and hs_inner(Xg, Xg) == 1
      and hs_inner(Zg, Xg) == 0)

color_operators = [c[0] * Zg + c[1] * Xg for c in coordinates]
check("three color operators sum to zero",
      sum(color_operators, zero_matrix(R, 2, 2)) == zero_matrix(R, 2, 2))
check("each color operator has magic-angle norm squared 2/3",
      all(hs_inner(O, O) == R(2) / 3 for O in color_operators))
check("distinct color operators meet at 120 degrees",
      all(hs_inner(color_operators[i], color_operators[j]) == -R(1) / 3
          for i in range(3) for j in range(i + 1, 3)))

# -----------------------------------------------------------------------------
# 4. The three projected color/spin squares equal the two-channel Ward square
# -----------------------------------------------------------------------------
DZ = delta(Zg, I2)
DX = delta(Xg, I2)
Hsync = (DZ.transpose() * DZ + DX.transpose() * DX) / 2

color_deltas = [delta(O, I2) for O in color_operators]
Hmagic = sum((D.transpose() * D / 2 for D in color_deltas),
             zero_matrix(R, 4, 4))

check("magic-angle color sum generates exactly the golden Ward square",
      Hmagic == Hsync)
check("generated square has the receipt-187 closed form",
      Hmagic == 2 * I4 - Zg.tensor_product(Zg) - Xg.tensor_product(Xg))

hpoly = Hmagic.charpoly()
u = hpoly.parent().gen()
check("magic-angle generated spectrum is 0,2,2,4",
      hpoly == u * (u - 2) ** 2 * (u - 4))

omega = vector(R, [1, 0, 0, 1])
check("magic-angle generated square kills the coevaluation vector",
      Hmagic * omega == 0)
check("magic-angle generated square has a unique ground ray",
      Hmagic.right_kernel().dimension() == 1)

# Each individual color projection supplies only one rank-two residual.  The
# S3-symmetric sum is what resolves the whole golden operator plane.
individual_kernels = [
    (D.transpose() * D / 2).right_kernel().dimension()
    for D in color_deltas
]
check("each individual projected spin leaves a two-dimensional kernel",
      individual_kernels == [2, 2, 2])

# -----------------------------------------------------------------------------
# 5. Boundary and output
# -----------------------------------------------------------------------------
print("\nDERIVATION STATUS")
print("  EXACT GEOMETRY: cos^2(theta_magic)=1/3, sin^2(theta_magic)=2/3")
print("  EXACT FRAME: three transverse spin projections at 120 degrees sum to I_perp")
print("  EXACT INTERTWINER INPUT: receipt 198 maps this plane to the golden Brandt sector")
print("  EXACT WARD RESULT: the three color/spin squares sum to K_Z+K_X")
print("  EXACT SPECTRUM: {0,2,2,4}, with the coevaluation ray as unique ground")
print("  NOT CLAIMED: 1/3 and 2/3 are separate fitted coefficients of K_Z and K_X")
print("  ASSUMED PHYSICALLY: equal S3 coupling of the three projected spin/color bonds")
print("  ASSUMED PHYSICALLY: the transverse-plane isometry is the physical operator map")

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))

out_path = os.path.join(here, "_out", "188_magic_angle_generates_golden_ward_square.json")
payload = {
    "receipt": int(188),
    "dependencies": [
        "04_substrate/sage/_out/198_golden_chiral_111_bulk_alignment.json",
        "11_qm_brandt_arithmetic/sage/_out/186_brandt_golden_sector_bell_derivation.json",
        "11_qm_brandt_arithmetic/sage/_out/187_golden_pair_ward_square.json",
    ],
    "magic_angle": {
        "cos_squared": "1/3",
        "sin_squared": "2/3",
        "transverse_pairwise_cosine": "-1/2",
        "transverse_frame_operator": "I_2",
    },
    "generated_identity": (
        "sum_i Delta(O_i)^T Delta(O_i)/2 "
        "= (Delta_Z^T Delta_Z+Delta_X^T Delta_X)/2 "
        "= 2I-Z tensor Z-X tensor X"
    ),
    "spectrum": [int(0), int(2), int(2), int(4)],
    "unique_ground": "metric coevaluation ray",
    "no_smuggling": (
        "the 1/3 longitudinal and 2/3 transverse fractions are not assigned "
        "separately to K_Z,K_X; the three transverse projections form the tight "
        "frame that generates both axes isotropically"
    ),
    "physical_assumptions_not_derived": [
        "equal S3 coupling of the three projected color/spin bond residuals",
        "the normalized transverse-to-golden isometry is the physical operator map",
        "two physical cells compose by the tensor product used in receipts 186-187",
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
