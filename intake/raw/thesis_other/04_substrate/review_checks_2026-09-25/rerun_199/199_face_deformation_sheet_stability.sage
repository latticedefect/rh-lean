"""Receipt 199: release the triangular face and test full sheet stability.

The fixed-face receipts use three Hooke spokes from the moving site to an
equilateral face, with spoke rest length equal to the original tetrahedral
edge.  At the sheet those spokes are compressed.  Once the face is released,
their in-plane forces do not balance, even if three unstrained face-edge
springs are added.

The minimal invariant equilibrium completion tested here adds three identical
face-edge Hooke springs with an explicitly shorter rest length.  Their
prestress is chosen by the force-balance equation, not fitted to the Hessian.
The smooth height load is extended by using the signed distance from the
moving site to the instantaneous face plane.  At the sheet its quadratic
Hessian is the same as the fixed-face load.

The exact 12 by 12 Cartesian Hessian is then decomposed into six rigid zero
modes and six internal modes.  Force balance alone is insufficient: below an
explicit face-stiffness threshold a doubly-degenerate in-plane off-centring
mode buckles.  Above that threshold the sheet is stable precisely above the
existing normal-load threshold, marginal at it, and normally unstable below.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


HERE = Path(__file__).resolve().parent
OUT = HERE / "_out"
OUT.mkdir(exist_ok=True)
SRC = Path(__file__).resolve()
if SRC.name.endswith(".sage.py"):
    SRC = SRC.with_suffix("")

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name)
    assert passed, name


# A side-one equilateral face is sufficient for the Hessian: the Hooke-pair
# Hessian depends on unit directions and rest/current length ratios, which are
# unchanged from the physical side sqrt(2) configuration.
K.<root_three> = QuadraticField(3, embedding=AA(3).sqrt())
P.<face_k, Gamma> = PolynomialRing(K)
F = P.fraction_field()

points = [
    vector(F, [0, 0, 0]),
    vector(F, [1/root_three, 0, 0]),
    vector(F, [-1/(2*root_three), 1/2, 0]),
    vector(F, [-1/(2*root_three), -1/2, 0]),
]

spoke_k = F(1)
spoke_transverse = 1 - root_three
face_transverse = (root_three - 1)/3
critical_Gamma = 4*(root_three - 1)
critical_face_k = (5 + 3*root_three)/3

# Physical side length and explicit face-edge rest length.  The latter is
# positive whenever face_k > (sqrt(3)-1)/3 and balances the compressed spokes.
face_rest_ratio = 1 - (root_three - 1)/(3*face_k)


def pair_block(unit, axial, transverse):
    projector = unit.column() * unit.row()
    return transverse * identity_matrix(F, 3) + (axial - transverse) * projector


def add_pair(H, left, right, axial, transverse):
    direction = points[left] - points[right]
    length = sqrt(direction.dot_product(direction))
    unit = direction / length
    block = pair_block(unit, axial, transverse)
    for a in range(3):
        for b in range(3):
            H[3*left+a, 3*left+b] += block[a, b]
            H[3*right+a, 3*right+b] += block[a, b]
            H[3*left+a, 3*right+b] -= block[a, b]
            H[3*right+a, 3*left+b] -= block[a, b]


H = zero_matrix(F, 12)
for vertex in [1, 2, 3]:
    add_pair(H, 0, vertex, spoke_k, spoke_transverse)
for left, right in [(1, 2), (2, 3), (3, 1)]:
    add_pair(H, left, right, face_k, face_transverse)

# To first order the signed height above the instantaneous face is
# h = z_0 - (z_1+z_2+z_3)/3.  Since the sheet has h=0, the quadratic Hessian
# of (3 Gamma/8) h^2 is exactly (3 Gamma/4) q q^T.
height_covector = vector(F, [0]*12)
height_covector[2] = 1
for vertex in [1, 2, 3]:
    height_covector[3*vertex+2] = -F(1)/3
H += (3*Gamma/4) * (height_covector.column() * height_covector.row())


# ---------------------------------------------------------------------------
# 1. Equilibrium before stability
# ---------------------------------------------------------------------------

# At each face vertex, the spoke gradient is (1-sqrt(3)) x_i.  Two face
# edges contribute 3*t_face*x_i.  Natural face edges have t_face=0 and fail;
# the explicit prestress t_face=(sqrt(3)-1)/3 balances exactly.
check("released_face_with_spokes_only_is_not_equilibrium",
      spoke_transverse != 0)
check("unstrained_face_edges_do_not_restore_equilibrium",
      spoke_transverse + 3*F(0) != 0)
check("prestressed_face_edges_restore_equilibrium",
      spoke_transverse + 3*face_transverse == 0)
check("face_rest_length_deficit_is_explicit",
      1 - face_rest_ratio == (root_three - 1)/(3*face_k))
check("stability_threshold_implies_positive_face_rest_length",
      critical_face_k > (root_three - 1)/3)


# ---------------------------------------------------------------------------
# 2. Separate the six rigid motions
# ---------------------------------------------------------------------------

rigid = zero_matrix(F, 12, 6)
for vertex in range(4):
    for axis in range(3):
        rigid[3*vertex+axis, axis] = 1
    position = points[vertex]
    rotation_columns = [
        vector(F, [0, -position[2], position[1]]),
        vector(F, [position[2], 0, -position[0]]),
        vector(F, [-position[1], position[0], 0]),
    ]
    for axis, displacement in enumerate(rotation_columns):
        for coordinate in range(3):
            rigid[3*vertex+coordinate, 3+axis] = displacement[coordinate]

check("rigid_motion_matrix_has_rank_six", rigid.rank() == 6)
check("full_hessian_annihilates_all_rigid_motions", H*rigid == 0)


# ---------------------------------------------------------------------------
# 3. Exact internal spectrum and stability inequalities
# ---------------------------------------------------------------------------

height_eigenvalue = Gamma - critical_Gamma
breathing_eigenvalue = 1 + 3*face_k
pair_sum = F(3*face_k/2 + K(9)/2 - 2*root_three)
pair_product = F((6 - 3*root_three)*face_k - (1 + root_three))

x = H.charpoly().parent().gen()
expected_charpoly = (
    x^6 *
    (x - height_eigenvalue) *
    (x - breathing_eigenvalue) *
    (x^2 - pair_sum*x + pair_product)^2
)
check("full_characteristic_polynomial_factors_into_rigid_and_internal_modes",
      H.charpoly() == expected_charpoly)
check("fixed_face_height_hessian_is_recovered",
      height_eigenvalue == Gamma - 4*(root_three - 1))
check("double_mode_product_vanishes_at_face_threshold",
      pair_product(face_k=critical_face_k) == 0)


def inertia_at(face_value, gamma_value):
    sample = matrix(AA, H.subs({face_k: face_value, Gamma: gamma_value}))
    eigenvalues = sorted(sample.eigenvalues())
    positive = sum(value > 0 for value in eigenvalues)
    negative = sum(value < 0 for value in eigenvalues)
    zero = 12 - positive - negative
    return positive, negative, zero, [float(value) for value in eigenvalues]


stable_inertia = inertia_at(K(4), K(4))
weak_face_inertia = inertia_at(K(1), K(4))
normal_buckle_inertia = inertia_at(K(4), K(2))
marginal_height_inertia = inertia_at(K(4), critical_Gamma)
marginal_face_inertia = inertia_at(critical_face_k, K(4))

check("strong_face_and_supercritical_load_are_stable_modulo_rigid_motion",
      stable_inertia[:3] == (6, 0, 6))
check("force_balanced_but_weak_face_has_double_buckling_mode",
      weak_face_inertia[:3] == (4, 2, 6))
check("subcritical_normal_load_has_one_unflattening_mode",
      normal_buckle_inertia[:3] == (5, 1, 6))
check("critical_normal_load_has_one_additional_zero_mode",
      marginal_height_inertia[:3] == (5, 0, 7))
check("critical_face_stiffness_has_two_additional_zero_modes",
      marginal_face_inertia[:3] == (4, 0, 8))


data = {
    "receipt": 199,
    "model": {
        "existing_interactions": [
            "three Hooke spokes, k_s=1, rest length sqrt(2)",
            "smooth invariant height load (3 Gamma/8) h^2",
        ],
        "added_interaction": (
            "three identical face-edge Hooke springs of stiffness k_f and "
            "rest length sqrt(2)*[1-(sqrt(3)-1)/(3 k_f)]"
        ),
        "no_other_constraints": True,
    },
    "equilibrium": {
        "spokes_only": False,
        "unstrained_face_edges": False,
        "prestressed_face_edges": True,
        "positive_rest_length_condition": "k_f > (sqrt(3)-1)/3",
    },
    "rigid_modes": 6,
    "internal_spectrum": {
        "height": "Gamma - 4*(sqrt(3)-1)",
        "breathing": "1 + 3*k_f",
        "double_pair_sum": "3*k_f/2 + 9/2 - 2*sqrt(3)",
        "double_pair_product": "(6-3*sqrt(3))*k_f-(1+sqrt(3))",
        "double_pair_multiplicity": 2,
    },
    "thresholds": {
        "normal_load": str(critical_Gamma),
        "face_stiffness_ratio": str(critical_face_k),
        "face_stiffness_ratio_decimal": float(RR(critical_face_k)),
    },
    "sample_inertias_positive_negative_zero": {
        "stable_kf4_Gamma4": stable_inertia[:3],
        "weak_face_kf1_Gamma4": weak_face_inertia[:3],
        "normal_buckle_kf4_Gamma2": normal_buckle_inertia[:3],
        "marginal_height": marginal_height_inertia[:3],
        "marginal_face": marginal_face_inertia[:3],
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

out_path = OUT / "199_face_deformation_sheet_stability.json"
out_path.write_text(json.dumps(data, indent=2, default=str))

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": data["all_pass"],
    "critical_normal_load": data["thresholds"]["normal_load"],
    "critical_face_stiffness_ratio": data["thresholds"]["face_stiffness_ratio"],
    "sample_inertias": data["sample_inertias_positive_negative_zero"],
    "output": str(out_path),
}, indent=2, default=str))
