"""Receipt 198: golden chiral spin, [111] bulk alignment, Kerr, and light.

Question
--------
Can the proposed common [111] direction be obtained from structures already
present in the thesis, rather than imposed as a fitted answer?

Exact result
------------
Receipt 188 selects the two cubic antipode-odd modes x-y and y-z.  Their
coefficient vectors

    u = (1,-1,0),  v = (0,1,-1)

span the plane perpendicular to n=(1,1,1), and u cross v = n.  Therefore an
arbitrary motion q=a u+b v in that selected two-plane has axial circulation

    q cross qdot = (a bdot-b adot) n.

The [111] direction of the chiral spin is consequently a geometric theorem
once the axis-selected quotient of receipt 188 is used.  It is not an extra
three-vector assigned to the golden pair.

The equal-spin Kerr vector is j(1,1,1), so it lies on the same line.  The
permutation-invariant transverse shear energy

    V_perp = kappa/6 [(J1-J2)^2+(J2-J3)^2+(J3-J1)^2]
           = kappa/2 J^T (I-P_111) J

has Euler equation kappa(I-P_111)J=0.  Its zero locus is exactly the equal-spin
[111] line.  This proves that an S3-symmetric positive shear term can produce
the alignment without choosing a coordinate axis in its defining expression.

For three stationary spin channels the already derived grand generator of
receipt 193 is

    G = H-sum_i Omega_i J_i-Phi_Q Q.

On the equal-spin branch it contains -3 omega j.  Simultaneously reversing
omega and j leaves this term invariant, while at fixed positive magnitudes the
parallel branch lies below the antiparallel branch.  Thus the coupling permits
paired time-reversed aligned branches; it does not explicitly insert one
absolute direction of time.

The actual level-167 checks are repeated here: the selected transverse face
modes map isomorphically to the golden Brandt sector, while the constant face
mode maps to the photon and is killed by H=3I-B.  The static golden Brandt
operator does not generate the chiral rotation: its exact commutator with the
oriented complex structure is -sqrt(5) sigma_x.

No-smuggling boundary
----------------------
* The current scalar/Maxwell effective action does not contain the three-spin
  shear term V_perp as a derived microscopic term.  This receipt proves the
  minimal S3-invariant variational completion and its stationary locus.
* Identifying the golden phase rate with the Kerr/horizon angular chemical
  potential remains a physical identification.
* The finite face-to-Brandt map and the cubic spatial vectors are exact, but a
  Lorentzian continuum field map and a Kerr solution are not derived here.
* The sign of the physical branch is initial/boundary data.  The action retains
  the pair related by simultaneous time reversal.
* No monotone Ricci or entropy functional is constructed in this receipt.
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


def basis_vector(dimension, index):
    return vector(QQ, [1 if slot == index else 0
                       for slot in range(dimension)])


# ---------------------------------------------------------------------------
# 1. The selected two-plane has [111] as its derived axial direction
# ---------------------------------------------------------------------------

axis = vector(QQ, [1, 1, 1])
u = vector(QQ, [1, -1, 0])       # coefficient vector of x-y
v = vector(QQ, [0, 1, -1])       # coefficient vector of y-z
I3 = identity_matrix(QQ, 3)
P111 = axis.column() * axis.row() / (axis * axis)
Q111 = I3 - P111

check("P111_is_rank_one_projector",
      P111^2 == P111 and P111.rank() == 1)
check("Q111_is_rank_two_transverse_projector",
      Q111^2 == Q111 and Q111.rank() == 2 and P111 * Q111 == 0)
check("selected_modes_are_transverse_to_111",
      u * axis == 0 and v * axis == 0 and matrix(QQ, [u, v]).rank() == 2)
check("selected_mode_orientation_has_exact_111_normal",
      u.cross_product(v) == axis)

plane_basis = matrix(QQ, [u, v]).transpose()
color_cycle = matrix(QQ, [[0, 1, 0], [0, 0, 1], [1, 0, 0]])
color_reflection = matrix(QQ, [[0, 1, 0], [1, 0, 0], [0, 0, 1]])
cycle_on_plane = plane_basis.solve_right(color_cycle * plane_basis)
reflection_on_plane = plane_basis.solve_right(color_reflection * plane_basis)
check("color_cycle_preserves_transverse_plane_orientation",
      cycle_on_plane^3 == identity_matrix(QQ, 2) and
      cycle_on_plane.det() == 1)
check("color_reflection_reverses_transverse_chirality",
      reflection_on_plane^2 == identity_matrix(QQ, 2) and
      reflection_on_plane.det() == -1)

R.<a, b, adot, bdot> = PolynomialRing(QQ)
q = a * vector(R, u) + b * vector(R, v)
qdot = adot * vector(R, u) + bdot * vector(R, v)
chi = a * bdot - b * adot
chiral_axis = q.cross_product(qdot)

check("golden_plane_circulation_is_exactly_111_axial",
      chiral_axis == chi * vector(R, axis))
check("time_reversal_flips_chiral_axis",
      chiral_axis.subs({adot: -adot, bdot: -bdot}) == -chiral_axis)

ColorRing.<cR, cG, cB> = PolynomialRing(QQ)
color_vector = vector(ColorRing, [cR, cG, cB])
color_mean = (cR+cG+cB) / 3
balanced_part = matrix(ColorRing, P111) * color_vector
imbalance_part = matrix(ColorRing, Q111) * color_vector
check("color_decomposition_is_symmetric_plus_sum_zero",
      balanced_part == color_mean * vector(ColorRing, axis) and
      color_vector == balanced_part + imbalance_part and
      sum(imbalance_part) == 0)

# Negative control: a plane containing the axis does not have [111] as its
# circulation axis.  Transversality is a used hypothesis, not a tautology.
bad_chiral_axis = u.cross_product(axis)
check("nontransverse_plane_negative_control",
      bad_chiral_axis.cross_product(axis) != zero_vector(QQ, 3))

# The independent tetrahedral height deformation of receipt 186 moves the
# centre normally to x+y+z=2.  Its compression velocity is exactly [111].
HeightRing.<sheet_s> = PolynomialRing(QQ)
sheet_face = [
    vector(HeightRing, [1, 1, 0]),
    vector(HeightRing, [1, 0, 1]),
    vector(HeightRing, [0, 1, 1]),
]
sheet_centroid = sum(sheet_face) / 3
moving_centre = (1-sheet_s) * sheet_centroid
compression_velocity = vector(HeightRing, [
    coordinate.derivative(sheet_s) for coordinate in moving_centre
])
check("tetrahedral_compression_normal_is_111",
      sheet_centroid == QQ(2)/3 * vector(HeightRing, axis) and
      compression_velocity == -QQ(2)/3 * vector(HeightRing, axis))


# ---------------------------------------------------------------------------
# 2. An S3-invariant shear square has precisely the equal-spin [111] kernel
# ---------------------------------------------------------------------------

S.<kappa, J1, J2, J3> = PolynomialRing(QQ)
Jvec = vector(S, [J1, J2, J3])
pairwise_square = (J1-J2)^2 + (J2-J3)^2 + (J3-J1)^2
V_perp = kappa * pairwise_square / 6
projector_square = kappa * Jvec.dot_product(matrix(S, Q111) * Jvec) / 2

check("symmetric_pairwise_square_equals_projector_square",
      V_perp == projector_square)

gradient = vector(S, [V_perp.derivative(entry)
                      for entry in (J1, J2, J3)])
check("Euler_gradient_is_transverse_projector",
      gradient == kappa * matrix(S, Q111) * Jvec)
check("stationary_kernel_is_exactly_equal_spin_line",
      Q111.right_kernel().dimension() == 1 and
      Q111 * axis == zero_vector(QQ, 3))

# The defining pairwise square is invariant under every permutation of the
# three spin channels.  [111] arises as the fixed line of the symmetry.
permutation_matrices = []
for permutation in Permutations(3):
    matrix_permutation = zero_matrix(QQ, 3)
    for source in range(3):
        matrix_permutation[permutation[source]-1, source] = 1
    permutation_matrices.append(matrix_permutation)

check("P111_is_fixed_by_all_spin_permutations",
      all(M * P111 == P111 * M for M in permutation_matrices))
fixed_line_constraints = matrix(QQ, sum(
    [(M-I3).rows() for M in permutation_matrices], []
))
check("111_is_the_common_fixed_line",
      fixed_line_constraints.right_kernel().dimension() == 1 and
      fixed_line_constraints * axis == zero_vector(QQ, 18))

# Every linearized S3-equivariant bulk flow splits into longitudinal and
# transverse pieces.  The equal-spin line is invariant; a nonsymmetric flow
# need not preserve it.
L.<longitudinal_rate, transverse_rate> = PolynomialRing(QQ)
equivariant_generator = (
    longitudinal_rate * matrix(L, P111)
    + transverse_rate * matrix(L, Q111)
)
check("S3_equivariant_linear_flow_preserves_111",
      all(equivariant_generator * matrix(L, M)
          == matrix(L, M) * equivariant_generator
          for M in permutation_matrices) and
      matrix(L, Q111) * equivariant_generator * vector(L, axis)
      == zero_vector(L, 3))
check("nonsymmetric_flow_can_leave_111_negative_control",
      Q111 * matrix(QQ, [[1, 1, 0], [0, 1, 0], [0, 0, 1]]) * axis
      != zero_vector(QQ, 3))

# Unequal spins retain a transverse component.  The alignment is not true for
# a generic three-spin vector.
check("unequal_spin_negative_control",
      Q111 * vector(QQ, [1, 2, 3]) != zero_vector(QQ, 3))


# ---------------------------------------------------------------------------
# 3. Existing rotational chemical potential aligns signs without breaking T
# ---------------------------------------------------------------------------

C.<energy, omega, angular_momentum> = PolynomialRing(QQ)
Omega_equal = omega * vector(C, axis)
J_equal = angular_momentum * vector(C, axis)
spin_pairing = Omega_equal.dot_product(J_equal)
G_parallel = energy - spin_pairing
G_antiparallel = energy + spin_pairing

check("equal_spin_pairing_has_three_channels",
      spin_pairing == 3 * omega * angular_momentum)
check("grand_generator_prefers_parallel_for_positive_product",
      G_antiparallel - G_parallel == 6 * omega * angular_momentum)
check("simultaneous_time_reversal_preserves_spin_pairing",
      spin_pairing.subs({omega: -omega,
                         angular_momentum: -angular_momentum}) == spin_pairing)
check("time_reversed_grand_generator_is_the_same_branch_energy",
      G_parallel.subs({omega: -omega,
                       angular_momentum: -angular_momentum}) == G_parallel)


# ---------------------------------------------------------------------------
# 4. Actual level-167 face-to-Brandt bridge and Ward photon
# ---------------------------------------------------------------------------

cube_vertices = sorted((x, y, z)
                       for x in [-1, 1] for y in [-1, 1] for z in [-1, 1])
cube_index = {vertex: index for index, vertex in enumerate(cube_vertices)}
A = zero_matrix(QQ, 8)
for source, vertex in enumerate(cube_vertices):
    target = cube_index[tuple(-entry for entry in vertex)]
    A[target, source] = 1

x_values = vector(QQ, [vertex[0] for vertex in cube_vertices])
y_values = vector(QQ, [vertex[1] for vertex in cube_vertices])
z_values = vector(QQ, [vertex[2] for vertex in cube_vertices])
xyz_values = vector(QQ, [prod(vertex) for vertex in cube_vertices])
transverse_one = x_values - y_values
transverse_two = y_values - z_values
longitudinal = x_values + y_values + z_values
pseudoscalar = xyz_values
selected_transverse = matrix(QQ, [transverse_one, transverse_two]).transpose()

check("selected_face_modes_are_x_minus_y_and_y_minus_z",
      selected_transverse.rank() == 2)

module = BrandtModule(167)
B = matrix(QQ, module.hecke_matrix(2))
W = matrix(QQ, module.hecke_matrix(167))
I15 = identity_matrix(QQ, 15)
H = 3 * I15 - B

brandt_permutation = []
for column in range(15):
    support = [row for row in range(15) if W[row, column] != 0]
    check("Brandt_W_column_%02d_is_permutation" % column,
          len(support) == 1 and W[support[0], column] == 1)
    brandt_permutation.append(support[0])

brandt_fixed = [index for index in range(15)
                if brandt_permutation[index] == index]
brandt_pairs = [(index, brandt_permutation[index])
                for index in range(15)
                if index < brandt_permutation[index]]
brandt_odd = matrix(QQ, [
    basis_vector(15, left) - basis_vector(15, right)
    for left, right in brandt_pairs
]).transpose()

check("Brandt_odd_sector_is_two_dimensional_and_golden",
      brandt_odd.rank() == 2 and
      (B^2+B-I15) * brandt_odd == zero_matrix(QQ, 15, 2))

antipodal_pairs = [(index, cube_index[tuple(-entry for entry in vertex)])
                   for index, vertex in enumerate(cube_vertices)
                   if index < cube_index[tuple(-entry for entry in vertex)]]
even_basis = matrix(QQ, [
    basis_vector(8, left) + basis_vector(8, right)
    for left, right in antipodal_pairs
]).transpose()
face_constant = vector(QQ, [1] * 8)
even_adapted = matrix(QQ, [
    face_constant,
    even_basis.column(0) - even_basis.column(3),
    even_basis.column(1) - even_basis.column(3),
    even_basis.column(2) - even_basis.column(3),
]).transpose()
adapted_odd = matrix(QQ, [
    transverse_one, transverse_two, longitudinal, pseudoscalar
]).transpose()
domain_basis = block_matrix(QQ, [[even_adapted, adapted_odd]])
check("axis_adapted_face_basis_is_invertible", domain_basis.rank() == 8)

photon = vector(QQ, [1] * 15)
even_targets = matrix(QQ, [
    photon,
    basis_vector(15, brandt_fixed[0]),
    basis_vector(15, brandt_fixed[1]),
    basis_vector(15, brandt_fixed[2]),
]).transpose()
targets = block_matrix(QQ, [[
    even_targets, brandt_odd, zero_matrix(QQ, 15, 2)
]])
intertwiner = targets * domain_basis.inverse()
selected_image = intertwiner * selected_transverse
B_selected = selected_image.solve_right(B * selected_image)
X = polygen(QQ, "X")

check("selected_transverse_plane_maps_to_golden_sector",
      selected_image.column_space() == brandt_odd.column_space())
check("selected_golden_dynamics_has_exact_polynomial",
      B_selected == matrix(QQ, [[0, -1], [-1, -1]]) and
      B_selected.charpoly(X) == X^2+X-1)
check("longitudinal_and_pseudoscalar_modes_are_removed",
      intertwiner * longitudinal == zero_vector(QQ, 15) and
      intertwiner * pseudoscalar == zero_vector(QQ, 15))
check("constant_face_mode_maps_to_exact_Ward_photon",
      intertwiner * face_constant == photon and
      H * photon == zero_vector(QQ, 15))

# The symmetric three-channel spatial map also sends the color-neutral vector
# to [111].  Identifying this three-channel vector with the Brandt photon is a
# framework map; the displayed vector identity itself is exact.
color_directions = matrix(QQ, [
    [1, 1, 0],
    [1, 0, 1],
    [0, 1, 1],
]).transpose()
check("equal_three_channel_mode_maps_to_twice_111",
      color_directions * vector(QQ, [1, 1, 1]) == 2 * axis)


# ---------------------------------------------------------------------------
# 5. Static Brandt dynamics does not itself generate the chiral rotation
# ---------------------------------------------------------------------------

K.<sqrt_five> = QuadraticField(5)
phi = (1 + sqrt_five) / 2
B_golden = matrix(K, [[1/phi, 0], [0, -phi]])
J_golden = matrix(K, [[0, -1], [1, 0]])
sigma_x = matrix(K, [[0, 1], [1, 0]])

check("golden_complex_structure_squares_to_minus_identity",
      J_golden^2 == -identity_matrix(K, 2))
check("static_Brandt_chiral_commutator_is_minus_sqrt5_sigma_x",
      B_golden * J_golden - J_golden * B_golden
      == -sqrt_five * sigma_x)


payload = {
    "receipt": "198_golden_chiral_111_bulk_alignment",
    "exact_geometry": {
        "axis": "[111]",
        "selected_plane": ["x-y", "y-z"],
        "coefficient_vectors": [list(u), list(v)],
        "oriented_normal": list(u.cross_product(v)),
        "circulation": "q cross qdot=(a*bdot-b*adot)[111]",
        "compression_velocity": "d centre/ds=-(2/3)[111]",
    },
    "variational_alignment": {
        "energy": (
            "V_perp=kappa/6*((J1-J2)^2+(J2-J3)^2+(J3-J1)^2)"
        ),
        "projector_form": "V_perp=kappa*J^T(I-P111)J/2",
        "Euler_equation": "kappa(I-P111)J=0",
        "stationary_kernel": "J1=J2=J3, the [111] line",
    },
    "stationary_rotation": {
        "existing_generator": "G=H-sum_i Omega_i J_i-Phi_Q Q",
        "equal_spin_term": "-3*omega*j",
        "time_reversal": "(omega,j)->(-omega,-j) leaves omega*j invariant",
        "branch_difference": "G_antiparallel-G_parallel=6*omega*j",
    },
    "brandt_bridge": {
        "selected_image": "the actual two-dimensional golden sector",
        "golden_polynomial": "X^2+X-1",
        "constant_image": "the Brandt photon",
        "Ward_equation": "(3I-B) photon=0",
        "static_chiral_commutator": "[B_g,J_g]=-sqrt(5)*sigma_x",
    },
    "status_boundary": {
        "exact": (
            "the [111] axial circulation of the selected transverse pair, "
            "the [111] normal direction of the tetrahedral compression flow, "
            "the S3-invariant projector square and its equal-spin kernel, "
            "time-reversal invariance of the rotational chemical pairing, "
            "the actual Brandt golden image, and the Ward photon"
        ),
        "conditional": (
            "using the S3-symmetric transverse shear square as a term in the "
            "bulk action and identifying the golden phase rate with the "
            "stationary Kerr angular chemical potential"
        ),
        "open": (
            "microscopic derivation of that shear term, Lorentzian continuum "
            "intertwiner, existence of a Kerr solution of the effective action, "
            "branch selection from boundary data, and a monotone bulk functional"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "198_golden_chiral_111_bulk_alignment.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "derived_axis": payload["exact_geometry"]["oriented_normal"],
    "Euler_equation": payload["variational_alignment"]["Euler_equation"],
    "Ward_equation": payload["brandt_bridge"]["Ward_equation"],
    "open": payload["status_boundary"]["open"],
    "output": str(output_path),
}, indent=2, default=str))
