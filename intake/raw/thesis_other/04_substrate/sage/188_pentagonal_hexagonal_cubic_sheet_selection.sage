"""Receipt 188: pentagonal -> hexagonal -> cubic -> sheet channel selection.

This receipt separates two claims.

Exact finite geometry:
  * the golden jitterbug state is icosahedral, with local degree five;
  * the six FCC nearest-neighbour directions perpendicular to [111] form A2,
    the hexagonal layer;
  * the t=1 jitterbug state is the FCC cuboctahedron, with local degree four;
  * the tetrahedral endpoint is rank two and its in-plane roots form the same
    A2 hexagon;
  * the eight triangular-face normals are the vertices of a cube;
  * their four antipode-odd functions split, after a [111] axis is chosen, as
        span{x-y,y-z} + span{x+y+z,xyz}.
    Killing the longitudinal and pseudoscalar modes selects exactly two
    transverse sheet modes, which map isomorphically to the Brandt golden
    odd sector while the constant face mode maps to the photon.

Interpretation:
  the temporal/physical ordering "pentagonal, hexagonal, cubic, sheet" is a
  proposed packing cascade.  The exact objects and the resulting quotient are
  verified here; a dynamical free energy proving that order is not supplied.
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


def jitterbug_vertices(parameter):
    result = set()
    for first_sign in [-1, 1]:
        for second_sign in [-1, 1]:
            a = first_sign
            b = second_sign * parameter
            result.update([(a, b, 0), (0, a, b), (b, 0, a)])
    return sorted(result)


def nearest_neighbour_graph(points):
    vectors = [vector(point.base_ring(), point) if hasattr(point, "base_ring")
               else vector(point) for point in points]
    squares = [(vectors[i] - vectors[j]) * (vectors[i] - vectors[j])
               for i in range(len(vectors)) for j in range(i + 1, len(vectors))]
    nearest_square = min(value for value in squares if value != 0)
    edges = [(i, j) for i in range(len(vectors)) for j in range(i + 1, len(vectors))
             if (vectors[i] - vectors[j]) * (vectors[i] - vectors[j]) == nearest_square]
    graph = Graph()
    graph.add_vertices(range(len(vectors)))
    graph.add_edges(edges)
    return graph, nearest_square


# ---------------------------------------------------------------------------
# 1. The four packing geometries
# ---------------------------------------------------------------------------

K.<phi> = QuadraticField(5)
phi = (1 + phi) / 2

pentagonal_points = [vector(K, point) for point in jitterbug_vertices(phi)]
pentagonal_graph, pentagonal_edge_square = nearest_neighbour_graph(pentagonal_points)
check("golden_jitterbug_has_twelve_vertices", len(pentagonal_points) == 12)
check("golden_jitterbug_is_locally_pentagonal_degree_five",
      set(pentagonal_graph.degree()) == {5})

cubic_points = [vector(QQ, point) for point in jitterbug_vertices(QQ(1))]
cubic_graph, cubic_edge_square = nearest_neighbour_graph(cubic_points)
check("fcc_cuboctahedron_has_twelve_vertices", len(cubic_points) == 12)
check("fcc_cuboctahedron_has_cubic_phase_degree_four",
      set(cubic_graph.degree()) == {4})

axis = vector(QQ, [1, 1, 1])
hexagonal_directions = [point for point in cubic_points if point * axis == 0]
hexagonal_graph, hexagonal_edge_square = nearest_neighbour_graph(hexagonal_directions)
check("six_fcc_directions_lie_in_111_plane", len(hexagonal_directions) == 6)
check("111_layer_is_a_six_cycle", hexagonal_graph.is_cycle() and
      hexagonal_graph.order() == 6)
check("111_layer_is_A2_root_hexagon",
      all(point * point == 2 for point in hexagonal_directions) and
      sum(hexagonal_directions, zero_vector(QQ, 3)) == zero_vector(QQ, 3))

face = [
    vector(QQ, [1, 1, 0]),
    vector(QQ, [1, 0, 1]),
    vector(QQ, [0, 1, 1]),
]
centroid = sum(face, zero_vector(QQ, 3)) / 3
sheet_coordinates = matrix(QQ, [point - centroid for point in face]).transpose()
sheet_roots = sorted(set(
    tuple(face[i] - face[j])
    for i in range(3) for j in range(3) if i != j
))
check("tetrahedral_endpoint_is_rank_two_sheet", sheet_coordinates.rank() == 2)
check("sheet_difference_roots_are_the_same_A2_hexagon",
      set(sheet_roots) == set(tuple(point) for point in hexagonal_directions))


# ---------------------------------------------------------------------------
# 2. Cubic face normals and the [111] selection of two odd modes
# ---------------------------------------------------------------------------

cube_vertices = sorted((x, y, z)
                       for x in [-1, 1] for y in [-1, 1] for z in [-1, 1])
cube_index = {vertex: index for index, vertex in enumerate(cube_vertices)}
A = zero_matrix(QQ, 8)
for source, vertex in enumerate(cube_vertices):
    target = cube_index[tuple(-entry for entry in vertex)]
    A[target, source] = 1

I8 = identity_matrix(QQ, 8)
check("cube_normal_antipode_is_involution", A^2 == I8)
check("cube_normal_parity_is_four_even_four_odd",
      (A - I8).right_kernel().dimension() == 4 and
      (A + I8).right_kernel().dimension() == 4)

x_values = vector(QQ, [vertex[0] for vertex in cube_vertices])
y_values = vector(QQ, [vertex[1] for vertex in cube_vertices])
z_values = vector(QQ, [vertex[2] for vertex in cube_vertices])
xyz_values = vector(QQ, [prod(vertex) for vertex in cube_vertices])
cubic_odd_basis = matrix(QQ, [x_values, y_values, z_values, xyz_values]).transpose()
check("x_y_z_xyz_span_full_cubic_odd_space",
      cubic_odd_basis.rank() == 4 and A * cubic_odd_basis == -cubic_odd_basis)

transverse_one = x_values - y_values
transverse_two = y_values - z_values
longitudinal = x_values + y_values + z_values
pseudoscalar = xyz_values
adapted_odd_basis = matrix(QQ, [
    transverse_one, transverse_two, longitudinal, pseudoscalar
]).transpose()
check("hexagonal_axis_split_is_two_plus_one_plus_one",
      adapted_odd_basis.rank() == 4 and
      matrix(QQ, [transverse_one, transverse_two]).rank() == 2 and
      matrix(QQ, [longitudinal, pseudoscalar]).rank() == 2)

# The three-cycle around [111] preserves the transverse plane and fixes the
# longitudinal and pseudoscalar lines.
C3 = zero_matrix(QQ, 8)
for source, vertex in enumerate(cube_vertices):
    rotated = (vertex[1], vertex[2], vertex[0])
    C3[cube_index[rotated], source] = 1
transverse_space = matrix(QQ, [transverse_one, transverse_two]).row_space()
check("coordinate_three_cycle_has_order_three", C3^3 == I8)
check("hexagonal_C3_preserves_transverse_plane",
      (C3 * matrix(QQ, [transverse_one, transverse_two]).transpose()).column_space()
      == matrix(QQ, [transverse_one, transverse_two]).transpose().column_space())
check("hexagonal_C3_fixes_longitudinal_and_pseudoscalar",
      C3 * longitudinal == longitudinal and C3 * pseudoscalar == pseudoscalar)


# ---------------------------------------------------------------------------
# 3. The selected quotient maps to the Brandt golden sector
# ---------------------------------------------------------------------------

module = BrandtModule(167)
B = matrix(QQ, module.hecke_matrix(2))
W = matrix(QQ, module.hecke_matrix(167))
I15 = identity_matrix(QQ, 15)

brandt_permutation = []
for column in range(15):
    support = [row for row in range(15) if W[row, column] != 0]
    check("brandt_W_column_%02d_is_permutation" % column,
          len(support) == 1 and W[support[0], column] == 1)
    brandt_permutation.append(support[0])
brandt_fixed = [index for index in range(15)
                if brandt_permutation[index] == index]
brandt_pairs = [(index, brandt_permutation[index])
                for index in range(15) if index < brandt_permutation[index]]
brandt_odd = matrix(QQ, [
    basis_vector(15, left) - basis_vector(15, right)
    for left, right in brandt_pairs
]).transpose()

check("brandt_sheet_parity_is_thirteen_plus_two",
      (W - I15).right_kernel().dimension() == 13 and
      (W + I15).right_kernel().dimension() == 2)
check("brandt_odd_space_is_the_golden_sector",
      brandt_odd.rank() == 2 and
      (B^2 + B - I15) * brandt_odd == zero_matrix(QQ, 15, 2))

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
domain_basis = block_matrix(QQ, [[even_adapted, adapted_odd_basis]])
check("cubic_axis_adapted_full_basis_is_invertible", domain_basis.rank() == 8)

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

check("axis_selected_map_intertwines_antipodes", W * intertwiner == intertwiner * A)
check("axis_selected_map_has_maximal_rank_six", intertwiner.rank() == 6)
check("axis_selected_kernel_is_longitudinal_plus_pseudoscalar",
      intertwiner * longitudinal == zero_vector(QQ, 15) and
      intertwiner * pseudoscalar == zero_vector(QQ, 15) and
      intertwiner.right_kernel().dimension() == 2)
check("two_transverse_modes_map_isomorphically_to_golden_sector",
      (intertwiner * matrix(QQ, [transverse_one, transverse_two]).transpose()).column_space()
      == brandt_odd.column_space())
check("constant_face_mode_maps_to_photon_and_Ward_zero",
      intertwiner * face_constant == photon and
      (3 * I15 - B) * intertwiner * face_constant == zero_vector(QQ, 15))

selected_transverse = matrix(QQ, [transverse_one, transverse_two]).transpose()
selected_image = intertwiner * selected_transverse
B_selected = selected_image.solve_right(B * selected_image)
characteristic = B_selected.charpoly()
spectral_parameter = characteristic.parent().gen()
check("transverse_sheet_dynamics_is_golden",
      B_selected == matrix(QQ, [[0, -1], [-1, -1]]) and
      characteristic == spectral_parameter^2 + spectral_parameter - 1)


payload = {
    "receipt": "188_pentagonal_hexagonal_cubic_sheet_selection",
    "packing_cascade": [
        {
            "stage": "pentagonal",
            "exact_object": "golden jitterbug icosahedron",
            "local_degree": 5,
        },
        {
            "stage": "hexagonal",
            "exact_object": "six FCC roots perpendicular to [111]",
            "directions": 6,
            "root_system": "A2",
        },
        {
            "stage": "cubic",
            "exact_object": "FCC cuboctahedron",
            "local_degree": 4,
            "triangular_face_normals": "eight cube vertices",
        },
        {
            "stage": "sheet",
            "exact_object": "rank-two tetrahedral face endpoint",
            "rank": 2,
            "surviving_antipode_odd_modes": 2,
        },
    ],
    "axis_selection": {
        "axis": "[111]",
        "cubic_odd_basis": ["x", "y", "z", "xyz"],
        "surviving_transverse_modes": ["x-y", "y-z"],
        "kernel_modes": ["x+y+z", "xyz"],
        "quotient_dimension": 2,
    },
    "brandt_bridge": {
        "equation": "W I = I A",
        "intertwiner_rank": intertwiner.rank(),
        "kernel_dimension": intertwiner.right_kernel().dimension(),
        "constant_image": "Brandt photon",
        "odd_image": "two-dimensional golden sector",
        "induced_matrix": str(B_selected),
        "induced_characteristic_polynomial": str(B_selected.charpoly()),
    },
    "status_boundary": {
        "exact": (
            "the four finite geometries, the A2 [111] layer, the cubic odd-mode "
            "split, the selected rank-six intertwiner, Ward zero mode, and "
            "golden odd dynamics"
        ),
        "identification": (
            "the physical temporal order pentagonal to hexagonal to cubic to sheet"
        ),
        "open": (
            "a free energy or field equation deriving the stage order, the "
            "Lorentzian/null metric, global horizon gluing, and physical CPT"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "188_pentagonal_hexagonal_cubic_sheet_selection.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "cascade": [stage["stage"] for stage in payload["packing_cascade"]],
    "kernel": payload["axis_selection"]["kernel_modes"],
    "survivors": payload["axis_selection"]["surviving_transverse_modes"],
    "brandt_odd_image": payload["brandt_bridge"]["odd_image"],
    "boundary": payload["status_boundary"],
    "output": str(output_path),
}, indent=2, default=str))
