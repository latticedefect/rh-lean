"""Receipt 187: the exact Turok-face/Brandt sheet intertwiner boundary.

The eight triangular faces of the cuboctahedron form four antipodal pairs.
Their permutation representation therefore has parity multiplicities (4+,4-).
The level-prime Brandt involution on B_2(167) has eleven fixed cells and two
swapped pairs, hence multiplicities (13+,2-).  Any linear map I from face
states to Brandt states satisfying

    W I = I A

must send the four-dimensional A-odd space into the two-dimensional W-odd
space.  It cannot be injective and has rank at most 4+2=6.  This receipt also
constructs an exact rank-six witness.  Its odd image is precisely the golden
W-odd sector.

This is finite representation theory.  It does not canonically select which
two of the four geometric odd channels survive, nor does it establish a
physical CPT map or a continuum angular S^2.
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
# 1. Geometric antipode on the eight triangular faces
# ---------------------------------------------------------------------------

def cuboctahedron_vertices():
    vertices = set()
    for a in [1, -1]:
        for b in [1, -1]:
            for vertex in [(a, b, 0), (0, a, b), (b, 0, a)]:
                vertices.add(tuple(QQ(value) for value in vertex))
    return sorted(vertices)


def antipodal_face(face_vertices):
    return tuple(sorted(tuple(-entry for entry in vertex)
                        for vertex in face_vertices))


vertices = cuboctahedron_vertices()
vectors = [vector(QQ, vertex) for vertex in vertices]
faces = []
for first in range(12):
    for second in range(first + 1, 12):
        for third in range(second + 1, 12):
            indices = [first, second, third]
            if all((vectors[indices[i]] - vectors[indices[j]]) *
                   (vectors[indices[i]] - vectors[indices[j]]) == 2
                   for i in range(3) for j in range(i + 1, 3)):
                faces.append(tuple(sorted(vertices[index]
                                          for index in indices)))

faces = sorted(faces)
face_index = {face: index for index, face in enumerate(faces)}
face_antipode = [face_index[antipodal_face(face)] for face in faces]
A = zero_matrix(QQ, 8)
for source, target in enumerate(face_antipode):
    A[target, source] = 1

I8 = identity_matrix(QQ, 8)
check("eight_triangular_faces", len(faces) == 8)
check("face_antipode_is_involutive", A^2 == I8)
check("face_antipode_has_no_fixed_faces", A.trace() == 0)
check("face_parity_multiplicities_are_four_and_four",
      (A - I8).right_kernel().dimension() == 4 and
      (A + I8).right_kernel().dimension() == 4)

face_pairs = [(index, face_antipode[index])
              for index in range(8) if index < face_antipode[index]]
check("four_antipodal_face_pairs", len(face_pairs) == 4)

face_even = matrix(QQ, [basis_vector(8, left) + basis_vector(8, right)
                        for left, right in face_pairs]).transpose()
face_odd = matrix(QQ, [basis_vector(8, left) - basis_vector(8, right)
                       for left, right in face_pairs]).transpose()
check("face_even_and_odd_bases_are_eigenbases",
      A * face_even == face_even and A * face_odd == -face_odd)


# ---------------------------------------------------------------------------
# 2. Actual level-prime Brandt involution
# ---------------------------------------------------------------------------

module = BrandtModule(167)
B = matrix(QQ, module.hecke_matrix(2))
W = matrix(QQ, module.hecke_matrix(167))
I15 = identity_matrix(QQ, 15)

check("brandt_dimension_fifteen", B.nrows() == 15)
check("brandt_sheet_map_is_involutive", W^2 == I15)
check("brandt_sheet_map_commutes_with_B2", W * B == B * W)

brandt_permutation = []
for column in range(15):
    support = [row for row in range(15) if W[row, column] != 0]
    check("brandt_W_column_%02d_is_permutation" % column,
          len(support) == 1 and W[support[0], column] == 1)
    brandt_permutation.append(support[0])

brandt_fixed = [index for index in range(15)
                if brandt_permutation[index] == index]
brandt_pairs = [(index, brandt_permutation[index])
                for index in range(15)
                if index < brandt_permutation[index]]
check("brandt_has_eleven_fixed_cells", len(brandt_fixed) == 11)
check("brandt_has_two_swapped_pairs", brandt_pairs == [(4, 6), (7, 8)])
check("brandt_parity_multiplicities_are_thirteen_and_two",
      (W - I15).right_kernel().dimension() == 13 and
      (W + I15).right_kernel().dimension() == 2)

brandt_odd = matrix(QQ, [
    basis_vector(15, left) - basis_vector(15, right)
    for left, right in brandt_pairs
]).transpose()
check("brandt_odd_basis_is_W_odd", W * brandt_odd == -brandt_odd)
check("brandt_odd_sector_is_golden",
      (B^2 + B - I15) * brandt_odd == zero_matrix(QQ, 15, 2) and
      brandt_odd.rank() == 2)


# ---------------------------------------------------------------------------
# 3. Rank obstruction and an exact maximal-rank witness
# ---------------------------------------------------------------------------

face_plus_dimension = (A - I8).right_kernel().dimension()
face_minus_dimension = (A + I8).right_kernel().dimension()
brandt_plus_dimension = (W - I15).right_kernel().dimension()
brandt_minus_dimension = (W + I15).right_kernel().dimension()

rank_upper_bound = (
    min(face_plus_dimension, brandt_plus_dimension) +
    min(face_minus_dimension, brandt_minus_dimension)
)
odd_kernel_lower_bound = face_minus_dimension - brandt_minus_dimension
hom_dimension = (
    face_plus_dimension * brandt_plus_dimension +
    face_minus_dimension * brandt_minus_dimension
)

check("equivariant_rank_upper_bound_is_six", rank_upper_bound == 6)
check("odd_kernel_dimension_is_at_least_two", odd_kernel_lower_bound == 2)
check("intertwiner_space_dimension_is_sixty", hom_dimension == 60)

# Use an adapted even basis so that the constant function on all eight faces
# maps to the Brandt photon.  Three remaining even contrasts map to independent
# W-fixed cells.  Two odd differences map to the golden sector, while the
# remaining two odd differences are killed.
face_constant = vector(QQ, [1] * 8)
face_even_adapted = matrix(QQ, [
    face_constant,
    face_even.column(0) - face_even.column(3),
    face_even.column(1) - face_even.column(3),
    face_even.column(2) - face_even.column(3),
]).transpose()
domain_basis = block_matrix(QQ, [[face_even_adapted, face_odd]])
check("adapted_face_parity_basis_is_invertible", domain_basis.rank() == 8)

photon = vector(QQ, [1] * 15)
brandt_even_targets = matrix(QQ, [
    photon,
    basis_vector(15, brandt_fixed[0]),
    basis_vector(15, brandt_fixed[1]),
    basis_vector(15, brandt_fixed[2]),
]).transpose()
zero_odd_targets = zero_matrix(QQ, 15, 2)
target_basis = block_matrix(QQ, [[
    brandt_even_targets, brandt_odd, zero_odd_targets
]])
intertwiner = target_basis * domain_basis.inverse()

check("explicit_map_intertwines_sheet_involutions",
      W * intertwiner == intertwiner * A)
check("explicit_intertwiner_reaches_rank_six",
      intertwiner.rank() == rank_upper_bound)
check("explicit_map_has_two_dimensional_kernel",
      intertwiner.right_kernel().dimension() == 2)
check("kernel_is_entirely_face_odd",
      A * intertwiner.right_kernel().basis_matrix().transpose() ==
      -intertwiner.right_kernel().basis_matrix().transpose())
check("odd_image_is_exactly_golden_sector",
      (intertwiner * face_odd).column_space() == brandt_odd.column_space())
check("even_image_has_dimension_four",
      (intertwiner * face_even).rank() == 4)
check("constant_face_mode_maps_to_Brandt_photon",
      intertwiner * face_constant == photon)
check("row_sum_Ward_zero_mode_is_respected",
      (3 * I15 - B) * intertwiner * face_constant == zero_vector(QQ, 15))

# On the selected two-dimensional odd quotient the map also intertwines the
# dynamics.  The induced matrix is the actual golden factor of B_2(167).
selected_face_odd = face_odd.matrix_from_columns([0, 1])
selected_image = intertwiner * selected_face_odd
B_on_selected_odd = selected_image.solve_right(B * selected_image)
x = polygen(QQ, "x")
check("selected_odd_quotient_maps_isomorphically_to_golden_sector",
      selected_image.column_space() == brandt_odd.column_space())
check("induced_odd_dynamics_is_exact_golden_factor",
      B_on_selected_odd == matrix(QQ, [[0, -1], [-1, -1]]) and
      B_on_selected_odd.charpoly() == x^2 + x - 1)

# Confirm the general obstruction directly: the odd block of every solution
# to W X = X A has at most rank two.  The linear equation has the predicted
# sixty-dimensional solution space.
equations = []
for row in range(15):
    for column in range(8):
        equation = [QQ(0)] * (15 * 8)
        for middle in range(15):
            equation[middle * 8 + column] += W[row, middle]
        for middle in range(8):
            equation[row * 8 + middle] -= A[middle, column]
        equations.append(equation)
constraint_matrix = matrix(QQ, equations)
check("direct_intertwiner_solution_dimension_is_sixty",
      constraint_matrix.right_kernel().dimension() == hom_dimension)


payload = {
    "receipt": "187_turok_face_brandt_intertwiner",
    "dimensions": {
        "geometric_face_space": 8,
        "brandt_space": 15,
        "geometric_parity": {"even": 4, "odd": 4},
        "brandt_parity": {"even": 13, "odd": 2},
        "brandt_fixed_cells_zero_based": brandt_fixed,
        "brandt_swapped_pairs_zero_based": brandt_pairs,
    },
    "theorem": {
        "equation": "W I = I A",
        "maximum_possible_rank": rank_upper_bound,
        "minimum_kernel_dimension": 8 - rank_upper_bound,
        "minimum_odd_kernel_dimension": odd_kernel_lower_bound,
        "intertwiner_space_dimension": hom_dimension,
        "injective_intertwiner_exists": False,
    },
    "witness": {
        "rank": intertwiner.rank(),
        "kernel_dimension": intertwiner.right_kernel().dimension(),
        "even_image_dimension": (intertwiner * face_even).rank(),
        "odd_image_dimension": (intertwiner * face_odd).rank(),
        "odd_image": "the two-dimensional golden W-odd sector",
        "constant_face_image": "the Brandt photon vector",
        "induced_odd_dynamics": str(B_on_selected_odd),
        "induced_odd_characteristic_polynomial": str(
            B_on_selected_odd.charpoly()
        ),
        "matrix": [list(row) for row in intertwiner.rows()],
    },
    "interpretation_boundary": {
        "exact": (
            "parity multiplicities, non-injectivity, rank-six bound, and an "
            "explicit maximal intertwiner whose odd image is golden"
        ),
        "required_next": (
            "a physical rule selecting a two-dimensional quotient of the four "
            "geometric antipode-odd face modes"
        ),
        "not_derived": (
            "a canonical channel selection, physical CPT, continuum angular "
            "harmonics, a null metric, or a boundary action"
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "187_turok_face_brandt_intertwiner.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "geometric_parity": payload["dimensions"]["geometric_parity"],
    "brandt_parity": payload["dimensions"]["brandt_parity"],
    "maximum_rank": rank_upper_bound,
    "witness_rank": intertwiner.rank(),
    "odd_image": payload["witness"]["odd_image"],
    "required_next": payload["interpretation_boundary"]["required_next"],
    "output": str(output_path),
}, indent=2, default=str))
