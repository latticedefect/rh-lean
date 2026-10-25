"""Exact endpoint ranks and conditional central-spring propagation, 2026-09-08."""

from sage.all import *
from pathlib import Path
import hashlib
import json
import numpy as np


HERE = Path(__file__).resolve().parent
SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
OUTPUT = HERE / "_out" / "spacetime_endpoint_rank_and_shear_audit.json"
shape_ring = PolynomialRing(QQ, "shape")
shape = shape_ring.gen()
field = shape_ring.fraction_field()
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


def evaluate_matrix(value, parameter):
    return matrix(QQ, value.nrows(), value.ncols(),
                  [entry(shape=parameter) for entry in value.list()])


def outer_product(value):
    return value.column() * value.row()


vertices = []
for first, second in [(0, 1), (1, 2), (2, 0)]:
    for first_sign in [1, -1]:
        for second_sign in [1, -1]:
            entries = [field(0)] * 3
            entries[first] = first_sign
            entries[second] = second_sign * shape
            vertices.append(vector(field, entries))
identity = identity_matrix(field, 3)
coordinates = matrix(field, [[1, shape, 0],
                             [shape, 0, 1],
                             [0, 1, shape]]).transpose()
gram = coordinates.transpose() * coordinates
gram_expected = (1 - shape + shape**2) * identity + shape * ones_matrix(field, 3)
check("tetrahedral_Gram_closed_form", gram == gram_expected)
check("tetrahedral_Gram_determinant", gram.det() == (1 + shape**3)**2)
check("Gram_longitudinal_eigenvalue",
      gram * vector(field, [1, 1, 1]) == (1 + shape)**2 * vector(field, [1, 1, 1]))
for direction in [vector(field, [1, -1, 0]), vector(field, [0, 1, -1])]:
    check("Gram_transverse_eigenvalue_" + str(direction),
          gram * direction == (1 - shape + shape**2) * direction)
check("Gram_transverse_uniform_positive_bound",
      1 - shape + shape**2 == (shape - QQ(1)/2)**2 + QQ(3)/4)
check("octahedral_matter_Gram_is_identity", evaluate_matrix(gram, 0) == identity_matrix(QQ, 3))
check("octahedral_full_vertex_span_has_rank_three",
      evaluate_matrix(matrix(field, vertices), 0).rank() == 3)

moment = sum((outer_product(vertex) for vertex in vertices), zero_matrix(field, 3))
check("full_stencil_second_moment", moment == 4 * (1 + shape**2) * identity)
scalar_principal = moment / 24
check("normalized_scalar_hopping_principal",
      scalar_principal == (1 + shape**2) / 6 * identity)
check("scalar_hopping_remains_rank_three_at_endpoint",
      evaluate_matrix(scalar_principal, 0).det() == QQ(1)/216)

sheet_coordinates = evaluate_matrix(coordinates, -1)
sheet_gram = evaluate_matrix(gram, -1)
check("signed_continuation_matter_sheet_rank_two", sheet_coordinates.rank() == 2)
check("sheet_normal_is_111", sheet_coordinates.transpose() * vector(QQ, [1, 1, 1]) == 0)
check("sheet_Gram_eigenvalues_zero_three_three",
      sheet_gram.charpoly() == sheet_gram.charpoly().parent().gen()
      * (sheet_gram.charpoly().parent().gen() - 3)**2)
sheet_roots = list(sheet_coordinates.columns()) + [-column for column in sheet_coordinates.columns()]
check("sheet_has_six_distinct_norm_two_roots",
      len(set(tuple(root) for root in sheet_roots)) == 6
      and all(root * root == 2 for root in sheet_roots))
check("sheet_triangle_root_sum_zero", sum(sheet_coordinates.columns(), vector(QQ, [0, 0, 0])) == 0)
check("sheet_two_root_Gram_is_A2",
      matrix(QQ, [[sheet_roots[first] * sheet_roots[second] for second in range(2)]
                  for first in range(2)]) == matrix(QQ, [[2, -1], [-1, 2]]))
vertices_positive = evaluate_matrix(matrix(field, vertices), 1)
vertices_negative = evaluate_matrix(matrix(field, vertices), -1)
check("signed_endpoint_has_same_unlabelled_bulk",
      set(tuple(row) for row in vertices_positive.rows())
      == set(tuple(row) for row in vertices_negative.rows()))
check("bulk_remains_rank_three_when_matter_flattens", vertices_negative.rank() == 3)
check("bulk_second_moment_at_sheet_is_eight_identity",
      evaluate_matrix(moment, -1) == 8 * identity_matrix(QQ, 3))

pair_distance_polynomials = set()
for first in range(len(vertices)):
    for second in range(first + 1, len(vertices)):
        delta = vertices[first] - vertices[second]
        pair_distance_polynomials.add(shape_ring(delta * delta))
check("full_pair_distance_classification", pair_distance_polynomials == {
    4, 4 * shape**2, 4 * (1 + shape**2),
    2 * (1 + shape**2 - shape), 2 * (1 + shape**2 + shape),
})
check("contact_switch_polynomial",
      4 * shape**2 - 2 * (1 + shape**2 - shape) == 2 * (shape**2 + shape - 1))
contact_parameter = (AA(5).sqrt() - 1) / 2
check("golden_contact_switch", contact_parameter**2 + contact_parameter == 1)
contact_samples = []
for parameter, expected_edges, expected_components in [
        (AA(3)/4, 24, 1), (contact_parameter, 30, 1), (AA(1)/2, 6, 6)]:
    points = [vector(AA, [entry(shape=parameter) for entry in vertex]) for vertex in vertices]
    pair_distances = {(first, second): (points[first] - points[second]).dot_product(points[first] - points[second])
                      for first in range(12) for second in range(first + 1, 12)}
    minimum = min(pair_distances.values())
    nearest_edges = [edge for edge, distance in pair_distances.items() if distance == minimum]
    nearest_graph = Graph([list(range(12)), nearest_edges], format="vertices_and_edges")
    check("contact_graph_" + str(parameter),
          len(nearest_edges) == expected_edges
          and nearest_graph.connected_components_number() == expected_components)
    contact_samples.append({"shape": str(parameter), "minimum_squared_distance": str(minimum),
                            "edge_count": len(nearest_edges),
                            "components": int(nearest_graph.connected_components_number())})


def acoustic_matrix(direction):
    return sum(((direction * vertex)**2 * outer_product(vertex)
                / (2 * (1 + shape**2)) for vertex in vertices),
               zero_matrix(field, 3))


axis_acoustic = acoustic_matrix(vector(field, [1, 0, 0]))
axis_expected = diagonal_matrix(field, [
    2 * (1 + shape**4) / (1 + shape**2),
    2 * shape**2 / (1 + shape**2),
    2 * shape**2 / (1 + shape**2),
])
check("axis_acoustic_eigenvalues", axis_acoustic == axis_expected)
check("axis_acoustic_determinant",
      axis_acoustic.det() == 8 * shape**4 * (1 + shape**4) / (1 + shape**2)**3)
check("two_axis_shear_modes_vanish_at_octahedron",
      evaluate_matrix(axis_acoustic, 0) == diagonal_matrix(QQ, [2, 0, 0]))
diagonal_acoustic = acoustic_matrix(vector(field, [1, 1, 1])) / 3
diagonal_transverse = 2 * (1 + shape**4) / (3 * (1 + shape**2))
check("body_diagonal_transverse_speed",
      diagonal_acoustic * vector(field, [1, -1, 0])
      == diagonal_transverse * vector(field, [1, -1, 0]))
check("body_diagonal_all_modes_survive_endpoint",
      evaluate_matrix(diagonal_acoustic, 0) == QQ(2)/3 * identity_matrix(QQ, 3))
check("body_diagonal_shear_uniform_positive_bound",
      1 + shape**4 - QQ(1)/2 * (1 + shape**2)
      == (shape**2 - QQ(1)/4)**2 + QQ(7)/16)

strain_rows = []
for vertex in vertices:
    strain_rows.append(vector(field, [
        vertex[0]**2, vertex[1]**2, vertex[2]**2,
        2 * vertex[1] * vertex[2],
        2 * vertex[0] * vertex[2],
        2 * vertex[0] * vertex[1],
    ]))
strain_matrix = sum((outer_product(row) for row in strain_rows),
                   zero_matrix(field, 6)) / (2 * (1 + shape**2))
normal_expected = 2 / (1 + shape**2) * (
    (1 - shape**2 + shape**4) * identity + shape**2 * ones_matrix(field, 3))
check("elastic_normal_block", strain_matrix[:3, :3] == normal_expected)
check("elastic_shear_block",
      strain_matrix[3:, 3:] == 8 * shape**2 / (1 + shape**2) * identity)
check("elastic_normal_shear_decoupling", strain_matrix[:3, 3:] == zero_matrix(field, 3))
check("elastic_normal_block_positive_polynomial",
      1 - shape**2 + shape**4 == (shape**2 - QQ(1)/2)**2 + QQ(3)/4)
check("elastic_rank_falls_from_six_to_three",
      evaluate_matrix(strain_matrix, 1).rank() == 6
      and evaluate_matrix(strain_matrix, 0).rank() == 3)

control_ring = PolynomialRing(QQ, "eta")
eta = control_ring.gen()
regularized_axis = diagonal_matrix(control_ring, [2 + 2*eta, 2*eta, 2*eta])
check("positive_vector_laplacian_regularizes_shear",
      regularized_axis.det() == 8 * eta**2 * (1 + eta))
check("regularization_positive_example",
      all(entry(eta=QQ(1)/10) > 0 for entry in regularized_axis.diagonal()))
check("uniform_displacement_Ward_mode",
      acoustic_matrix(vector(field, [0, 0, 0])) == zero_matrix(field, 3))

time_ring = PolynomialRing(QQ, names=("flow_time", "rate"))
flow_time, rate = time_ring.gens()
time_field = time_ring.fraction_field()
trajectory = time_field(1 / (1 + rate * flow_time))
check("constant_mobility_pressure_trajectory",
      trajectory.derivative(flow_time) == -rate * trajectory**2)
check("pressure_trajectory_starts_at_saddle", trajectory(flow_time=0) == 1)

finite_wave_errors = []
for parameter in [QQ(0), QQ(1)/10, QQ(1)/2, QQ(1), QQ(-1)]:
    numeric_vertices = np.array(evaluate_matrix(matrix(field, vertices), parameter), dtype=float)
    for direction in [(1, 0, 0), (1, 1, 0), (1, 1, 1)]:
        numeric_direction = np.array(direction, dtype=float)
        numeric_direction /= np.linalg.norm(numeric_direction)
        wave_number = 1e-4
        dynamic = np.zeros((3, 3))
        for vertex in numeric_vertices:
            phase = wave_number * np.dot(numeric_direction, vertex)
            dynamic += 2 * np.sin(phase/2)**2 * np.outer(vertex, vertex) / np.dot(vertex, vertex)
        exact_direction = vector(field, direction)
        expected = evaluate_matrix(acoustic_matrix(exact_direction), parameter) / (exact_direction * exact_direction)
        error = float(np.max(np.abs(dynamic / wave_number**2 - np.array(expected, dtype=float))))
        finite_wave_errors.append({"shape": str(parameter), "direction": direction, "error": error})
check("finite_wave_symbol_matches_quadratic_principal",
      max(row["error"] for row in finite_wave_errors) < 1e-7)

payload = {
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "source_receipts": [
        "04_substrate/sage/184_tetrahedron_rides_jitterbug_compression.sage",
        "11_qm_brandt_arithmetic/sage/11_gravitational_waves_phonons.sage",
    ],
    "tetrahedral_Gram": str(gram),
    "tetrahedral_determinant": str(gram.det()),
    "full_second_moment": str(moment),
    "scalar_principal": str(scalar_principal),
    "contact_switch": {
        "parameter": "1/phi = (sqrt(5)-1)/2",
        "minimum_pair_distance_squared_on_0_1": "min(4*t^2,2*(1+t^2-t))",
        "samples": contact_samples,
        "scope": "Finite nearest-distance graph, not a proof of global packing failure or a selected hopping rule.",
    },
    "axis_acoustic": str(axis_acoustic),
    "axis_acoustic_determinant": str(axis_acoustic.det()),
    "body_diagonal_transverse_speed_squared": str(diagonal_transverse),
    "strain_energy_matrix": str(strain_matrix),
    "signed_sheet": {
        "parameter": -1,
        "matter_rank": int(sheet_coordinates.rank()),
        "bulk_rank": int(vertices_negative.rank()),
        "normal": [1, 1, 1],
        "root_Gram": [[2, -1], [-1, 2]],
        "bulk_geometry_same_as_positive_one": True,
    },
    "pressure_trajectory": str(trajectory),
    "finite_wave_errors": finite_wave_errors,
    "assumptions": [
        "Frozen local jitterbug neighbor stencil; global tiling is not constructed.",
        "Central, unprestressed, unit spring stiffness and unit inertial mass.",
        "Twelve labels retained at coincident octahedral vertices.",
        "Positive pressure coupling and bounded mobility do not reach t=0 in finite flow time.",
        "Signed t=-1 continuation is kinematic, not selected by the pressure trajectory.",
    ],
    "status": {
        "geometry": "Matter and bulk remain spatial rank three at t=0.",
        "propagation": "Central-spring strong ellipticity fails at t=0, not all propagation.",
        "sheet": "An A2 matter sheet exists at t=-1 but the bulk stays three-dimensional.",
        "not_derived": "Packing failure, sheet selection, causal metric, horizon, Turok boundary matching.",
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
}
OUTPUT.parent.mkdir(exist_ok=True)
OUTPUT.write_text(json.dumps(payload, indent=2, default=str) + "\n")
print(json.dumps({"checks": len(checks), "all_pass": payload["all_pass"],
                  "output": str(OUTPUT)}, indent=2))
