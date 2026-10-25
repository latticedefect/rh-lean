"""Receipt 184: an embedded matter tetrahedron rides the jitterbug.

This receipt makes a precise version of the phrase "tetrahedron jitterbug"
without identifying a four-vertex tetrahedron with a stage of the full
twelve-vertex Fuller family.

THEOREM/COMPUTATION LAYER
-------------------------
Choose three continuously labelled vertices of

    v(t) = {(+-1,+-t,0) and cyclic permutations}

and adjoin the cell centre.  At the cuboctahedral saddle t=1 these four
points are exactly the E8 A2 matter tetrahedron.  Along the jitterbug all six
squared edge lengths have the same first derivative at t=1, so the embedded
tetrahedron remains regular to first order.  Its anisotropy is exactly
(t-1)^2 and therefore begins at second order.

The negative golden B2 mode is linearly dark, while its Hadamard square exits
with positive compression coefficient 2*lambda^2.  Coupling that coefficient
as a positive pressure times the tetrahedral volume gives an exact initial
gradient-flow direction tdot < 0.

CONSTITUTIVE BOUNDARY
---------------------
The pressure coupling F_int = p V_tet and the positive mobility M are a
constitutive choice.  They are not derived from the Brandt operator.  The
receipt proves the resulting sign and golden rate ratio.  It also proves that
the displayed t in [0,1] cannot itself produce a singularity: the embedded
tetrahedral volume remains at least 1/6.  Terminal collapse therefore needs
the thesis's post-octahedral continuation or an explicit surgery variable.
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


def basis_vector(index, n=15, ring=QQ):
    return vector(ring, [1 if j == index else 0 for j in range(n)])


def exact_ollivier_curvatures(adjacency):
    """Exact non-lazy W1 Ollivier curvature in the thesis convention."""
    size = adjacency.nrows()
    edges = [
        (i, j) for i in range(size) for j in range(i + 1, size)
        if adjacency[i, j] != 0 or adjacency[j, i] != 0
    ]
    graph = Graph([list(range(size)), edges], format="vertices_and_edges")
    transition = adjacency / 3
    distances = {
        (i, j): (0 if i == j else graph.distance(i, j))
        for i in range(size) for j in range(size)
    }
    curvatures = {}
    for i, j in edges:
        left_support = [k for k in range(size) if transition[i, k] != 0]
        right_support = [k for k in range(size) if transition[j, k] != 0]
        program = MixedIntegerLinearProgram(maximization=False, solver="PPL")
        transport = program.new_variable(real=True, nonnegative=True)
        program.set_objective(sum(
            distances[(a, b)] * transport[a, b]
            for a in left_support for b in right_support
        ))
        for a in left_support:
            program.add_constraint(sum(transport[a, b] for b in right_support)
                                   == transition[i, a])
        for b in right_support:
            program.add_constraint(sum(transport[a, b] for a in left_support)
                                   == transition[j, b])
        program.solve()
        curvatures[(i, j)] = 1 - QQ(program.get_objective_value())
    return edges, curvatures


# ---------------------------------------------------------------------------
# 1. The four-point matter unit embedded in the twelve-point jitterbug
# ---------------------------------------------------------------------------

Rt.<t> = PolynomialRing(QQ)


def jitterbug_vertices(parameter):
    vertices = []
    for first, second, unused in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        for sign_first in [1, -1]:
            for sign_second in [1, -1]:
                vertex = [Rt(0)] * 3
                vertex[first] = Rt(sign_first)
                vertex[second] = Rt(sign_second) * parameter
                vertices.append(vector(Rt, vertex))
    return vertices


origin = vector(Rt, [0, 0, 0])
r1 = vector(Rt, [1, t, 0])
r2 = vector(Rt, [t, 0, 1])
r3 = vector(Rt, [0, 1, t])
outer = [r1, r2, r3]
tetrahedron = [origin] + outer
jitterbug = jitterbug_vertices(t)

check("three_outer_vertices_belong_to_full_jitterbug",
      all(vertex in jitterbug for vertex in outer))
check("full_jitterbug_has_twelve_labelled_vertices",
      len(jitterbug) == 12)


def squared_distance(left, right):
    delta = left - right
    return delta * delta


radial_edge_squares = [squared_distance(origin, vertex) for vertex in outer]
face_edge_squares = [
    squared_distance(r1, r2),
    squared_distance(r1, r3),
    squared_distance(r2, r3),
]
R2 = 1 + t^2
F2 = 2 * (t^2 - t + 1)

check("three_radial_edges_have_R2_1_plus_t2",
      radial_edge_squares == [R2] * 3)
check("three_face_edges_have_F2_2_t2_minus_t_plus_1",
      face_edge_squares == [F2] * 3)
check("tetrahedral_edge_anisotropy_is_second_order",
      F2 - R2 == (t - 1)^2)
check("matter_tetrahedron_is_regular_at_cuboctahedral_saddle",
      [value(t=1) for value in radial_edge_squares + face_edge_squares]
      == [2] * 6)
check("all_six_edges_have_same_first_tangent_at_saddle",
      [value.derivative(t)(t=1)
       for value in radial_edge_squares + face_edge_squares] == [2] * 6)
check("regularity_breaks_only_at_second_order",
      (F2 - R2)(t=1) == 0 and
      (F2 - R2).derivative(t)(t=1) == 0 and
      (F2 - R2).derivative(t, 2)(t=1) == 2)

# At t=1 the three noncentral vertices are norm-two roots with pairwise
# inner product +1, exactly the thesis's E8 A2 matter unit.
outer_at_one = [vector(QQ, [entry(t=1) for entry in vertex])
                for vertex in outer]
check("outer_vertices_are_norm_two_at_t1",
      all(vertex * vertex == 2 for vertex in outer_at_one))
check("outer_vertices_have_pairwise_inner_product_plus_one_at_t1",
      all(outer_at_one[i] * outer_at_one[j] == 1
          for i in range(3) for j in range(i + 1, 3)))

# The signed determinant is -(1+t^3).  For 0<=t<=1 the Euclidean volume is
# V=(1+t^3)/6.  Work polynomially with V and its square.
coordinate_matrix = matrix(Rt, outer).transpose()
signed_six_volume = coordinate_matrix.det()
volume = (1 + t^3) / 6
check("signed_six_volume_is_minus_1_plus_t3",
      signed_six_volume == -(1 + t^3))
check("volume_at_saddle_is_regular_tetrahedron_value",
      volume(t=1) == QQ(1) / 3)
check("volume_at_octahedral_endpoint_is_nonzero",
      volume(t=0) == QQ(1) / 6)
check("volume_tangent_at_saddle_is_one_half",
      volume.derivative(t)(t=1) == QQ(1) / 2)

# This is not a special-face accident.  Enumerate the triangular faces of the
# t=1 cuboctahedron as nearest-neighbour 3-cliques.  Each of the eight faces,
# together with the origin, obeys the same edge and volume identities.
jitterbug_at_one = [
    vector(QQ, [entry(t=1) for entry in vertex]) for vertex in jitterbug
]
triangular_faces = []
for i in range(12):
    for j in range(i + 1, 12):
        for k in range(j + 1, 12):
            pairs = [(i, j), (i, k), (j, k)]
            if all(squared_distance(jitterbug_at_one[a],
                                    jitterbug_at_one[b]) == 2
                   for a, b in pairs):
                triangular_faces.append((i, j, k))

check("cuboctahedron_has_eight_nearest_neighbor_triangular_faces",
      len(triangular_faces) == 8)
check("all_eight_embedded_tetrahedra_have_same_second_order_anisotropy",
      all(
          squared_distance(jitterbug[a], jitterbug[b]) - R2 == (t - 1)^2
          for face in triangular_faces
          for a, b in [(face[0], face[1]),
                       (face[0], face[2]),
                       (face[1], face[2])]
      ))
check("all_eight_embedded_tetrahedra_have_same_first_edge_tangent",
      all(
          squared_distance(jitterbug[a], jitterbug[b]).derivative(t)(t=1) == 2
          for face in triangular_faces
          for a, b in [(face[0], face[1]),
                       (face[0], face[2]),
                       (face[1], face[2])]
      ))
check("all_eight_embedded_tetrahedra_have_volume_1_plus_t3_over_6",
      all(
          matrix(Rt, [jitterbug[index] for index in face]).transpose().det()^2
          == (1 + t^3)^2
          for face in triangular_faces
      ))


# ---------------------------------------------------------------------------
# 2. Exact golden dark mode and its positive quadratic compression load
# ---------------------------------------------------------------------------

module = BrandtModule(167)
B2 = matrix(QQ, module.hecke_matrix(2))
n = B2.nrows()
I15 = identity_matrix(QQ, n)
d1 = basis_vector(4) - basis_vector(6)
d2 = basis_vector(7) - basis_vector(8)
Q1 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
])
Q2 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0,
])
Pout = I15 - Q1^2 - Q2^2
u = basis_vector(3) + basis_vector(5)
v = basis_vector(13)

K.<sqrt5> = QuadraticField(5)
golden = (1 + sqrt5) / 2
lambda_plus = 1 / golden
lambda_minus = -golden


def mode_row(eigenvalue):
    mode = d1.change_ring(K) - eigenvalue * d2.change_ring(K)
    density = vector(K, [entry^2 for entry in mode])
    quadratic_exit = Pout.change_ring(K) * B2.change_ring(K) * density
    expected = 2 * (u.change_ring(K) +
                    eigenvalue^2 * v.change_ring(K))
    check("eigenmode_" + str(eigenvalue),
          B2.change_ring(K) * mode == eigenvalue * mode)
    check("linear_exit_zero_" + str(eigenvalue),
          Pout.change_ring(K) * B2.change_ring(K) * mode == 0)
    check("quadratic_exit_identity_" + str(eigenvalue),
          quadratic_exit == expected)
    return {
        "eigenvalue": str(eigenvalue),
        "linear_exit": "0",
        "quadratic_exit": str(quadratic_exit),
        "compression_coefficient": str(2 * eigenvalue^2),
        "pressure_gradient_at_t1_per_unit_coupling": str(eigenvalue^2),
    }


positive_row = mode_row(lambda_plus)
negative_row = mode_row(lambda_minus)
check("negative_golden_mode_is_compression_dominant",
      lambda_minus^2 > 1 and lambda_plus^2 < 1)
check("negative_to_positive_initial_compression_rate_ratio_is_phi4",
      lambda_minus^2 / lambda_plus^2 == golden^4)

# Constitutive law, stated rather than hidden:
#
#   p_psi = 2 g lambda^2 > 0,
#   F_int(t) = p_psi V(t),
#   tdot = -M dF_int/dt.
#
# At t=1, V'(1)=1/2, hence tdot=-M g lambda^2 < 0 for M,g>0.
pressure_gradient_plus = lambda_plus^2
pressure_gradient_minus = lambda_minus^2
check("positive_pressure_points_toward_jitterbug_contraction",
      pressure_gradient_plus > 0 and pressure_gradient_minus > 0)


# ---------------------------------------------------------------------------
# 3. The compression-dominant mode loads the same seam that Ricci flow shrinks
# ---------------------------------------------------------------------------

metric = diagonal_matrix(QQ, [1 / QQ(weight)
                              for weight in module.monodromy_weights()])
L2 = 3 * I15 - B2
negative_mode = (d1.change_ring(K) -
                 lambda_minus * d2.change_ring(K))
negative_norm = negative_mode * metric.change_ring(K) * negative_mode
negative_energy = (
    negative_mode * metric.change_ring(K) * L2.change_ring(K) * negative_mode
) / negative_norm
check("negative_mode_Dirichlet_energy_is_3_minus_lambda",
      negative_energy == 3 - lambda_minus)

edges2, curvature2 = exact_ollivier_curvatures(B2)
edge_loads = []
for i, j in edges2:
    conductance = metric[i, i] * B2[i, j]
    check("detailed_balance_on_edge_%d_%d" % (i, j),
          conductance == metric[j, j] * B2[j, i])
    edge_loads.append(
        K(conductance) * (negative_mode[i] - negative_mode[j])^2 /
        negative_norm
    )
edge_loads = vector(K, edge_loads)
check("edge_loads_sum_to_Dirichlet_energy",
      sum(edge_loads) == negative_energy)

seam = (7, 8)
seam_index = edges2.index(seam)
seam_load = edge_loads[seam_index]
check("7_8_seam_is_strictly_most_loaded_edge",
      all(seam_load > edge_loads[index]
          for index in range(len(edges2)) if index != seam_index))
check("negative_mode_seam_load_is_1_plus_sqrt5_over_5",
      seam_load == 1 + sqrt5 / 5)

# Use the fixed-total-weight logarithmic convention from the imported exact
# golden-mode receipt.  A large positive load produces a negative edge tangent.
mean_load = (
    sum(B2[i, j] * edge_loads[index]
        for index, (i, j) in enumerate(edges2)) /
    sum(B2[i, j] for i, j in edges2)
)
load_log_tangent = vector(K, [-value + mean_load for value in edge_loads])
check("negative_mode_predicts_7_8_seam_shrink",
      load_log_tangent[seam_index] == -QQ(33) / 40 - 7 * sqrt5 / 40 and
      load_log_tangent[seam_index] < 0)

mean_curvature = (
    sum(B2[i, j] * curvature2[(i, j)] for i, j in edges2) /
    sum(B2[i, j] for i, j in edges2)
)
ricci_log_tangent = {
    edge: mean_curvature - curvature2[edge] for edge in edges2
}
check("exact_initial_mean_curvature_is_minus_3_over_20",
      mean_curvature == -QQ(3) / 20)
check("7_8_seam_curvature_is_plus_one_third",
      curvature2[seam] == QQ(1) / 3)
check("Ricci_flow_also_shrinks_7_8_seam",
      ricci_log_tangent[seam] == -QQ(29) / 60 and
      ricci_log_tangent[seam] < 0)


payload = {
    "receipt": "184_tetrahedron_rides_jitterbug_compression",
    "tiers": {
        "exact": (
            "embedded tetrahedron geometry; golden trapping; quadratic exit; "
            "initial sign and golden rate ratio once the coupling is stated"
        ),
        "constitutive": "F_int=p_psi*V_tet and positive scalar mobility M",
        "not_derived": (
            "the microscopic Brandt-to-jitterbug coupling g, post-octahedral "
            "collapse, Lorentzian lapse, and continuum Einstein limit"
        ),
    },
    "jitterbug": {
        "full_family_vertex_count": 12,
        "triangular_face_count_at_t1": len(triangular_faces),
        "all_eight_faces_share_the_geometry": True,
        "embedded_points": [str(vertex) for vertex in tetrahedron],
        "radial_edge_square": str(R2),
        "face_edge_square": str(F2),
        "face_minus_radial_edge_square": str(F2 - R2),
        "all_edge_square_tangents_at_t1": [
            str(value.derivative(t)(t=1))
            for value in radial_edge_squares + face_edge_squares
        ],
        "volume": str(volume),
        "volume_at_t1": str(volume(t=1)),
        "volume_at_t0": str(volume(t=0)),
        "volume_derivative_at_t1": str(volume.derivative(t)(t=1)),
        "interpretation": (
            "The matter tetrahedron is an embedded four-point subcomplex "
            "riding the twelve-point spacetime jitterbug, not a full-family stage."
        ),
    },
    "golden_modes": {
        "positive": positive_row,
        "negative": negative_row,
        "negative_to_positive_initial_rate_ratio": str(golden^4),
    },
    "conditional_compression_law": {
        "pressure": "p_psi=2*g*lambda^2",
        "interaction_free_energy": "F_int(t)=p_psi*(1+t^3)/6",
        "gradient_flow": "tdot=-M*dF_int/dt",
        "at_t1": "tdot=-M*g*lambda^2 < 0 for M,g>0",
        "negative_golden_mode": "tdot=-M*g*phi^2",
    },
    "exact_seam_test": {
        "edge": [7, 8],
        "negative_mode_dirichlet_energy": str(negative_energy),
        "negative_mode_seam_load": str(seam_load),
        "negative_mode_seam_log_tangent": str(load_log_tangent[seam_index]),
        "initial_mean_Ollivier_curvature": str(mean_curvature),
        "seam_Ollivier_curvature": str(curvature2[seam]),
        "Ricci_seam_log_tangent": str(ricci_log_tangent[seam]),
        "conclusion": (
            "The compression-dominant golden mode and normalized Ollivier-Ricci "
            "flow independently select the same (7,8) seam for contraction."
        ),
    },
    "terminal_boundary": (
        "For 0<=t<=1, V_tet=(1+t^3)/6>=1/6.  The displayed jitterbug "
        "coordinate proves onset of compression but not singular collapse."
    ),
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "184_tetrahedron_rides_jitterbug_compression.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "edge_anisotropy": str(F2 - R2),
    "volume": str(volume),
    "negative_mode_initial_law": "tdot=-M*g*phi^2",
    "rate_ratio_negative_over_positive": str(golden^4),
    "terminal_boundary": payload["terminal_boundary"],
    "output": str(output_path),
}, indent=2, default=str))
