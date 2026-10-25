"""Receipt 348: the golden jitterbug adds one exact matching operator.

The cuboctahedron and the golden icosahedron are evaluated on the same twelve
labelled Fuller-jitterbug vertices.  Their nearest-neighbour adjacency
matrices satisfy the exact operator identity

    A_ico = A_cubo + P,

where ``P`` is a fixed-point-free symmetric permutation involution (six
disjoint edges).  Consequently their combinatorial Laplacians satisfy

    L_ico = L_cubo + (I - P),

and the extra term is the matching Dirichlet form

    f^T (I-P) f = sum_{six matching edges {i,j}} (f_i-f_j)^2 >= 0.

This is an actual operator/energy consumer of the degree jump 4 -> 5, rather
than merely the numerical ratio 5/4.  It is still only a twelve-vertex
geometric identity: no map here identifies this matching energy with the
Brandt/Eichler or Polya energy.  The q=2 comparison value 5q=10 is not used
and is not asserted to be the actual B_2(167) golden trace square.

The receipt also checks the natural degree-one spherical consumer.  The eight
octant normals and twenty oriented icosahedral face normals are both uniform
tight frames with second moment I/3, so their linear-mode sampling spaces are
canonically isometric after probability normalization.  Consistent oriented
or unoriented counting gives 20/8 = 10/4 = 5/2, however, not 5/4.  Moreover
the corresponding shell adjacencies act on their linear modes by 2 and
sqrt(5), respectively.  Thus 5/4 does not survive as the degree-one operator
normalization; it belongs separately to the constant adjacency degrees 5/4.

There is nevertheless a sharper octant consumer.  The twelve cuboctahedral
vertices are the edges of the cube whose eight vertices label the triangular
faces.  If H is the unsigned cube vertex-edge incidence matrix and C is the
cube adjacency, then the golden matching correction pulls back exactly as

    H (I-P) H^T = (9I-C^2)/2.

This kills the constant photon and the cubic sign mode, and acts by 4 on the
six intermediate cube harmonics.  Restricted to the receipt-188 selected
wave c+a(x-y)+b(y-z), its energy divided by 32 is precisely the A2 form
2a^2-2ab+2b^2 computed in ``OctantUniformQuotient.lean``.  This is a genuine
finite operator/measure connection.  Selection of that two-dimensional
quotient and transport to the all-level continuum problem remain separate.
"""

from pathlib import Path
import hashlib
import itertools
import json

from sage.all import *


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
output = source.parent / "_out" / "348_jitterbug_matching_operator.json"
output.parent.mkdir(exist_ok=True)

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


K = QuadraticField(5, "sqrt5")
sqrt5 = K.gen()
phi = (1 + sqrt5) / 2


def vertices(parameter):
    result = []
    for a, b in itertools.product((1, -1), repeat=2):
        result.extend([
            vector(K, (a, b * parameter, 0)),
            vector(K, (0, a, b * parameter)),
            vector(K, (b * parameter, 0, a)),
        ])
    return result


def nearest_neighbour_adjacency(parameter):
    points = vertices(parameter)
    distances = {
        (i, j): (points[i] - points[j]) * (points[i] - points[j])
        for i, j in itertools.combinations(range(12), 2)
    }
    minimum = min(distances.values(), key=RR)
    adjacency = matrix(QQ, 12, 12)
    for (i, j), distance in distances.items():
        if distance == minimum:
            adjacency[i, j] = 1
            adjacency[j, i] = 1
    return adjacency, minimum


A_cubo, cubo_edge_square = nearest_neighbour_adjacency(K(1))
A_ico, ico_edge_square = nearest_neighbour_adjacency(phi)
I = identity_matrix(QQ, 12)
ones = vector(QQ, [1] * 12)

check("cuboctahedron_is_four_regular", A_cubo * ones == 4 * ones)
check("icosahedron_is_five_regular", A_ico * ones == 5 * ones)
check("cuboctahedron_has_twenty_four_edges", sum(A_cubo.list()) / 2 == 24)
check("icosahedron_has_thirty_edges", sum(A_ico.list()) / 2 == 30)

P = A_ico - A_cubo
matching_edges = [
    (i, j) for i, j in itertools.combinations(range(12), 2)
    if P[i, j] == 1
]

check("golden_edges_contain_all_cuboctahedral_edges",
      all(A_cubo[i, j] <= A_ico[i, j] for i in range(12) for j in range(12)))
check("golden_endpoint_adds_six_edges", len(matching_edges) == 6)
check("added_operator_is_symmetric", P == P.transpose())
check("added_operator_is_zero_diagonal", P.trace() == 0)
check("added_operator_is_one_regular", P * ones == ones)
check("added_operator_is_an_involution", P * P == I)
check("added_edges_are_a_perfect_matching",
      sorted(i for edge in matching_edges for i in edge) == list(range(12)))
check("icosa_adjacency_is_cubo_plus_matching", A_ico == A_cubo + P)

L_cubo = 4 * I - A_cubo
L_ico = 5 * I - A_ico
L_matching = I - P
check("icosa_laplacian_is_cubo_plus_matching",
      L_ico == L_cubo + L_matching)
check("matching_laplacian_kills_constants", L_matching * ones == 0)

# Polynomial identity in twelve independent coordinates.  This is exact over
# QQ and therefore certifies both the quadratic-form decomposition and the
# manifest sum-of-squares expression for the added energy.
R = PolynomialRing(QQ, ["f%d" % i for i in range(12)])
f = vector(R, R.gens())
matching_square_sum = sum((f[i] - f[j]) ** 2 for i, j in matching_edges)
matching_quadratic = f * (L_matching * f)
cubo_quadratic = f * (L_cubo * f)
ico_quadratic = f * (L_ico * f)

check("matching_quadratic_is_six_edge_square_sum",
      matching_quadratic == matching_square_sum)
check("icosa_energy_is_cubo_energy_plus_matching_energy",
      ico_quadratic == cubo_quadratic + matching_square_sum)

# The ratio 5/4 is exactly the adjacency eigenvalue ratio on the common
# constant mode.  It is not a Laplacian spectral ratio: both Laplacians kill
# that mode.
check("constant_adjacency_ratio_is_five_fourths",
      QQ((A_ico * ones)[0]) / (A_cubo * ones)[0] == QQ(5) / 4)
check("both_laplacians_kill_the_constant_mode",
      L_cubo * ones == 0 and L_ico * ones == 0)

# The matching is not a symmetry of the cuboctahedral adjacency.  Thus the
# identity is an additive positive correction, not a simultaneous spectral
# decomposition or a scalar rescaling.
check("matching_does_not_commute_with_cubo_adjacency",
      A_cubo * P != P * A_cubo)
check("matching_correction_is_not_scalar_rescaling",
      A_ico != QQ(5) / 4 * A_cubo)


# ---------------------------------------------------------------------------
# Consistently oriented spherical measures and the degree-one sampling map
# ---------------------------------------------------------------------------

# Octahedral face normals: all eight signed coordinate diagonals.  It is
# enough to store v*v^T/(v.v), avoiding an artificial square-root extension.
octant_normals = [
    vector(QQ, signs)
    for signs in itertools.product((1, -1), repeat=3)
]


def unit_second_moment(vectors):
    return sum(
        (v.column() * v.row()) / (v * v)
        for v in vectors
    ) / len(vectors)


check("eight_octant_normals_have_second_moment_one_third",
      unit_second_moment(octant_normals) == QQ(1) / 3 * identity_matrix(QQ, 3))

# The twenty oriented icosahedral faces are the 3-cliques of A_ico.  Their
# vertex sums point along the outward spherical face normals; antipodal faces
# produce opposite sums.
ico_points = vertices(phi)
ico_faces = [
    face for face in itertools.combinations(range(12), 3)
    if all(A_ico[i, j] == 1 for i, j in itertools.combinations(face, 2))
]
ico_face_normals = [sum((ico_points[i] for i in face), vector(K, [0, 0, 0]))
                    for face in ico_faces]
check("icosahedron_has_twenty_oriented_faces", len(ico_faces) == 20)
check("twenty_icosa_face_normals_have_second_moment_one_third",
      unit_second_moment(ico_face_normals) == QQ(1) / 3 * identity_matrix(K, 3))

octant_antipodal_pairs = len(octant_normals) // 2
icosa_antipodal_pairs = len(ico_face_normals) // 2
check("consistent_oriented_face_ratio_is_five_halves",
      QQ(len(ico_face_normals)) / len(octant_normals) == QQ(5) / 2)
check("consistent_unoriented_pair_ratio_is_five_halves",
      QQ(icosa_antipodal_pairs) / octant_antipodal_pairs == QQ(5) / 2)
check("ten_pairs_over_eight_oriented_octants_is_mixed_five_fourths",
      QQ(icosa_antipodal_pairs) / len(octant_normals) == QQ(5) / 4)

# On the vertex-shell linear sampling spaces, adjacency acts by different
# scalars.  Hence their tight-frame isometry is not an unscaled adjacency
# intertwiner, and 5/4 is not the degree-one spectral normalization.
X_cubo = matrix(K, vertices(K(1)))
X_ico = matrix(K, ico_points)
check("cubo_adjacency_linear_mode_eigenvalue_two",
      A_cubo * X_cubo == 2 * X_cubo)
check("icosa_adjacency_linear_mode_eigenvalue_sqrt_five",
      A_ico * X_ico == sqrt5 * X_ico)
check("linear_mode_adjacency_ratio_is_not_five_fourths",
      sqrt5 / 2 != QQ(5) / 4)
check("normalized_linear_mode_adjacency_ratio_is_not_five_fourths",
      (sqrt5 / 5) / (QQ(2) / 4) != QQ(5) / 4)

# The face-normal graphs make the same point without changing geometric
# carriers: octahedral faces form the cube graph, while icosahedral faces form
# the dodecahedral dual graph.  Both are degree three.  Their degree-one
# harmonic eigenvalues are 1 and sqrt(5), so the tight-frame isometry does not
# intertwine the raw face-adjacency operators.
A_octant_faces = matrix(QQ, len(octant_normals), len(octant_normals),
    lambda i, j: int(i != j and sum(
        octant_normals[i][k] != octant_normals[j][k] for k in range(3)) == 1))
A_icosa_faces = matrix(QQ, len(ico_faces), len(ico_faces),
    lambda i, j: int(i != j and len(set(ico_faces[i]).intersection(ico_faces[j])) == 2))
X_octant_faces = matrix(K, octant_normals)
X_icosa_faces = matrix(K, ico_face_normals)
octant_face_ones = vector(QQ, [1] * len(octant_normals))
icosa_face_ones = vector(QQ, [1] * len(ico_faces))

check("octant_face_graph_is_degree_three",
      A_octant_faces * octant_face_ones == 3 * octant_face_ones)
check("icosa_face_dual_graph_is_degree_three",
      A_icosa_faces * icosa_face_ones == 3 * icosa_face_ones)
check("octant_face_linear_mode_eigenvalue_one",
      A_octant_faces * X_octant_faces == X_octant_faces)
check("icosa_face_linear_mode_eigenvalue_sqrt_five",
      A_icosa_faces * X_icosa_faces == sqrt5 * X_icosa_faces)
check("face_linear_mode_operator_ratio_is_not_five_fourths",
      sqrt5 != QQ(5) / 4)


# ---------------------------------------------------------------------------
# The cube-incidence pullback consumes the matching energy on octant modes
# ---------------------------------------------------------------------------

# A cuboctahedral vertex has one zero coordinate and is incident to the two
# signed octant faces agreeing with its two nonzero signs.  Thus H is exactly
# the unsigned vertex-edge incidence matrix of the cube.
H = matrix(QQ, len(octant_normals), 12,
    lambda i, j: int(all(
        vertices(K(1))[j][k] == 0 or
        octant_normals[i][k] == vertices(K(1))[j][k]
        for k in range(3))))
I_octant = identity_matrix(QQ, len(octant_normals))
check("cube_incidence_has_three_edges_at_each_octant",
      H * ones == 3 * octant_face_ones)
check("cube_incidence_has_two_ends_at_each_cubo_vertex",
      H.transpose() * octant_face_ones == 2 * ones)
check("cubo_graph_is_cube_line_graph",
      H.transpose() * H == 2 * I + A_cubo)
check("cube_incidence_recovers_face_adjacency",
      H * H.transpose() == 3 * I_octant + A_octant_faces)

matching_face_pullback = H * L_matching * H.transpose()
check("matching_pullback_is_cube_spectral_projector",
      matching_face_pullback ==
        (9 * I_octant - A_octant_faces ** 2) / 2)
check("matching_pullback_kills_photon",
      matching_face_pullback * octant_face_ones == 0)
check("matching_pullback_acts_by_four_on_linear_modes",
      matching_face_pullback * X_octant_faces == 4 * X_octant_faces)

# The two-dimensional selected quotient is exactly the A2 metric from
# OctantUniformQuotient.lean.  The equality includes the probability weight
# 1/8 on octants and the factor 4 from the pulled-back matching projector.
S = PolynomialRing(QQ, names=("c", "a", "b"))
c, a, b = S.gens()
selected_wave = vector(S, [
    c + a * (v[0] - v[1]) + b * (v[1] - v[2])
    for v in octant_normals
])
a2_norm = 2 * a ** 2 - 2 * a * b + 2 * b ** 2
check("uniform_selected_wave_norm_is_photon_plus_A2",
      (selected_wave * selected_wave) / 8 == c ** 2 + a2_norm)
check("matching_selected_wave_energy_is_thirty_two_A2",
      selected_wave * (matching_face_pullback * selected_wave) == 32 * a2_norm)
check("normalized_matching_energy_is_exact_A2",
      (selected_wave * (matching_face_pullback * selected_wave)) / 32 == a2_norm)

payload = {
    "receipt": "348_jitterbug_matching_operator",
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "checks_passed": sum(item["passed"] for item in checks),
    "checks_total": len(checks),
    "cubo_edge_square": str(cubo_edge_square),
    "icosa_edge_square": str(ico_edge_square),
    "matching_edges": [list(edge) for edge in matching_edges],
    "operator_identity": "A_ico = A_cubo + P",
    "laplacian_identity": "L_ico = L_cubo + (I-P)",
    "energy_identity": "f^T L_ico f = f^T L_cubo f + sum_matching (f_i-f_j)^2",
    "octant_matching_pullback": {
        "identity": "H(I-P)H^T = (9I-C^2)/2",
        "spectrum": "0 with multiplicity 2; 4 with multiplicity 6",
        "kernel_modes": "constant and cubic sign mode",
        "selected_wave": "c+a(x-y)+b(y-z)",
        "selected_energy": "wave^T H(I-P)H^T wave = 32*(2a^2-2ab+2b^2)",
        "normalized_selected_energy": "A2 norm 2a^2-2ab+2b^2",
    },
    "spherical_linear_sampling": {
        "octant_oriented_count": int(len(octant_normals)),
        "icosa_oriented_face_count": int(len(ico_face_normals)),
        "octant_antipodal_pairs": int(octant_antipodal_pairs),
        "icosa_antipodal_pairs": int(icosa_antipodal_pairs),
        "second_moment_both": "I/3",
        "consistent_count_ratio": "5/2",
        "mixed_count_ratio_10_over_8": "5/4",
        "cubo_linear_adjacency_eigenvalue": "2",
        "icosa_linear_adjacency_eigenvalue": "sqrt(5)",
        "octant_face_graph_degree": int(3),
        "icosa_face_dual_graph_degree": int(3),
        "octant_face_linear_eigenvalue": "1",
        "icosa_face_linear_eigenvalue": "sqrt(5)",
    },
    "boundary": (
        "Exact finite geometric operator and tight-frame identities only; no "
        "Brandt/Eichler/Polya intertwiner is supplied. Consistent face normalization "
        "gives 5/2 rather than 5/4, and 5q=10 is not an actual B2 golden trace square."
    ),
    "checks": checks,
}
output.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")

print("%d/%d exact checks passed" % (payload["checks_passed"], payload["checks_total"]))
print("wrote", output)
