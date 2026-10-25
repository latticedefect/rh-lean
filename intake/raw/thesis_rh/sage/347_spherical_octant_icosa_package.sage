"""Receipt 347: spherical octant / icosahedron / q=2 package.

This receipt separates two layers.

EXACT GEOMETRY AND ALGEBRA
--------------------------
* The radial image of an octahedral face is a spherical triangle with three
  right angles.  Its Girard excess is pi/2, hence it is one of eight equal
  octants of the unit sphere.
* A regular icosahedron has 20 spherical triangular faces.  Five meet at each
  vertex, so every spherical face angle is 2*pi/5 and every face has area
  pi/5.  Central inversion pairs the faces into 10 antipodal pairs, each of
  total area 2*pi/5.
* Consequently

      (octant area)/(icosahedral antipodal-pair area)
        = (pi/2)/(2*pi/5) = 5/4 = 10/8.

* In the Fuller coordinate family the golden icosahedron has nearest-neighbour
  degree 5 and the cuboctahedron has degree 4, giving the same ratio 5/4.
* At Hecke q=2 the three comparison squares are 4q=8, (q+1)^2=9,
  and 5q=10.  The last identity comes from
  (phi + phi^(-1))^2=5 for the comparison pair
  {sqrt(q)*phi, sqrt(q)/phi}.

BOUNDARY
--------
The repeated ratio 5/4 is an exact concordance of finite invariants.  It does
not prove that spherical area, jitterbug contact degree, and a Hecke spectral
scale are the same operator or measure.  In particular, 5q=10 is the squared
trace of the off-circle comparison pair used in receipt 321; it is not the
square of the actual B_2 golden-orbit trace -1.  The latter instead gives the
separate orbit-trace phase (-1)^2/(4*2)=1/8.
"""

import itertools
from pathlib import Path
import hashlib
import json

from sage.all import *


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out = source.parent / "_out" / "347_spherical_octant_icosa_package.jsonl"
out.parent.mkdir(exist_ok=True)

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


def distance_square(left, right):
    delta = left - right
    return delta * delta


# ---------------------------------------------------------------------------
# 1. The spherical octahedral face is a tri-rectangular octant
# ---------------------------------------------------------------------------

e = [vector(QQ, [int(i == j) for i in range(3)]) for j in range(3)]
check("octant_vertices_are_unit", all(v * v == 1 for v in e))
check("octant_vertices_are_pairwise_orthogonal",
      all(e[i] * e[j] == 0 for i, j in itertools.combinations(range(3), 2)))

# At a unit vertex u, the tangent toward v is v-(u.v)u.  Orthogonality of the
# coordinate axes therefore makes both incident tangent directions orthogonal.
octant_tangent_cosines = []
for i in range(3):
    j, k = [index for index in range(3) if index != i]
    tangent_j = e[j] - (e[i] * e[j]) * e[i]
    tangent_k = e[k] - (e[i] * e[k]) * e[i]
    octant_tangent_cosines.append(
        (tangent_j * tangent_k) / sqrt((tangent_j * tangent_j) *
                                      (tangent_k * tangent_k))
    )
check("octant_has_three_right_spherical_angles",
      octant_tangent_cosines == [0, 0, 0])

# Areas are represented as exact rational multiples of pi.
octant_angle_over_pi = QQ(1) / 2
octant_area_over_pi = 3 * octant_angle_over_pi - 1
check("octant_Girard_area_is_pi_over_two", octant_area_over_pi == QQ(1) / 2)
check("octant_is_one_eighth_of_unit_sphere",
      octant_area_over_pi / 4 == QQ(1) / 8)
check("eight_octants_tile_unit_sphere", 8 * octant_area_over_pi == 4)

# Octahedral Euler data provide an independent combinatorial check.
octa_V, octa_E, octa_F = 6, 12, 8
check("octahedron_Euler_characteristic_two", octa_V - octa_E + octa_F == 2)


# ---------------------------------------------------------------------------
# 2. Exact regular-icosahedron spherical geometry
# ---------------------------------------------------------------------------

K = QuadraticField(5, "sqrt5")
sqrt5 = K.gen()
phi = (1 + sqrt5) / 2


def jitterbug_vertices(parameter):
    """The twelve labelled vertices {(+-1,+-t,0), cyclic}."""
    rows = []
    for a, b in itertools.product((-1, 1), repeat=2):
        rows.extend([(a, b * parameter, 0),
                     (0, a, b * parameter),
                     (b * parameter, 0, a)])
    return [vector(K, row) for row in rows]


icosa = jitterbug_vertices(phi)
r2 = phi + 2
check("icosahedron_has_twelve_distinct_vertices", len(set(map(tuple, icosa))) == 12)
check("icosahedron_common_radius_square_phi_plus_two",
      all(vertex * vertex == r2 for vertex in icosa))

edge_square = min(
    distance_square(icosa[i], icosa[j])
    for i, j in itertools.combinations(range(12), 2)
)
ico_edges = [
    (i, j) for i, j in itertools.combinations(range(12), 2)
    if distance_square(icosa[i], icosa[j]) == edge_square
]
check("icosahedron_edge_square_four", edge_square == 4)
check("icosahedron_has_thirty_edges", len(ico_edges) == 30)
check("icosahedron_is_degree_five",
      all(sum(index in edge for edge in ico_edges) == 5 for index in range(12)))

ico_faces = [
    tuple(face) for face in itertools.combinations(range(12), 3)
    if all(tuple(sorted(edge)) in ico_edges
           for edge in itertools.combinations(face, 2))
]
check("icosahedron_has_twenty_triangular_faces", len(ico_faces) == 20)
check("each_icosahedral_edge_has_two_faces",
      all(sum(set(edge).issubset(face) for face in ico_faces) == 2
          for edge in ico_edges))
check("icosahedron_Euler_characteristic_two", 12 - len(ico_edges) + len(ico_faces) == 2)

# Adjacent unit directions have cosine 1/sqrt(5).  The angle between the two
# great-circle tangents at a vertex is cos(A)=(sqrt(5)-1)/4=cos(2*pi/5).
central_cos = phi / r2
check("icosahedral_central_side_cosine_is_inverse_sqrt_five",
      central_cos == 1 / sqrt5)

face0 = ico_faces[0]
a, b, c = [icosa[index] for index in face0]
tb = b - (a * b) / r2 * a
tc = c - (a * c) / r2 * a
face_angle_cos = (tb * tc) / sqrt((tb * tb) * (tc * tc))
check("icosahedral_face_angle_cosine_is_cos_two_pi_over_five",
      face_angle_cos == (sqrt5 - 1) / 4)

# Five faces meet at every vertex, hence A=2*pi/5.  Girard then gives pi/5.
ico_angle_over_pi = QQ(2) / 5
ico_face_area_over_pi = 3 * ico_angle_over_pi - 1
check("icosahedral_Girard_face_area_is_pi_over_five",
      ico_face_area_over_pi == QQ(1) / 5)
check("twenty_icosahedral_faces_tile_unit_sphere",
      len(ico_faces) * ico_face_area_over_pi == 4)

# Central inversion pairs faces without fixed points.
index_of = {tuple(vertex): index for index, vertex in enumerate(icosa)}
antipode = {index: index_of[tuple(-vertex)] for index, vertex in enumerate(icosa)}
face_set = {frozenset(face) for face in ico_faces}
face_pair_orbits = {
    frozenset((frozenset(face),
               frozenset(antipode[index] for index in face)))
    for face in ico_faces
}
check("antipode_maps_every_icosahedral_face_to_a_face",
      all(frozenset(antipode[index] for index in face) in face_set
          for face in ico_faces))
check("icosahedral_faces_form_ten_antipodal_pairs", len(face_pair_orbits) == 10)

ico_pair_area_over_pi = 2 * ico_face_area_over_pi
check("icosahedral_antipodal_pair_area_is_two_pi_over_five",
      ico_pair_area_over_pi == QQ(2) / 5)
check("one_icosahedral_pair_is_one_tenth_of_unit_sphere",
      ico_pair_area_over_pi / 4 == QQ(1) / 10)


# ---------------------------------------------------------------------------
# 3. The exact 5/4 concordance and the q=2 package
# ---------------------------------------------------------------------------

count_ratio = QQ(len(face_pair_orbits)) / octa_F
area_ratio = octant_area_over_pi / ico_pair_area_over_pi
check("ten_over_eight_is_five_fourths", count_ratio == QQ(5) / 4)
check("octant_to_icosahedral_pair_area_ratio_is_five_fourths",
      area_ratio == QQ(5) / 4)
check("count_ratio_equals_reciprocal_cell_area_ratio", count_ratio == area_ratio)

cubo = jitterbug_vertices(K(1))
cubo_edge_square = min(
    distance_square(cubo[i], cubo[j])
    for i, j in itertools.combinations(range(12), 2)
)
cubo_edges = [
    (i, j) for i, j in itertools.combinations(range(12), 2)
    if distance_square(cubo[i], cubo[j]) == cubo_edge_square
]
cubo_degree = sum(0 in edge for edge in cubo_edges)
ico_degree = sum(0 in edge for edge in ico_edges)
check("jitterbug_cuboctahedral_degree_four", cubo_degree == 4)
check("jitterbug_icosahedral_degree_five", ico_degree == 5)
check("jitterbug_degree_ratio_is_five_fourths",
      QQ(ico_degree) / cubo_degree == QQ(5) / 4)

q = 2
ramanujan_edge_square = 4 * q
photon_square = (q + 1) ** 2
golden_comparison_square = 5 * q
check("q2_edge_photon_golden_package_is_8_9_10",
      [ramanujan_edge_square, photon_square, golden_comparison_square] == [8, 9, 10])
check("golden_identity_phi_plus_inverse_square_is_five",
      (phi + 1 / phi) ** 2 == 5)
check("golden_comparison_to_edge_ratio_is_five_fourths",
      QQ(golden_comparison_square) / ramanujan_edge_square == QQ(5) / 4)
check("all_three_five_fourths_ratios_agree",
      count_ratio == area_ratio == QQ(ico_degree) / cubo_degree
      == QQ(golden_comparison_square) / ramanujan_edge_square)

# Guard the two distinct golden quantities.  The actual B_2(167) golden block
# has characteristic polynomial X^2+X-1, hence trace -1 and phase 1/8.
actual_golden_orbit_trace = -1
actual_orbit_trace_phase = QQ(actual_golden_orbit_trace ** 2) / (4 * q)
check("actual_golden_orbit_trace_phase_is_one_eighth",
      actual_orbit_trace_phase == QQ(1) / 8)
check("off_circle_comparison_square_is_not_actual_orbit_trace_square",
      golden_comparison_square != actual_golden_orbit_trace ** 2)


payload = {
    "receipt": "347_spherical_octant_icosa_package",
    "exact_geometry": {
        "octant_angles_over_pi": [str(octant_angle_over_pi)] * 3,
        "octant_area_over_pi": str(octant_area_over_pi),
        "octant_sphere_fraction": "1/8",
        "icosahedral_face_angle_over_pi": str(ico_angle_over_pi),
        "icosahedral_face_area_over_pi": str(ico_face_area_over_pi),
        "icosahedral_faces": len(ico_faces),
        "icosahedral_antipodal_face_pairs": len(face_pair_orbits),
        "icosahedral_pair_area_over_pi": str(ico_pair_area_over_pi),
    },
    "exact_concordance": {
        "ten_antipodal_pairs_over_eight_octants": str(count_ratio),
        "octant_area_over_antipodal_pair_area": str(area_ratio),
        "jitterbug_degree_five_over_four": str(QQ(ico_degree) / cubo_degree),
        "golden_comparison_square_over_edge_square": str(
            QQ(golden_comparison_square) / ramanujan_edge_square
        ),
    },
    "q2_package": {
        "edge_square_4q": ramanujan_edge_square,
        "photon_square_q_plus_one_squared": photon_square,
        "golden_comparison_square_5q": golden_comparison_square,
        "actual_golden_orbit_trace_phase": str(actual_orbit_trace_phase),
    },
    "boundary": (
        "The shared 5/4 ratio is exact.  Equating spherical area, jitterbug "
        "contact degree, and Hecke spectral scales is not derived.  The 5q "
        "comparison is an off-circle golden Satake pair, distinct from the "
        "actual B2 golden-orbit trace -1 whose normalized phase is 1/8."
    ),
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
}

out.write_text(json.dumps(payload, default=str) + "\n")
print(json.dumps({"checks": len(checks), "all_pass": payload["all_pass"],
                  "output": str(out)}), flush=True)
