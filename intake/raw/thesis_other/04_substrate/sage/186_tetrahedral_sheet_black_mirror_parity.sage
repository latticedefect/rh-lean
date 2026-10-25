"""Receipt 186: tetrahedral sheet parity versus Turok's black mirror.

This is an exact kinematic comparison, not a derivation of a spacetime metric.

The tetrahedral flattening coordinate s extends through the triangular sheet:
  s=+1  regular tetrahedron on one side;
  s= 0  rank-two triangular sheet;
  s=-1  reflected regular tetrahedron on the other side.

Reflection in the face plane sends s -> -s.  The signed normal height and
oriented three-volume are odd with simple zeros.  All pairwise squared
distances and the Gram matrix are even.  This matches the parity pattern of
the black-mirror coordinate sigma described by Tzanavaris, Boyle and Turok:
an odd coframe/lapse direction and even spatial/radius data across sigma=0.

The cuboctahedron's eight triangular faces form four antipodal pairs.  Adding
the vertex antipode to s -> -s gives a fixed-point-free discrete angular
counterpart of the black-mirror CPT map.  Identifying this finite map with
physical CPT, a null horizon, or the global S2 gluing remains open.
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


# ---------------------------------------------------------------------------
# 1. Exact reflection through the triangular sheet
# ---------------------------------------------------------------------------

P.<s> = PolynomialRing(QQ)
face = [
    vector(P, [1, 1, 0]),
    vector(P, [1, 0, 1]),
    vector(P, [0, 1, 1]),
]
centroid = sum(face) / 3
centre = (1 - s) * centroid
normal = vector(P, [1, 1, 1])


def face_reflection(point):
    """Orthogonal reflection in x+y+z=2."""
    return point - 2 * ((sum(point) - 2) / 3) * normal


check("face_vertices_are_fixed_by_sheet_reflection",
      all(face_reflection(vertex) == vertex for vertex in face))
check("moving_centre_reflects_s_to_minus_s",
      face_reflection(centre) == centre(s=-s))
check("s_plus_one_and_minus_one_are_mirror_tetrahedra",
      centre(s=1) == vector(QQ, [0, 0, 0]) and
      centre(s=-1) == vector(QQ, [QQ(4)/3] * 3))

relative = [vertex - centre for vertex in face]
coframe = matrix(P, relative).transpose()
oriented_six_volume = coframe.det()
gram = coframe.transpose() * coframe
centre_edge_squares = [vertex * vertex for vertex in relative]

check("oriented_six_volume_is_odd_linear_minus_2s",
      oriented_six_volume == -2 * s)
check("oriented_volume_changes_sign_across_sheet",
      oriented_six_volume(s=-s) == -oriented_six_volume)
check("gram_metric_is_even_under_sheet_swap",
      gram(s=-s) == gram)
check("all_centre_edge_squares_are_even",
      centre_edge_squares == [(2 + 4 * s^2) / 3] * 3)
check("rank_drops_from_three_to_two_at_sheet",
      coframe(s=1).rank() == 3 and coframe(s=0).rank() == 2 and
      coframe(s=-1).rank() == 3)

# Use the signed, unnormalised face height as the coframe-like odd variable.
# The unit-normal height is this quantity divided by sqrt(3).
signed_height_unnormalized = sum(centre) - 2
radial_like_edge_square = centre_edge_squares[0]
horizon_edge_square = radial_like_edge_square(s=0)

check("signed_normal_height_is_odd_with_simple_zero",
      signed_height_unnormalized == -2 * s and
      signed_height_unnormalized.derivative(s)(s=0) == -2)
check("radius_like_edge_data_has_quadratic_mirror_form",
      radial_like_edge_square - horizon_edge_square == QQ(4)/3 * s^2)
check("radius_like_edge_data_is_even",
      radial_like_edge_square(s=-s) == radial_like_edge_square)


# ---------------------------------------------------------------------------
# 2. Eight cuboctahedral faces pair into four antipodal sheet patches
# ---------------------------------------------------------------------------

def cuboctahedron_vertices():
    vertices = set()
    for a in [1, -1]:
        for b in [1, -1]:
            for vertex in [(a, b, 0), (0, a, b), (b, 0, a)]:
                vertices.add(tuple(QQ(value) for value in vertex))
    return sorted(vertices)


vertices = cuboctahedron_vertices()
vectors = [vector(QQ, vertex) for vertex in vertices]
triangles = []
for i in range(12):
    for j in range(i + 1, 12):
        for k in range(j + 1, 12):
            pairs = [(i, j), (i, k), (j, k)]
            if all((vectors[a] - vectors[b]) * (vectors[a] - vectors[b]) == 2
                   for a, b in pairs):
                triangles.append(tuple(sorted([vertices[i], vertices[j], vertices[k]])))


def antipodal_face(face_vertices):
    return tuple(sorted(tuple(-entry for entry in vertex)
                        for vertex in face_vertices))


triangle_set = set(triangles)
check("cuboctahedron_has_eight_triangular_sheet_patches", len(triangles) == 8)
check("every_triangular_face_has_an_antipodal_partner",
      all(antipodal_face(face_vertices) in triangle_set
          for face_vertices in triangles))
check("no_triangular_face_is_fixed_by_antipode",
      all(antipodal_face(face_vertices) != face_vertices
          for face_vertices in triangles))

face_orbits = set()
for face_vertices in triangles:
    partner = antipodal_face(face_vertices)
    face_orbits.add(tuple(sorted([face_vertices, partner])))
check("eight_faces_form_four_antipodal_pairs", len(face_orbits) == 4)
check("vertex_antipode_is_fixed_point_free",
      all(tuple(-entry for entry in vertex) != vertex for vertex in vertices))

# The combined finite sheet map is (s,F)->(-s,-F).
def combined_sheet_map(state):
    sheet_coordinate, face_vertices = state
    return (-sheet_coordinate, antipodal_face(face_vertices))


sample_state = (QQ(1), triangles[0])
check("combined_sheet_antipode_is_an_involution",
      combined_sheet_map(combined_sheet_map(sample_state)) == sample_state)
check("combined_sheet_antipode_has_no_fixed_face_state_at_sheet",
      all(combined_sheet_map((QQ(0), face_vertices)) !=
              (QQ(0), face_vertices)
          for face_vertices in triangles))


payload = {
    "receipt": "186_tetrahedral_sheet_black_mirror_parity",
    "exact_local_sheet": {
        "face_plane": "x+y+z=2",
        "sheet_coordinate": "s",
        "centre": str(centre),
        "reflection": "orthogonal reflection in x+y+z=2 sends s to -s",
        "oriented_six_volume": str(oriented_six_volume),
        "signed_height_unnormalized": str(signed_height_unnormalized),
        "centre_edge_square": str(radial_like_edge_square),
        "radius_like_difference_from_sheet": str(
            radial_like_edge_square - horizon_edge_square
        ),
        "rank": {"s_positive": 3, "s_zero": 2, "s_negative": 3},
    },
    "parity_dictionary": {
        "odd": [
            "signed face-normal height -2s",
            "oriented six-volume -2s",
        ],
        "even": [
            "all pairwise squared edge lengths",
            "Gram metric",
            "radius-like edge square 2/3+4s^2/3",
        ],
        "black_mirror_comparison": {
            "sigma": "s",
            "odd_coframe_or_lapse": "signed face-normal height",
            "even_r_minus_r_plus": "4s^2/3",
            "mirror_surface": "s=0 triangular rank-two patch",
        },
    },
    "global_discrete_angular_map": {
        "triangular_faces": 8,
        "antipodal_face_pairs": 4,
        "map": "(s,F) -> (-s,-F)",
        "involution": True,
        "fixed_point_free_on_face_labels": True,
    },
    "status_boundary": {
        "exact": (
            "reflection, parity, rank change, quadratic radius-like variable, "
            "and antipodal face pairing"
        ),
        "comparison": (
            "same local parity pattern as the Tzanavaris-Boyle-Turok black "
            "mirror coordinate"
        ),
        "open": (
            "derivation of Lorentzian/null metric, identification with physical "
            "CPT or Brandt U, global S2 gluing, junction/boundary action, and "
            "the extremal limit of the black-mirror construction"
        ),
        "paper_scope": (
            "The stationary charged rotating black-mirror construction assumes "
            "sub-extremality; applying it exactly at Kerr-Newman extremality is "
            "an open limiting problem, not a result of that paper."
        ),
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "186_tetrahedral_sheet_black_mirror_parity.json"
output_path.write_text(json.dumps(payload, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "odd_height": str(signed_height_unnormalized),
    "odd_volume": str(oriented_six_volume),
    "even_radius_difference": str(radial_like_edge_square - horizon_edge_square),
    "face_pairs": len(face_orbits),
    "boundary": payload["status_boundary"],
    "output": str(output_path),
}, indent=2, default=str))
