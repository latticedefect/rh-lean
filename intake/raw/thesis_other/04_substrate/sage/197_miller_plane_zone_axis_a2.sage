"""Receipt 197: Miller-plane notation, the [111] zone axis, and the A2 layer.

The crystallographic convention used here is the IUCr convention.  A plane
family (hkl) has equation h*x+k*y+l*z=C in fractional direct-lattice
coordinates and reciprocal normal h*a*+k*b*+l*c*.  Braces {hkl} denote the
symmetry-equivalent family, while [uvw] denotes a direct-lattice direction.
For a cubic cell the reciprocal normal to (hkl) is parallel to [hkl].

This receipt checks two related but distinct triples:

1. The primitive {110}-type planes
       (1 -1 0), (0 1 -1), (-1 0 1)
   contain the [111] zone axis.  Their reciprocal normals form the six-root
   A2 hexagon in the transverse (111) plane.

2. The face-diagonal directions
       [110], [101], [011]
   meet pairwise at 60 degrees and sum to 2[111].  They are directions, not
   plane labels.  Orthogonal projection along [111] sends them to three
   equal directions at 120 degrees in the (111) plane.

No color, time, quark, or dynamical identification is assumed by these
crystallographic identities.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json

SRC = Path(__file__).resolve()
if SRC.name.endswith(".sage.py"):
    SRC = SRC.with_suffix("")
OUT = SRC.parent / "_out"
OUT.mkdir(exist_ok=True)

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name)
    if not passed:
        raise AssertionError(name)


axis = vector(QQ, [1, 1, 1])
zone_normals = [
    vector(QQ, [1, -1, 0]),
    vector(QQ, [0, 1, -1]),
    vector(QQ, [-1, 0, 1]),
]

check("zone_normals_are_primitive_110_type",
      all(sorted(abs(x) for x in n) == [0, 1, 1] for n in zone_normals))
check("all_three_planes_contain_111_zone_axis",
      all(n * axis == 0 for n in zone_normals))
check("zone_normals_lie_in_transverse_111_plane",
      all(sum(n) == 0 for n in zone_normals))
check("zone_normals_sum_to_zero", sum(zone_normals) == zero_vector(QQ, 3))
check("zone_normals_have_A2_norm_two",
      all(n * n == 2 for n in zone_normals))
check("zone_normals_are_pairwise_120_degrees",
      all(zone_normals[i] * zone_normals[j] == -1
          for i in range(3) for j in range(i + 1, 3)))

a2_roots = set(tuple(sign * n) for n in zone_normals for sign in [1, -1])
check("oriented_zone_normals_form_six_A2_roots", len(a2_roots) == 6)
check("A2_root_span_has_spatial_rank_two",
      matrix(QQ, [list(root) for root in a2_roots]).rank() == 2)

face_diagonals = [
    vector(QQ, [1, 1, 0]),
    vector(QQ, [1, 0, 1]),
    vector(QQ, [0, 1, 1]),
]

check("face_diagonals_have_norm_two",
      all(d * d == 2 for d in face_diagonals))
check("face_diagonals_are_pairwise_60_degrees",
      all(face_diagonals[i] * face_diagonals[j] == 1
          for i in range(3) for j in range(i + 1, 3)))
check("face_diagonals_sum_to_twice_111", sum(face_diagonals) == 2 * axis)
check("face_diagonals_are_not_in_transverse_111_plane",
      all(d * axis == 2 for d in face_diagonals))

projector_111_perp = identity_matrix(QQ, 3) - axis.column() * axis.row() / (axis * axis)
projected = [projector_111_perp * d for d in face_diagonals]

check("projection_is_transverse_to_111",
      all(p * axis == 0 for p in projected))
check("projected_face_diagonals_sum_to_zero",
      sum(projected) == zero_vector(QQ, 3))
check("projected_face_diagonals_have_equal_norm",
      all(p * p == QQ(2) / 3 for p in projected))
check("projected_face_diagonals_are_pairwise_120_degrees",
      all(projected[i] * projected[j] == -QQ(1) / 3
          for i in range(3) for j in range(i + 1, 3)))

payload = {
    "receipt": "197_miller_plane_zone_axis_a2",
    "definition": {
        "plane_family": "(hkl): h*x+k*y+l*z=C with reciprocal normal h*a*+k*b*+l*c*",
        "symmetry_family": "{hkl}",
        "direction": "[uvw]",
        "source": "IUCr Online Dictionary of Crystallography, Miller indices",
    },
    "zone_axis": {
        "direction": "[111]",
        "planes_containing_axis": ["(1 -1 0)", "(0 1 -1)", "(-1 0 1)"],
        "zone_law": "h+k+l=0",
        "transverse_plane": "(111)",
        "oriented_normals": "six norm-two A2 roots of spatial rank 2",
    },
    "face_diagonal_projection": {
        "directions": ["[110]", "[101]", "[011]"],
        "direct_angles": "pairwise 60 degrees",
        "sum": "2[111]",
        "projected_angles": "pairwise 120 degrees in (111)",
    },
    "status_boundary": {
        "theorem_computation": "exact cubic-lattice zone, rank, norm, and angle identities",
        "identification": "assigning the three planes or projected directions to color or Kerr spin",
        "open": "a dynamical map from the lattice planes to physical gauge degrees of freedom",
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SRC.read_bytes()).hexdigest(),
}

output_path = OUT / "197_miller_plane_zone_axis_a2.json"
output_path.write_text(json.dumps(payload, indent=2) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "zone_axis": "[111]",
    "transverse_plane": "(111)",
    "output": str(output_path),
}, indent=2))
