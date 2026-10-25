"""Check the full Fano/Fricke U8 against the fixed Elser-Sloane model set.

The full three-pair exchange is defined in the Construction-A coordinate
frame of fricke_two_fano_hexagon_2026_09_12.sage. Conjugate it through that
receipt's four Hadamard blocks into the standard E8 root frame used by the
canonical golden physical/perpendicular projection. Test root preservation,
physical/perpendicular mixing, and membership in the exact 60-element
Voronoi-window symmetry group. U8 exchanges two E8 realizations, so it is
not a within-sheet symmetry of the fixed model set. This does not exclude
a doubled-sheet dynamical construction. Run with sage -python this file.
"""

import importlib.util
import json
from pathlib import Path

from sage.all import (QQ, RootSystem, block_diagonal_matrix,
                      identity_matrix, matrix, vector)


HERE = Path(__file__).resolve().parent
data = json.loads((HERE.parent / "sage/_out/fricke_two_fano_hexagon_2026_09_12.json").read_text())
orientation = json.loads((HERE / "fricke_full_orientation_clock_carrier.json").read_text())
assert data["all_pass"] and orientation["all_checks_pass"]
spec = importlib.util.spec_from_file_location(
    "elser_window_symmetry",
    HERE.parent / "review_checks_2026-10-02/elser_voronoi_spatial_symmetry_check.py"
)
elser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(elser)
assert len(elser.seen) == 60

points = [(0, 0, 0)]+[tuple(row) for row in data["point_order"]]
indices = {point: i for i, point in enumerate(points)}
axis = (0, 0, 1)


def flip(point):
    if point in ((0, 0, 0), axis):
        return point
    return tuple(a ^ b for a, b in zip(point, axis))


U_construction = matrix(QQ, 8, 8, lambda i, j:
                        1 if i == indices[flip(points[j])] else 0)
H = block_diagonal_matrix([matrix(QQ, [[1, 1], [1, -1]])]*4)
assert H*H.transpose() == 2*identity_matrix(QQ, 8)
U_standard = H*U_construction*H/2
assert U_standard.transpose()*U_standard == identity_matrix(QQ, 8)
assert U_standard*U_standard == identity_matrix(QQ, 8)
assert U_standard.det() == -1

roots = {
    tuple(root[i] for i in range(8))
    for root in RootSystem(["E", 8]).ambient_space().roots()
}
image = {tuple(U_standard*vector(QQ, root)) for root in roots}
assert len(roots) == len(image) == 240
assert len(roots.intersection(image)) == 112
assert image != roots
assert tuple(U_standard.list()) not in elser.seen

K = elser.K
U = U_standard.change_ring(K)
R, P = elser.R, elser.P
physical_to_perp = R*U*P.transpose()
perp_to_physical = P*U*R.transpose()
assert physical_to_perp.rank() == 3
assert perp_to_physical.rank() == 3
O_candidate = R*U*R.transpose()/(5+elser.s5)
assert R*U != O_candidate*R

# A genuine window-preserving generator supplies the positive control.
M5 = elser.generators[0][0].change_ring(K)
assert {tuple(M5*vector(K, root)) for root in roots} == {
    tuple(vector(K, root)) for root in roots
}
assert R*M5*P.transpose() == 0*physical_to_perp
assert P*M5*R.transpose() == 0*perp_to_physical

report = {
    "scope": "exact incompatibility of the full three-pair Fano/Fricke exchange with one fixed Elser-Sloane E8 Voronoi model set",
    "Construction_A_to_standard_E8_change": "four 2x2 Hadamard blocks, inverse H/2",
    "U_standard_determinant": int(U_standard.det()),
    "fixed_E8_roots": len(roots),
    "transformed_roots": len(image),
    "shared_roots": len(roots.intersection(image)),
    "root_set_preserved": False,
    "member_of_exact_60_window_preserving_group": False,
    "physical_to_perp_mixing_rank": physical_to_perp.rank(),
    "perp_to_physical_mixing_rank": perp_to_physical.rank(),
    "induced_4D_physical_action_with_fixed_projection": False,
    "window_symmetry_generator_positive_control_passed": True,
    "doubled_sheet_state_or_transition_dynamics_derived": False,
    "all_checks_pass": True,
}
(HERE / "fricke_u8_elser_window_compatibility.json").write_text(
    json.dumps(report, indent=2)+"\n"
)
print("PASS: full Fricke U8 exchanges E8 realizations; only 112 roots overlap")
print("PASS: it mixes physical/perpendicular planes and is not a fixed-window symmetry")
print("PASS: known Elser window generator preserves both, as positive control")
