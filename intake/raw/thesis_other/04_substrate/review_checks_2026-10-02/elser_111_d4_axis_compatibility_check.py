"""Exact Chapter 4 [111]/local-time versus selected D4/FCC axis comparison.

Run with sage -python elser_111_d4_axis_compatibility_check.py.
This checks equal-shell projected E8 roots and the source-defined Voronoi
window.  It does not choose either candidate as physical Lorentzian time.
"""

import json
import runpy
from pathlib import Path

from sage.all import AA, RootSystem, identity_matrix, matrix, vector


HERE = Path(__file__).resolve().parent
sym = runpy.run_path(str(HERE / "elser_voronoi_spatial_symmetry_check.py"))
cert = runpy.run_path(str(HERE / "elser_voronoi_window_certificate.py"))
K = sym["K"]
s5 = K.gen()
phi = sym["phi"]
R = sym["R"]
seen = sym["seen"]
axes = sym["axes"]
fcc = sym["fcc_star"]
root_list = [
    vector(K, root)
    for root in RootSystem(["E", 8]).ambient_space().roots()
]
projected = [R*root for root in root_list]
inner = [y for y in projected if y.dot_product(y) == 4]
outer = [y for y in projected if y.dot_product(y) == 4*phi**2]
assert len(inner) == len(outer) == 120
assert {tuple(y) for y in outer} == {
    tuple(phi*y) for y in inner
}

# Chapter 4's projected [111] is (phi+1)*(1,1,1,0).
g111 = vector(K, [1, 1, 1, 0])
projected_111 = (phi+1)*g111
assert projected_111.dot_product(projected_111) == 3*phi**4
local_fourth = vector(K, [0, 0, 0, 1])
selected_t = axes[3]


def cos_squared(a, b):
    return a.dot_product(b)**2 / (
        a.dot_product(a)*b.dot_product(b)
    )


def axis_orbit_up_to_sign(direction):
    return {
        frozenset((tuple(O*direction), tuple(-O*direction)))
        for M in seen.values()
        for O in [R*M*R.transpose()/(5+s5)]
    }


orbit_111 = axis_orbit_up_to_sign(g111)
orbit_fourth = axis_orbit_up_to_sign(local_fourth)
orbit_selected = axis_orbit_up_to_sign(selected_t)
assert (len(orbit_111), len(orbit_fourth), len(orbit_selected)) \
       == (10, 1, 60)
assert len(seen)//len(orbit_111) == 6
assert sym["generators"][1][1]*g111 == g111

inner_111 = [y for y in inner if y.dot_product(g111) == 0]
outer_111 = [y for y in outer if y.dot_product(g111) == 0]
inner_fourth = [y for y in inner if y.dot_product(local_fourth) == 0]
outer_fourth = [y for y in outer if y.dot_product(local_fourth) == 0]
inner_selected = [y for y in inner if y.dot_product(selected_t) == 0]
outer_selected = [y for y in outer if y.dot_product(selected_t) == 0]
assert (len(inner_111), len(outer_111)) == (8, 8)
assert (len(inner_fourth), len(outer_fourth)) == (30, 30)
assert (len(inner_selected), len(outer_selected)) == (12, 12)
assert {tuple(y) for y in inner_selected} == fcc

# Exact replay above validates the saved inside/outside decisions and root
# order.  The origin accepts precisely the outer 120-root shell.
origin_records = cert["saved"]["vertices"]["origin"]["neighbors"]
assert len(origin_records) == len(root_list)
accepted_projected = [
    y for y, record in zip(projected, origin_records)
    if record["inside"]
]
assert len(accepted_projected) == 120
assert {tuple(y) for y in accepted_projected} == {
    tuple(y) for y in outer
}
accepted_111 = [
    y for y in accepted_projected if y.dot_product(g111) == 0
]
assert len(accepted_111) == 8

# The eight [111]-orthogonal outer hops are six planar directions plus the
# two opposite displayed-fourth directions.  The inner moment has two
# transverse eigenvalues 12 and one fourth-axis eigenvalue 8.
plane_inner = [y for y in inner_111 if y[3] == 0]
normal_inner = [y for y in inner_111 if y[:3] == vector(K, [0, 0, 0])]
assert len(plane_inner) == 6 and len(normal_inner) == 2
assert {y.dot_product(plane_inner[0]) for y in plane_inner} \
       == {K(-4), K(-2), K(2), K(4)}
assert {tuple(y) for y in plane_inner} == {
    tuple(-y) for y in plane_inner
}
moment = sum((y.column()*y.row() for y in inner_111),
             matrix(K, 4, 4, 0))
assert moment == matrix(K, [
    [8, -4, -4, 0],
    [-4, 8, -4, 0],
    [-4, -4, 8, 0],
    [0, 0, 0, 8],
])
S = K["x"]
x = S.gen()
assert moment.charpoly(x) == x*(x-8)*(x-12)**2
plane_moment = sum((y.column()*y.row() for y in plane_inner),
                   matrix(K, 4, 4, 0))
normal_moment = sum((y.column()*y.row() for y in normal_inner),
                    matrix(K, 4, 4, 0))
P_orth_111 = identity_matrix(K, 4) - g111.column()*g111.row()/3
assert plane_moment + normal_moment == moment
assert plane_moment + K(3)/2*normal_moment == 12*P_orth_111

# Every axis of an equal-norm D4 root subsystem is half the sum of two
# orthogonal roots.  Enumerate this necessary superset of candidate axes.
candidate_axes = {
    tuple((u+v)/2)
    for i, u in enumerate(inner)
    for v in inner[i+1:]
    if u.dot_product(v) == 0
}
assert len(candidate_axes) == 600
max_111 = max(
    (cos_squared(vector(K, t), g111) for t in candidate_axes),
    key=lambda x: AA(x),
)
max_fourth = max(
    (cos_squared(vector(K, t), local_fourth) for t in candidate_axes),
    key=lambda x: AA(x),
)
assert max_111 == (9+3*s5)/16 < 1
assert max_fourth == (7+3*s5)/16 < 1
assert cos_squared(selected_t, g111) == s5/16+K(23)/48
assert cos_squared(selected_t, local_fourth) == (3-s5)/16
assert sum(vector(K, v).dot_product(g111) == 0 for v in fcc) == 0
assert sum(vector(K, v).dot_product(local_fourth) == 0 for v in fcc) == 2

report = {
    "scope": "exact compatibility of Chapter 4 axes with equal-shell D4/FCC witness",
    "H3_orbit_111_axis_up_to_sign": len(orbit_111),
    "H3_111_axis_stabilizer_size_up_to_sign": len(seen)//len(orbit_111),
    "H3_orbit_displayed_fourth_axis_up_to_sign": len(orbit_fourth),
    "H3_orbit_selected_D4_t_up_to_sign": len(orbit_selected),
    "inner_outer_shell_sizes": [len(inner), len(outer)],
    "outer_shell_equals_phi_inner": True,
    "origin_accepted_shell": "all outer 120 roots only",
    "111_orthogonal_roots_per_shell": 8,
    "111_orthogonal_accepted_root_hops_at_origin": len(accepted_111),
    "111_orthogonal_planar_and_fourth_split": [6, 2],
    "111_orthogonal_inner_moment": str(moment),
    "111_orthogonal_plane_normal_equalizing_weight": "3/2",
    "fourth_orthogonal_roots_per_shell": 30,
    "selected_D4_t_orthogonal_roots_per_shell": 12,
    "orthogonal_pair_candidate_axes": len(candidate_axes),
    "maximum_cos_squared_D4_candidate_to_111": str(max_111),
    "maximum_cos_squared_D4_candidate_to_fourth": str(max_fourth),
    "selected_D4_t_cos_squared_to_111":
        str(cos_squared(selected_t, g111)),
    "selected_D4_t_cos_squared_to_fourth":
        str(cos_squared(selected_t, local_fourth)),
    "selected_FCC_hops_orthogonal_to_111": 0,
    "selected_FCC_hops_orthogonal_to_fourth": 2,
    "physical_time_selected": False,
    "all_checks_pass": True,
}
(HERE / "elser_111_d4_axis_compatibility.json").write_text(
    json.dumps(report, indent=2)+"\n"
)
print("PASS: [111] and displayed-fourth axes have distinct H3 orbits")
print("PASS: neither axis is an equal-shell D4 root-star axis")
print("PASS: [111] slice has six planar plus two normal accepted hops")
