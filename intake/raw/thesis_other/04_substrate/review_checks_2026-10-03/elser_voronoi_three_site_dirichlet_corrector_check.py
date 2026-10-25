"""Exact three-site Dirichlet corrector on the projected E8 Voronoi graph.

Replay the earlier 480 root-neighbor certificates and the new 241 third-
site certificates. Use their actual accepted edges with unit reciprocal
conductance and fix every other vertex at an affine projected coordinate.
The three free vertex values solve a 3x3 Dirichlet system. Its exact energy
gain matrix strictly extends the prior two-site witness for coordinate 0.
This is a finite photon/scalar kinetic control, not a homogenized QED limit.
Run with sage -python this file.
"""

import json
import runpy
from pathlib import Path

from sage.all import AA, QuadraticField, matrix, vector


HERE = Path(__file__).resolve().parent
old = runpy.run_path(str(HERE.parent / "review_checks_2026-10-02"
                         / "elser_voronoi_window_certificate.py"))
new = runpy.run_path(str(HERE / "elser_voronoi_third_vertex_shell_drift_check.py"))
assert old["root_hash"] == new["root_hash"]
K = QuadraticField(5, "s5")
s5 = K.gen()
R = new["R"]
roots = new["roots"]
origin = old["origin"]
r0 = old["r0"]
u = new["u"]
assert R == old["R"] and roots == old["roots"]
saved = old["saved"]
sets = [
    [j for j, rec in enumerate(saved["vertices"]["origin"]["neighbors"])
     if rec["inside"]],
    [j for j, rec in enumerate(saved["vertices"]["offcenter"]["neighbors"])
     if rec["inside"]],
    new["accepted_voronoi"],
]
assert [len(indices) for indices in sets] == [120, 58, 51]
vertices = [origin, r0, u]
root_index = {tuple(r): j for j, r in enumerate(roots)}
adjacency = matrix(K, 3, 3, 0)
for a in range(3):
    for b in range(a+1, 3):
        j = root_index.get(tuple(vertices[b]-vertices[a]))
        if j is None:
            continue
        j_reverse = root_index[tuple(vertices[a]-vertices[b])]
        assert j in sets[a] and j_reverse in sets[b]
        adjacency[a, b] = adjacency[b, a] = 1
assert adjacency == matrix(K, [[0, 1, 0], [1, 0, 1], [0, 1, 0]])

L = matrix(K, 3, 3, lambda a, b:
           len(sets[a]) if a == b else -adjacency[a, b])
assert L == matrix(K, [[120, -1, 0], [-1, 58, -1], [0, -1, 51]])
assert L[0, 0] == 120 and L[:2, :2].det() == 6959
assert L.det() == 354789

zero = vector(K, [0]*4)
drifts = [sum((R*roots[j] for j in indices), zero) for indices in sets]
assert drifts[0] == zero
assert drifts[1] == vector(K, [4*s5-7, (27-11*s5)/2,
                               (19*s5-41)/2, 0])
assert drifts[2] == vector(K, [11*s5-25, 4-2*s5,
                               3*s5-7, 0])
D = matrix(K, [list(d) for d in drifts])
corrector = L.solve_right(D)
assert L*corrector == D
gain = (D.transpose()*corrector)/2
assert gain == gain.transpose() and gain.rank() == 2
assert all(gain[3, mu] == 0 for mu in range(4))

L2 = L.matrix_from_rows_and_columns([0, 1], [0, 1])
D2 = D.matrix_from_rows([0, 1])
gain2 = D2.transpose()*L2.inverse()*D2/2
c = vector(K, [0, -1])
schur = L[2, 2]-(c*L2.inverse()*c)
residual = drifts[2]-(c*L2.inverse()*D2)
extra = residual.column()*residual.row()/(2*schur)
assert schur == K(354789)/6959 and gain-gain2 == extra
assert extra.rank() == 1 and AA(extra[0, 0]) > 0
assert gain2[0, 0] == 60*(4*s5-7)**2/6959
assert AA(gain[0, 0]) > AA(gain2[0, 0]) > 0

report = {
    "scope": "exact three-free-site Dirichlet corrector on actual accepted E8 Voronoi root graph",
    "sites": [[str(x) for x in v] for v in vertices],
    "certified_neighbor_counts": [len(indices) for indices in sets],
    "interior_adjacency": [[int(adjacency[i, j]) for j in range(3)]
                           for i in range(3)],
    "Dirichlet_matrix": [[int(L[i, j]) for j in range(3)]
                         for i in range(3)],
    "Dirichlet_determinant": int(L.det()),
    "affine_drift_rows": [[str(x) for x in d] for d in drifts],
    "energy_gain_tensor_rank": int(gain.rank()),
    "energy_gain_tensor": [[str(gain[i, j]) for j in range(4)]
                           for i in range(4)],
    "two_site_coordinate0_gain": str(gain2[0, 0]),
    "three_site_coordinate0_gain": str(gain[0, 0]),
    "increment_coordinate0_gain": str(extra[0, 0]),
    "increment_coordinate0_decimal": float(AA(extra[0, 0])),
    "increment_is_rank_one_positive_semidefinite": True,
    "global_homogenized_tensor_or_physical_QED_photon": False,
    "all_checks_pass": True,
}
(HERE / "elser_voronoi_three_site_dirichlet_corrector.json").write_text(
    json.dumps(report, indent=2)+"\n")
print("PASS: three certified Voronoi sites have reciprocal path adjacency")
print("PASS: exact three-site corrector extends the two-site energy gain")
print("PASS: added vertex contributes a positive rank-one gain tensor")
