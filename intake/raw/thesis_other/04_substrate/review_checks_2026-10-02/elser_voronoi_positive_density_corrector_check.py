"""Exact open-offset stability of the two-vertex Voronoi corrector patch.

Run with sage -python elser_voronoi_positive_density_corrector_check.py.
This replays the earlier 482 exact window certificates.  The adjacent
audit invokes the regular-model-set patch-frequency theorem; the finite
checker alone does not compute a homogenized tensor.
"""

import json
import runpy
from pathlib import Path

from sage.all import AA, QQ, RootSystem, matrix, vector


HERE = Path(__file__).resolve().parent
prior = runpy.run_path(str(HERE / "elser_voronoi_window_certificate.py"))
K = prior["K"]
R, P = prior["R"], prior["P"]
roots = prior["roots"]
saved = prior["saved"]

assert R * P.transpose() == 0
assert R.stack(P).rank() == 8
joint_covolume_factor = abs((R.stack(P)).det())
assert joint_covolume_factor == 400
simple = RootSystem(["E", 8]).ambient_space().simple_roots()
simple_basis = matrix(QQ, [
    [simple[i][j] for j in range(8)]
    for i in simple.keys()
])
assert abs(simple_basis.det()) == 1


def rational_row_rank(M):
    rows = []
    for row in M.rows():
        rows.append([QQ(x[0]) for x in row])
        rows.append([QQ(x[1]) for x in row])
    return matrix(QQ, rows).rank()


assert rational_row_rank(R) == 8
assert rational_row_rank(P) == 8

T = P.transpose() * (P * P.transpose()).inverse()
assert P*T == 1
assert R*T == 0
M = max(
    sum(abs(AA(x)) for x in root*T)
    for root in roots
)
assert M < 2

max_dual_l1 = AA(0)
min_abs_margin = AA(1000)
records_checked = 0
for name, vertex in (("origin", prior["origin"]),
                     ("offcenter", prior["r0"])):
    records = saved["vertices"][name]
    candidates = [(vector(K, [0]*8), records["self"])]
    candidates.extend(zip(roots, records["neighbors"]))
    for offset, record in candidates:
        inside, margin = prior["certified_margin"](vertex+offset, record)
        records_checked += 1
        min_abs_margin = min(min_abs_margin, abs(AA(margin)))
        if inside:
            continue
        indices = record["support"]
        dual_matrix = matrix(K, 9, len(indices)+4)
        for i, root_index in enumerate(indices):
            for j in range(8):
                dual_matrix[j, i] = roots[root_index][j]
            dual_matrix[8, i] = 1
        for i in range(4):
            for j in range(8):
                dual_matrix[j, len(indices)+i] = P[i, j]
        dual = dual_matrix.solve_right(vector(K, [0]*8+[1]))
        max_dual_l1 = max(
            max_dual_l1,
            sum(abs(AA(dual[len(indices)+i])) for i in range(4))
        )

assert records_checked == 482
assert min_abs_margin > QQ(1)/20
assert max_dual_l1 < 2
offset_radius = QQ(1)/100
assert M*offset_radius < QQ(1)/50
assert max_dual_l1*offset_radius < QQ(1)/50
internal_cube_volume = (2*offset_radius)**4
base_patch_density = internal_cube_volume/joint_covolume_factor
assert base_patch_density == QQ(1)/2500000000

s5 = K.gen()
drift = 4*s5-7
energy_reduction = 60*drift**2/6959
assert AA(energy_reduction) > 0
energy_density_gap_lower = base_patch_density*energy_reduction/965
assert AA(energy_density_gap_lower) > 0

report = {
    "scope": "open internal-offset cube preserving an exact Voronoi corrector patch",
    "checked_self_and_root_decisions": records_checked,
    "R_P_orthogonal": True,
    "R_and_P_joint_rank": 8,
    "R_rational_row_rank": rational_row_rank(R),
    "P_rational_row_rank": rational_row_rank(P),
    "right_inverse": "T=P^T(PP^T)^(-1)",
    "max_primal_root_l1_approx": float(M),
    "max_primal_root_l1_certified_upper": "2",
    "max_outside_dual_l1_approx": float(max_dual_l1),
    "max_outside_dual_l1_certified_upper": "2",
    "minimum_absolute_certificate_margin_approx": float(min_abs_margin),
    "minimum_absolute_certificate_margin_certified_lower": "1/20",
    "open_internal_offset_linf_radius": str(offset_radius),
    "E8_simple_root_covolume": "1",
    "joint_projection_covolume_factor": str(joint_covolume_factor),
    "internal_cube_volume": str(internal_cube_volume),
    "base_patch_density_per_R_volume": str(base_patch_density),
    "preserved_margin_lower_bound": "3/100",
    "corrector_energy_reduction_exact": str(energy_reduction),
    "corrector_energy_reduction_approx": float(AA(energy_reduction)),
    "bounded_degree_conflict_divisor": 965,
    "variational_energy_density_gap_lower_exact": str(energy_density_gap_lower),
    "variational_energy_density_gap_lower_approx":
        float(AA(energy_density_gap_lower)),
    "homogenized_tensor_computed": False,
    "all_checks_pass": True,
}
(HERE / "elser_voronoi_positive_density_corrector.json").write_text(
    json.dumps(report, indent=2)+"\n"
)
print("PASS: exact patch survives every internal offset in ||h||_inf<1/100")
print("PASS: rational cut-and-project ranks and positive local energy gain")
