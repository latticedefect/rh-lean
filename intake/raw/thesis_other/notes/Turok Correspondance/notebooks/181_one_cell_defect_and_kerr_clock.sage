from sage.all import *
from pathlib import Path
import json

directory = Path(__file__).resolve().parent
thesis = directory.parents[2]
output = directory / "_out"
output.mkdir(exist_ok=True)
checks = {}
receipt = {}
lines = []


def check(name, condition):
    checks[name] = bool(condition)
    assert condition, name


def report(name, value):
    lines.append(f"{name}: {value}")
    print(lines[-1], flush=True)


color_period = 3
phase_period = 143
photon_count = lcm(color_period, phase_period)
electron_count = 4 * 107
check("one_cell_short", photon_count - electron_count == 1)
check("first_joint_closure", next(count for count in range(1, 430)
                                 if count % color_period == count % phase_period == 0) == photon_count)
check("electron_inverse_color_step", electron_count % color_period == color_period - 1)
check("electron_inverse_phase_step", electron_count % phase_period == phase_period - 1)
root_field = CyclotomicField(143)
phase_step = root_field.gen()
check("phase_closes_at_photon", phase_step**photon_count == 1)
check("phase_defect_at_electron", phase_step**electron_count == 1 / phase_step)
receipt["closure"] = dict(photon_cells=int(photon_count), electron_cells=electron_count,
                          color_residue=electron_count % color_period, phase_residue=electron_count % phase_period,
                          phase_deficit_in_turns="1/143",
                          scope="Collective closure deficit, not an established deletion of a particular Brandt basis vertex")
report("One-cell closure residues (color, phase)", [electron_count % color_period, electron_count % phase_period])

module = BrandtModule(167)
brandt = matrix(QQ, module.hecke_matrix(2))
size = brandt.nrows()
identity = identity_matrix(QQ, size)
ones = vector(QQ, [1] * size)
metric_weights = [None] * size
metric_weights[0] = QQ(1)
while any(weight is None for weight in metric_weights):
    progress = False
    for first in range(size):
        for second in range(size):
            if metric_weights[first] is not None and metric_weights[second] is None and brandt[first, second] != 0:
                assert brandt[second, first] != 0
                metric_weights[second] = metric_weights[first] * brandt[first, second] / brandt[second, first]
                progress = True
    assert progress
metric = diagonal_matrix(QQ, metric_weights)
check("weighted_self_adjoint", metric * brandt == brandt.transpose() * metric)
probability = vector(QQ, metric_weights) / sum(metric_weights)
photon = ones.column() * probability.row()
polynomial_ring = PolynomialRing(QQ, "spectral")
spectral = polynomial_ring.gen()
characteristic = polynomial_ring(brandt.charpoly())
golden_factor = spectral**2 + spectral - 1
cofactor = characteristic // golden_factor
projector_polynomial = (cofactor * cofactor.inverse_mod(golden_factor)) % characteristic
golden = sum((coefficient * brandt**index for index, coefficient in enumerate(projector_polynomial)),
             zero_matrix(QQ, size))
matter = identity - photon - golden
projectors = {"photon": photon, "golden": golden, "matter": matter}
for name, projector in projectors.items():
    check(name + "_idempotent", projector**2 == projector)
    check(name + "_metric_self_adjoint", metric * projector == projector.transpose() * metric)
    check(name + "_commutes_with_brandt", projector * brandt == brandt * projector)
check("sector_ranks", [projector.rank() for projector in projectors.values()] == [1, 2, 12])
check("sectors_orthogonal", photon * golden == golden * matter == matter * photon == 0)
check("photon_projection", photon * ones == ones and golden * ones == 0)

source_path = thesis / "11_qm_brandt_arithmetic/sage/_out/123c_cm_identification_of_exact_shed.jsonl"
source_row = next(json.loads(line)["row"] for line in source_path.read_text().splitlines()
                  if json.loads(line)["row"]["p"] == 167)
eichler_weights = [1 / weight for weight in metric_weights]
eichler_weights = [weight / min(eichler_weights) for weight in eichler_weights]
hecke_matrices = {degree: module.hecke_matrix(degree) for degree in [2, 3, 5, 7]}
fingerprints = {
    vertex: [str(hecke_matrices[degree][vertex, vertex]) for degree in [2, 3, 5, 7]]
            + [str(eichler_weights[vertex])]
    for vertex in range(size)
}
labels = {}
for old_vertex, fingerprint, invariants, discriminants in source_row["shed_ident"]:
    matches = [vertex for vertex, current in fingerprints.items() if current == fingerprint]
    check("cm_fingerprint_unique_" + str(old_vertex), len(matches) == 1)
    labels[matches[0]] = discriminants
receipt["basis_verification"] = dict(source=str(source_path.relative_to(thesis)),
                                    method="Unique T2,T3,T5,T7 diagonal plus Eichler-weight fingerprint, matched to existing CM receipt",
                                    labels={str(vertex): values for vertex, values in labels.items()},
                                    physical_metric_weights=[str(weight) for weight in metric_weights])

receipt["site_defects"] = []
for vertex in range(size):
    site = zero_matrix(QQ, size)
    site[vertex, vertex] = 1
    coupling = golden * site * matter
    ward_defect = (identity - photon) * site * (identity - photon)
    orbit_b_only = matter * site * matter
    check(f"site{vertex}_ward_zero", ward_defect * ones == 0)
    check(f"site{vertex}_ward_same_cross_coupling", golden * ward_defect * matter == coupling)
    check(f"site{vertex}_pure_matter_no_golden_coupling", golden * orbit_b_only == 0)
    check(f"site{vertex}_ward_metric_self_adjoint", metric * ward_defect == ward_defect.transpose() * metric)
    retained = [index for index in range(size) if index != vertex]
    minor = polynomial_ring(brandt.matrix_from_rows_and_columns(retained, retained).charpoly())
    for strength in [QQ(1) / 143, QQ(1)]:
        perturbed = polynomial_ring((brandt + strength * site).charpoly())
        check(f"site{vertex}_determinant_lemma_{strength}", perturbed == characteristic - strength * minor)
    test_strength = QQ(1) / 143
    ward_characteristic = polynomial_ring((brandt + test_strength * ward_defect).charpoly())
    check(f"site{vertex}_photon_preserved", ward_characteristic(3) == 0)
    squared_coupling_norm = (golden * site * matter * site * golden).trace()
    check(f"site{vertex}_coupling_positive", squared_coupling_norm >= 0)
    row = dict(vertex=vertex, cm_discriminants=labels.get(vertex, []),
               golden_weight=str(golden[vertex, vertex]), photon_weight=str(photon[vertex, vertex]),
               matter_weight=str(matter[vertex, vertex]), golden_matter_rank=int(coupling.rank()),
               squared_weighted_coupling_norm=str(squared_coupling_norm),
               site_minor_coefficients=[str(coefficient) for coefficient in minor],
               golden_factor_after_ward_test=bool(ward_characteristic % golden_factor == 0))
    receipt["site_defects"].append(row)
    report(f"site {vertex}, CM {labels.get(vertex, [])}", {key: row[key] for key in
           ["golden_weight", "golden_matter_rank", "squared_weighted_coupling_norm", "golden_factor_after_ward_test"]})

receipt["defect_scope"] = {
    "input": "Existing receipt 057 site defect; all 15 sites tested; 1/143 is a dimensionless test strength, not a phase-to-potential conversion",
    "ward_control": "Q D Q with Q=I-P_photon is a nonlocal projected control, not a derived microscopic gauge perturbation",
    "remaining_map": "The 428/429 collective deficit has not been identified with a particular Brandt vertex or site-potential strength",
}

receipt["surgery_edge_controls"] = []
for first, second in [(0, 1), (2, 11), (7, 8), (9, 12)]:
    check(f"edge{first}_{second}_exists", brandt[first, second] > 0 and brandt[second, first] > 0)
    direction = vector(QQ, [int(index == first) - int(index == second) for index in range(size)])
    edge_defect = metric_weights[first] * metric.inverse() * direction.column() * direction.row()
    check(f"edge{first}_{second}_ward", edge_defect * ones == 0)
    check(f"edge{first}_{second}_self_adjoint", metric * edge_defect == edge_defect.transpose() * metric)
    row = dict(edge=[first, second], golden_rank=int((golden * edge_defect * golden).rank()),
               golden_matter_rank=int((golden * edge_defect * matter).rank()),
               golden_closed=bool((identity - golden) * edge_defect * golden == 0))
    receipt["surgery_edge_controls"].append(row)
    report("Row-sum-preserving edge change", row)

golden_basis = matrix(QQ, size, 2, lambda row, column:
                      (int(row == 4) - int(row == 6)) if column == 0 else
                      (int(row == 7) - int(row == 8)))
basis_left_inverse = (golden_basis.transpose() * golden_basis).inverse() * golden_basis.transpose()
restricted_brandt = basis_left_inverse * brandt * golden_basis
triangle_direction = vector(QQ, [int(index == 7) - int(index == 8) for index in range(size)])
triangle_defect = triangle_direction.column() * triangle_direction.row()
restricted_triangle = basis_left_inverse * triangle_defect * golden_basis
check("golden_basis_spans", golden * golden_basis == golden_basis and golden_basis.rank() == 2)
check("triangle_preserves_golden_sector", triangle_defect * golden_basis == golden_basis * restricted_triangle)
check("golden_block", restricted_brandt == matrix(QQ, [[0, -1], [-1, -1]]))
check("triangle_block", restricted_triangle == diagonal_matrix(QQ, [0, 2]))
parameter_ring = PolynomialRing(QQ, "edge_strength")
edge_strength = parameter_ring.gen()
deformed_block = restricted_brandt.change_ring(parameter_ring) + edge_strength * restricted_triangle
block_polynomial = deformed_block.charpoly()
check("deformed_golden_polynomial", block_polynomial.list() == [-1, 1 - 2 * edge_strength, 1])
receipt["golden_triangle_pencil"] = dict(
    basis="e4-e6, e7-e8", block=[["0", "-1"], ["-1", "-1+2*edge_strength"]],
    characteristic="T^2+(1-2*edge_strength)T-1",
    scope="Row-sum-preserving weakening of the existing 7-8 edge, with compensating diagonal; not the full normalized Ricci flow",
)
report("Existing triangle-edge golden pencil", receipt["golden_triangle_pencil"])

rational_functions = polynomial_ring.fraction_field()
receipt["golden_effective_operators"] = []
for vertex in [4, 6, 7, 8]:
    site = zero_matrix(QQ, size)
    site[vertex, vertex] = 1
    retained = [index for index in range(size) if index != vertex]
    minor = polynomial_ring(brandt.matrix_from_rows_and_columns(retained, retained).charpoly())
    local_full = rational_functions(minor) / characteristic
    local_photon = rational_functions(photon[vertex, vertex]) / (spectral - 3)
    local_golden = rational_functions((spectral + 1) * golden[vertex, vertex]
                                      + (brandt * golden)[vertex, vertex]) / golden_factor
    local_matter = local_full - local_photon - local_golden
    restricted_site = basis_left_inverse * site * golden_basis
    ward_defect = (identity - photon) * site * (identity - photon)
    for strength in [QQ(1) / 143, QQ(1)]:
        effective_golden = (spectral * identity_matrix(rational_functions, 2)
                            - restricted_brandt.change_ring(rational_functions)
                            - strength / (1 - strength * local_matter) * restricted_site)
        reconstructed = (spectral - 3) * (characteristic // ((spectral - 3) * golden_factor)) * (
            1 - strength * local_matter) * effective_golden.det()
        direct = polynomial_ring((brandt + strength * ward_defect).charpoly())
        check(f"site{vertex}_exact_schur_reconstruction_{strength}", reconstructed == direct)
        check(f"site{vertex}_rank_one_ward_determinant_{strength}",
              direct == characteristic * (1 - strength * (local_golden + local_matter)))
    row = dict(vertex=vertex, local_golden_resolvent=str(local_golden),
               local_matter_resolvent=str(local_matter),
               restricted_site=[[str(entry) for entry in row] for row in restricted_site.rows()],
               effective_operator="x I2 - B_g - [V/(1-V*r_b(x))] D_g",
               scope="Exact Schur complement for the projected site defect, not a derived identification of V or x with a lepton mass")
    receipt["golden_effective_operators"].append(row)
    report(f"site {vertex} golden local response", str(local_golden))
    report(f"site {vertex} matter local response", str(local_matter))

radius_ring = PolynomialRing(QQ, "radius")
radius = radius_ring.gen()
real_field = RealField(200)
receipt["kerr_clock"] = []
for dimension in [8, 16, 24]:
    spin_count = (dimension - 2) // 2
    radius_squared_over_spin_squared = QQ(1) / (dimension - 3)
    extremal_spin_squared = QQ(dimension - 3)
    mass_parameter_twice = QQ(dimension - 2)**spin_count
    horizon_function = (radius**2 + extremal_spin_squared)**spin_count - mass_parameter_twice * radius
    check(f"dimension{dimension}_double_horizon", horizon_function(1) == 0 and horizon_function.derivative()(1) == 0)
    omega_times_spin = QQ(dimension - 3) / (dimension - 2)
    omega_times_radius_squared = QQ(dimension - 3) / (dimension - 2)**2
    check(f"dimension{dimension}_omega_consistent", omega_times_radius_squared == omega_times_spin**2 * radius_squared_over_spin_squared)
    row = dict(dimension=dimension, spin_planes=spin_count,
               radius_squared_over_spin_squared=str(radius_squared_over_spin_squared),
               omega_times_spin=str(omega_times_spin),
               omega_times_radius_squared=str(omega_times_radius_squared),
               omega_times_radius=str(real_field(omega_times_radius_squared).sqrt()),
               fixed_dimension_log_mass_parameter_slope=dimension - 3,
               fixed_dimension_log_omega_slope=-1)
    receipt["kerr_clock"].append(row)
    report(f"Kerr d={dimension}", row)

receipt["clock_scope"] = dict(
    source="Chapter 4 extremality and Chapter 11 receipt 114; Lu-Mei-Pope eqs. 4.14-4.15 at zero cosmological constant",
    horizon_angular_velocity="Omega=a/(r0^2+a^2)",
    fixed_dimension_scaling="r0,a -> s(r0,a), mass parameter -> s^(d-3), Omega -> Omega/s",
    interpretation="Horizon angular velocity is not yet identified with the collective involution rate or projected clock; no dimension-changing dynamics assumed",
)
receipt["checks"] = checks
report("Checks passed", len(checks))
(output / "181_one_cell_defect_and_kerr_clock.json").write_text(json.dumps(receipt, indent=2) + "\n")
(output / "181_one_cell_defect_and_kerr_clock.txt").write_text("\n".join(lines) + "\n")
