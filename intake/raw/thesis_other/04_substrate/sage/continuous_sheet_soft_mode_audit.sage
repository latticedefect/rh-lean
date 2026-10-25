"""Continuous versus pressure-driven sheet formation in a fixed-face spring model."""

from sage.all import *
from pathlib import Path
import hashlib
import json
from scipy.integrate import quad


HERE = Path(__file__).resolve().parent
SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
OUTPUT = HERE / "_out" / "continuous_sheet_soft_mode_audit.json"
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


height_ring = PolynomialRing(QQ, "height")
height = height_ring.gen()
face = [vector(height_ring, entries) for entries in
        [(1, 1, 0), (1, 0, 1), (0, 1, 1)]]
centroid = sum(face, vector(height_ring, [0, 0, 0])) / 3
apex = (1 - height) * centroid
relative = matrix(height_ring, [vertex - apex for vertex in face]).transpose()
gram = relative.transpose() * relative
identity = identity_matrix(height_ring, 3)
check("fixed_face_Gram_closed_form",
      gram == identity + (4 * height**2 - 1) / 3 * ones_matrix(height_ring, 3))
check("fixed_face_Gram_determinant", gram.det() == 4 * height**2)
check("signed_six_volume", relative.det() == -2 * height)
check("mirror_metric_is_even", gram(height=-height) == gram)
check("sheet_preserves_two_material_eigenvalues",
      all(gram * direction == direction for direction in
          [vector(height_ring, [1, -1, 0]), vector(height_ring, [0, 1, -1])]))
check("normal_metric_eigenvalue_is_four_height_squared",
      gram * vector(height_ring, [1, 1, 1])
      == 4 * height**2 * vector(height_ring, [1, 1, 1]))
check("sheet_rank_two_with_nonzero_edge_lengths",
      relative(height=0).rank() == 2 and all(value(height=0) == QQ(2)/3 for value in gram.diagonal()))

symbolic_height, symbolic_spring = SR.var("symbolic_height symbolic_spring")
assume(symbolic_height, "real")
assume(symbolic_spring > 0)
length_ratio_symbolic = sqrt(1 + 2 * symbolic_height**2)
hooke_symbolic = symbolic_spring * (length_ratio_symbolic - sqrt(3))**2
force_symbolic = hooke_symbolic.diff(symbolic_height)
check("three_Hooke_springs_reduce_to_exact_height_energy",
      (QQ(3)/2 * symbolic_spring *
       (sqrt(QQ(2)/3) * length_ratio_symbolic - sqrt(2))**2
       - hooke_symbolic).expand().simplify_full() == 0)
check("exact_Hooke_height_force",
      (force_symbolic - 4 * symbolic_spring * symbolic_height *
       (1 - sqrt(3)/length_ratio_symbolic)).simplify_full() == 0)
check("exact_Hooke_height_curvature",
      (force_symbolic.diff(symbolic_height) -
       4 * symbolic_spring * (1 - sqrt(3)/length_ratio_symbolic**3)).simplify_full() == 0)
check("quartic_coefficient_is_positive",
      (hooke_symbolic.diff(symbolic_height, 4)(symbolic_height=0)/24
       - symbolic_spring * sqrt(3)).simplify_full() == 0)
check("quadratic_coefficient_is_negative_without_normal_load",
      (hooke_symbolic.diff(symbolic_height, 2)(symbolic_height=0)/2
       - 2 * symbolic_spring * (1 - sqrt(3))).simplify_full() == 0)

quadratic_field = QuadraticField(3, "root_three", embedding=AA(3).sqrt())
root_three = quadratic_field.gen()
parameters = PolynomialRing(quadratic_field, names=("length_ratio", "spring", "stiffness"))
length_ratio, spring, stiffness = parameters.gens()
field = parameters.fraction_field()
height_square = (length_ratio**2 - 1) / 2
elastic_energy = spring * (length_ratio - root_three)**2
sheet_energy = spring * (1 - root_three)**2
smooth_energy = elastic_energy + stiffness * height_square / 2
preferred_ratio = field(4 * spring * root_three / (4 * spring + stiffness))
completed_square = (spring + stiffness/4) * (length_ratio - preferred_ratio)**2
check("normal_load_energy_is_convex_quadratic_in_length_ratio",
      (field(smooth_energy) - completed_square).derivative(length_ratio) == 0)
critical_stiffness = 4 * spring * (root_three - 1)
check("continuous_threshold_reaches_sheet",
      preferred_ratio(stiffness=critical_stiffness) == 1)
check("unloaded_preferred_shape_is_regular_tetrahedron",
      preferred_ratio(stiffness=0)**2 == 3)
check("continuous_equilibrium_force_vanishes",
      field(4 * spring * (1 - root_three/length_ratio) + stiffness)(
          stiffness=4 * spring * (root_three/length_ratio - 1)) == 0)
continuous_curvature = field(4 * spring * (1 - root_three/length_ratio**3)
                            + 4 * spring * (root_three/length_ratio - 1))
check("continuous_branch_curvature_positive_factorization",
      continuous_curvature == 4 * spring * root_three *
      (length_ratio**2 - 1) / length_ratio**3)

continuous_samples = []
for target_height in [AA(1), AA(1)/2, AA(1)/10, AA(0)]:
    ratio = (1 + 2 * target_height**2).sqrt()
    normal_stiffness = 4 * (AA(3).sqrt()/ratio - 1)
    equilibrium_height_square = (3 / (1 + normal_stiffness/4)**2 - 1) / 2
    check("continuous_exact_sample_" + str(target_height),
          equilibrium_height_square == target_height**2)
    continuous_samples.append({
        "height": str(target_height),
        "normal_stiffness_per_spring": str(normal_stiffness),
        "Gram_eigenvalues": ["1", "1", str(4 * target_height**2)],
    })

pressure_times_height = field(6 * spring * root_three *
                             (length_ratio - 1)**2 / length_ratio)
coexist_stiffness = field(4 * spring *
                         (2 * root_three/(length_ratio * (length_ratio + 1)) - 1))
coexist_energy_difference = (elastic_energy - sheet_energy
                            + coexist_stiffness * height_square / 2
                            + pressure_times_height / 3)
coexist_force_times_height = (
    4 * spring * height_square * (1 - root_three/length_ratio)
    + coexist_stiffness * height_square + pressure_times_height / 3)
check("pressure_coexistence_exact_equal_energy", coexist_energy_difference == 0)
check("pressure_coexistence_exact_stationarity", coexist_force_times_height == 0)
coexist_curvature = 4 * spring * (1 - root_three/length_ratio**3) + coexist_stiffness
check("coexistence_tetrahedron_is_a_strict_local_minimum",
      coexist_curvature == 4 * spring * root_three *
      (2 * length_ratio + 1) * (length_ratio - 1) /
      (length_ratio**3 * (length_ratio + 1)))
check("pressure_shifts_transition_below_smooth_stiffness_threshold",
      critical_stiffness - coexist_stiffness == 4 * spring * root_three *
      (length_ratio - 1) * (length_ratio + 2) /
      (length_ratio * (length_ratio + 1)))
pressure_squared = field(pressure_times_height**2 / height_square)
check("pressure_jump_parameterization",
      pressure_squared == 216 * spring**2 * (length_ratio - 1)**3 /
      (length_ratio**2 * (length_ratio + 1)))
check("coexistence_pressure_increases_monotonically",
      pressure_squared.derivative(length_ratio) / pressure_squared
      == 2 * (2 * length_ratio + 1) /
      (length_ratio * (length_ratio**2 - 1)))

root_three_real = AA(3).sqrt()
jump_ratio = ((1 + 8 * root_three_real).sqrt() - 1) / 2
jump_height = ((jump_ratio**2 - 1)/2).sqrt()
jump_pressure = 6 * root_three_real * (jump_ratio - 1)**2 / (jump_ratio * jump_height)
jump_force = 4 * jump_height * (1 - root_three_real/jump_ratio) + jump_pressure/3
jump_energy = (jump_ratio - root_three_real)**2 + jump_pressure * jump_height/3
check("pure_pressure_transition_has_zero_added_normal_stiffness",
      jump_ratio * (jump_ratio + 1) == 2 * root_three_real)
check("pure_pressure_jump_is_nonzero_and_inside_tetrahedral_interval",
      0 < jump_height < 1)
check("pure_pressure_jump_stationarity", jump_force == 0)
check("pure_pressure_jump_equal_energy", jump_energy == (1 - root_three_real)**2)
check("pure_pressure_jump_stable_height",
      4 * (1 - root_three_real/jump_ratio**3) > 0)

spinodal_ratio = AA(3)**(QQ(1)/6)
spinodal_height = ((spinodal_ratio**2 - 1)/2).sqrt()
spinodal_pressure = 12 * spinodal_height * (root_three_real/spinodal_ratio - 1)
check("pressure_spinodal_has_zero_height_curvature",
      spinodal_ratio**3 == root_three_real)
check("metastability_interval_after_equal_energy",
      0 < jump_pressure < spinodal_pressure < 3)
check("collapsed_sheet_has_positive_one_sided_pressure_slope",
      jump_pressure/3 > 0)

upper_time_bound = 3 / (AA(3) - spinodal_pressure)


def collapse_force(current_height):
    return 4 * current_height * (1 - np_root_three / (1 + 2 * current_height**2)**0.5) + 1


np_root_three = float(root_three_real)
collapse_time, quadrature_error = quad(lambda current_height: 1 / collapse_force(current_height),
                                     0, 1, epsabs=1e-11, epsrel=1e-11)
check("pressure_three_has_finite_time_to_sheet",
      0 < collapse_time < float(upper_time_bound) and quadrature_error < 1e-8)

payload = {
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "sources": [
        "04_substrate/sage/185_tetrahedral_quark_kerr_newman_breaking_limit.sage",
        "04_substrate/sage/186_tetrahedral_sheet_black_mirror_parity.sage",
    ],
    "geometry": {"Gram_eigenvalues": ["1", "1", "4*s^2"], "signed_six_volume": "-2*s"},
    "spring_model": {
        "assumptions": "Fixed triangular face; three equal Hooke springs of rest length sqrt(2); one signed height; no bulk or other strain modes.",
        "energy": "k*(sqrt(1+2*s^2)-sqrt(3))^2",
        "smooth_load": "Gamma*s^2/2",
        "physical_volume_load": "p*abs(s)/3",
        "couplings_not_derived": "k, Gamma, p, mobility, and their relation to Brandt data or Kerr-Newman parameters",
    },
    "continuous": {
        "critical_normal_stiffness": "4*k*(sqrt(3)-1)",
        "equilibrium_height_squared": "max(0,(3/(1+Gamma/(4*k))^2-1)/2)",
        "domain": "k>0, Gamma>=0, p=0",
        "samples": continuous_samples,
    },
    "first_order": {
        "length_ratio": "y=sqrt(1+2*s^2)>1",
        "pressure_times_height": str(pressure_times_height),
        "coexistence_normal_stiffness": str(coexist_stiffness),
        "pure_pressure_height_jump": str(jump_height),
        "pure_pressure_coexistence_p_over_k": str(jump_pressure),
        "pure_pressure_spinodal_height": str(spinodal_height),
        "pure_pressure_spinodal_p_over_k": str(spinodal_pressure),
        "metastability": "Energy preference switches before deterministic loss of the tetrahedral local minimum.",
    },
    "finite_time_control": {
        "parameters": "k=1, Gamma=0, p=3, height mobility=1, initial s=1",
        "time": collapse_time,
        "quadrature_error_estimate": quadrature_error,
        "rigorous_upper_bound": str(upper_time_bound),
        "rule_at_sheet": "Overdamped gradient flow of the even cusp potential sticks at s=0; no mirror crossing is inferred.",
    },
    "status": {
        "continuous_sheet": "Constructed and globally minimizing under smooth normal stiffness with no volume-pressure term.",
        "existing_pressure": "Promotes a finite-height first-order jump, not the continuous critical point.",
        "not_derived": "Bulk spacetime reduction, microscopic constitutive law, KN threshold matching, horizon, or Turok boundary dynamics.",
    },
    "checks": checks,
    "all_pass": all(item["passed"] for item in checks),
}
OUTPUT.parent.mkdir(exist_ok=True)
OUTPUT.write_text(json.dumps(payload, indent=2, default=str) + "\n")
print(json.dumps({"checks": len(checks), "all_pass": payload["all_pass"],
                  "height_jump": str(jump_height), "coexistence_pressure": str(jump_pressure),
                  "spinodal_pressure": str(spinodal_pressure), "collapse_time_p3": collapse_time}, indent=2))
