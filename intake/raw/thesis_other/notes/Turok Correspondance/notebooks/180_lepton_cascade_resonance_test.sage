from sage.all import *
from itertools import combinations, product
from pathlib import Path
import json

directory = Path(__file__).resolve().parent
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


def signed_pair_roots(rank):
    roots = []
    for first, second in combinations(range(rank), 2):
        for first_sign, second_sign in product([1, -1], repeat=2):
            root = [0] * rank
            root[first], root[second] = first_sign, second_sign
            roots.append(vector(QQ, root))
    return roots


roots_e8 = signed_pair_roots(8)
for signs in product([1, -1], repeat=8):
    if signs.count(-1) % 2 == 0:
        roots_e8.append(vector(QQ, [QQ(sign) / 2 for sign in signs]))

graphs = {}
receipt["root_graphs"] = {}
for name, roots, rank in [("E8", roots_e8, 8), ("D16", signed_pair_roots(16), 16)]:
    coordinates = matrix(QQ, roots)
    inner_products = coordinates * coordinates.transpose()
    adjacency = matrix(ZZ, inner_products.nrows(), inner_products.ncols(),
                       [int(entry == 1) for entry in inner_products.list()])
    count = len(roots)
    check(name + "_distinct", len(set(map(tuple, roots))) == count)
    check(name + "_norms", all(root * root == 2 for root in roots))
    check(name + "_degree", adjacency * vector(ZZ, [1] * count) == vector(ZZ, [56] * count))
    check(name + "_coordinate_gram", coordinates.transpose() * coordinates == 60 * identity_matrix(QQ, rank))
    check(name + "_coordinate_eigenvalue", adjacency * coordinates == 28 * coordinates)
    spectrum = adjacency.charpoly().roots(ZZ)
    check(name + "_integer_spectrum_complete", sum(multiplicity for value, multiplicity in spectrum) == count)
    positive_laplacian = [56 - value for value, multiplicity in spectrum if value < 56]
    check(name + "_positive_laplacian_extrema", min(positive_laplacian) == 28 and max(positive_laplacian) == 60)
    graphs[name] = (coordinates, adjacency)
    receipt["root_graphs"][name] = dict(
        rank=rank, root_count=count, degree=56, coordinate_eigenvalue=28,
        coordinate_laplacian_eigenvalue=28, coordinate_squared_laplacian_eigenvalue=784,
        adjacency_spectrum=[[int(value), int(multiplicity)] for value, multiplicity in sorted(spectrum)],
    )
    report(name + " adjacency spectrum (eigenvalue, multiplicity)", receipt["root_graphs"][name]["adjacency_spectrum"])

receipt["direct_sums"] = []
for copies in [1, 2, 3]:
    coordinates = block_diagonal_matrix([graphs["E8"][0]] * copies)
    adjacency = block_diagonal_matrix([graphs["E8"][1]] * copies)
    rank = 8 * copies
    check(f"rank{rank}_gram", coordinates.transpose() * coordinates == 60 * identity_matrix(QQ, rank))
    check(f"rank{rank}_coordinate_mode", adjacency * coordinates == 28 * coordinates)
    receipt["direct_sums"].append(dict(rank=rank, copies=copies, coordinate_mode_dimension=rank,
                                      coordinate_laplacian_eigenvalue=28, root_count=240 * copies))
report("E8 direct-sum coordinate Laplacian eigenvalue at ranks 8,16,24", [28, 28, 28])

series_ring = PowerSeriesRing(QQ, "series_variable", default_prec=7)
series_variable = series_ring.gen()
eisenstein = 1 + sum(240 * sum(divisor**3 for divisor in divisors(index)) * series_variable**index
                    for index in range(1, 7))
eisenstein = eisenstein.add_bigoh(7)
delta_form = series_variable * prod((1 - series_variable**index)**24 for index in range(1, 7))
leech_theta = eisenstein**3 - 720 * delta_form
check("rank16_norm2_count", (eisenstein**2)[1] == 480)
check("rank24_direct_sum_norm2_count", (eisenstein**3)[1] == 720)
check("leech_rootless", leech_theta[1] == 0)
check("leech_norm4_count", leech_theta[2] == 196560)
check("weight8_cusp_dimension", CuspForms(1, 8).dimension() == 0)
check("weight12_cusp_dimension", CuspForms(1, 12).dimension() == 1)
receipt["theta_control"] = dict(e8_cubed_norm2=720, leech_norm2=0, leech_norm4=196560,
                                 scope="Theta coefficient checks, not an excitation Hamiltonian for Leech")
receipt["uncoupled_graph_frequency_bounds"] = dict(
    positive_laplacian_min=28, positive_laplacian_max=60,
    maximum_frequency_ratio_for_laplacian_potential="sqrt(15/7)",
    maximum_frequency_ratio_for_squared_laplacian_potential="15/7",
    scope="Common kinetic normalization and graph scale, positive modes only, E8 direct sums and D16 root graph; not Leech or defect-modified graphs",
)

polynomial_ring = PolynomialRing(QQ, "spectral_variable")
spectral_variable = polynomial_ring.gen()
golden_polynomial = spectral_variable**2 + spectral_variable - 1
polynomials = {}
receipt["brandt_levels"] = {}
for level in [167, 197, 263, 349]:
    brandt = matrix(ZZ, BrandtModule(level).hecke_matrix(2))
    polynomial = polynomial_ring(brandt.charpoly())
    polynomials[level] = polynomial
    check(f"level{level}_nonnegative", all(entry >= 0 for entry in brandt.list()))
    check(f"level{level}_spectral_radius_three", max(sum(abs(entry) for entry in row) for row in brandt.rows()) == 3 and polynomial(3) == 0)
    check(f"level{level}_positive_closed_walk", (brandt**2).trace() > 0)
    remainder = polynomial % golden_polynomial
    check(f"level{level}_golden_membership", (remainder == 0) == (level == 167))
    receipt["brandt_levels"][str(level)] = dict(dimension=brandt.nrows(), golden_remainder=str(remainder),
                                               trace_square=int((brandt**2).trace()), spectral_radius=3)
    receipt["brandt_levels"][str(level)]["dimension"] = int(brandt.nrows())
    report(f"p={level} golden remainder", remainder)

cases = {
    "muon": (263, QQ(144) / 13, QQ(3) / 13, [0, -1, -22, 35, 9, -85, -53, 116]),
    "tau_integer_rule": (349, QQ(305) / 18, QQ(305) / 432, [0, -21, -34, -49, 89, -103, -116, 86]),
    "tau_historical": (349, QQ(305) / 18, QQ(33) / 46, [0, -21, -34, -49, 89, -103, -116, 86]),
}


def solve_case(parameters, precision):
    level, backbone, stiffness, digits = parameters
    real_field = RealField(precision)
    golden_ratio = (1 + real_field(5).sqrt()) / 2
    log_golden = golden_ratio.log()
    polynomial = polynomials[level].change_ring(real_field)
    first_derivative = polynomial.derivative()
    second_derivative = first_derivative.derivative()
    correction = sum(QQ(digit) / QQ(240)**(index + 1) for index, digit in enumerate(digits))

    def response(mass_ratio):
        return mass_ratio * first_derivative(mass_ratio) / polynomial(mass_ratio) - polynomial.degree()

    def fixed_map(depth):
        return real_field(backbone + correction) + real_field(stiffness) * response(golden_ratio**depth)

    depth = real_field(backbone)
    for iteration in range(200):
        next_depth = fixed_map(depth)
        if abs(next_depth - depth) < real_field(2)**(-precision + 35):
            depth = next_depth
            break
        depth = next_depth
    else:
        raise AssertionError("Fixed point failed to converge")
    mass_ratio = golden_ratio**depth
    log_derivative = first_derivative(mass_ratio) / polynomial(mass_ratio)
    response_derivative = log_derivative + mass_ratio * (second_derivative(mass_ratio) / polynomial(mass_ratio) - log_derivative**2)
    slope = real_field(stiffness) * log_golden * mass_ratio * response_derivative
    step = real_field(2)**(-precision // 4)
    numerical_slope = (fixed_map(depth + step) - fixed_map(depth - step)) / (2 * step)
    assert abs(numerical_slope - slope) < real_field(2)**(-precision // 3)
    assert abs(depth - fixed_map(depth)) < real_field(2)**(-precision + 40)
    assert mass_ratio > 3 and -1 < slope < 0
    return dict(depth=depth, mass_ratio=mass_ratio, mass_MeV=real_field("0.51099895000") * mass_ratio,
                fixed_point_slope=slope, response_to_additive_depth=1 / (1 - slope),
                unit_potential_curvature=1 - slope,
                determinant_normalized_action_curvature=log_golden / real_field(stiffness) * (1 - slope),
                ward_factor=1 - 3 / mass_ratio,
                determinant=polynomial(mass_ratio) / mass_ratio**polynomial.degree(),
                residual=abs(depth - fixed_map(depth)))


receipt["leptons"] = {}
solutions = {}
for name, parameters in cases.items():
    lower_precision = solve_case(parameters, 200)
    solution = solve_case(parameters, 320)
    solutions[name] = solution
    check(name + "_precision_crosscheck", abs(solution["mass_ratio"] - lower_precision["mass_ratio"]) < RealField(320)(2)**(-150))
    check(name + "_positive_determinant", solution["determinant"] > 0)
    receipt["leptons"][name] = {key: str(value) for key, value in solution.items()}
    receipt["leptons"][name].update(level=parameters[0], backbone=str(parameters[1]), stiffness=str(parameters[2]), digits=parameters[3])
    for key in ["mass_ratio", "fixed_point_slope", "determinant_normalized_action_curvature", "ward_factor"]:
        report(name + " " + key, solution[key].str(digits=22))

muon = solutions["muon"]
tau = solutions["tau_integer_rule"]
target_ratio = tau["mass_ratio"] / muon["mass_ratio"]
curvature_ratio = tau["determinant_normalized_action_curvature"] / muon["determinant_normalized_action_curvature"]
receipt["conditional_oscillator_test"] = dict(
    assumption="Common kinetic coefficient and common energy conversion in the n coordinate of the determinant-normalized action; not derived by the thesis mass equation",
    action="A(n) = log(phi)/(2c) * (n-b-delta)^2 - log det(I-phi^(-n) B)",
    equal_kinetic_frequency_ratio=str(curvature_ratio.sqrt()),
    target_mass_ratio=str(target_ratio),
    required_tau_to_muon_kinetic_ratio=str(curvature_ratio / target_ratio**2),
    unit_potential_equal_kinetic_frequency_ratio=str((tau["unit_potential_curvature"] / muon["unit_potential_curvature"]).sqrt()),
)
report("Equal-kinetic frequency ratio tau/muon (determinant-normalized action)", curvature_ratio.sqrt().str(digits=22))
report("Framework mass ratio tau/muon", target_ratio.str(digits=22))
report("K_tau/K_mu required for that oscillator identification", (curvature_ratio / target_ratio**2).str(digits=22))
receipt["checks"] = checks
receipt["status"] = "Exact finite checks and conditional numerical controls; no lepton excitation spectrum or physical kinetic term derived"
report("Checks passed", len(checks))
(output / "180_lepton_cascade_resonance_test.json").write_text(json.dumps(receipt, indent=2) + "\n")
(output / "180_lepton_cascade_resonance_test.txt").write_text("\n".join(lines) + "\n")
