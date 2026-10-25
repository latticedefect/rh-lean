import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


checks = {}


def verify(name, condition):
    checks[name] = bool(condition)
    if not checks[name]:
        raise AssertionError(name)


def simplify_matrix(matrix):
    return matrix.applyfunc(sp.simplify)


def commutator(first, second):
    return first * second - second * first


def operator_matrix(action, dimension):
    columns = []
    for row in range(dimension):
        for column in range(dimension):
            basis = sp.zeros(dimension)
            basis[row, column] = 1
            columns.append(action(basis).reshape(dimension**2, 1))
    return sp.Matrix.hstack(*columns)


identity = sp.eye(3)
cycle = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
gell_mann = [
    sp.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 0]]),
    sp.Matrix([[0, -sp.I, 0], [sp.I, 0, 0], [0, 0, 0]]),
    sp.diag(1, -1, 0),
    sp.Matrix([[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
    sp.Matrix([[0, 0, -sp.I], [0, 0, 0], [sp.I, 0, 0]]),
    sp.Matrix([[0, 0, 0], [0, 0, 1], [0, 1, 0]]),
    sp.Matrix([[0, 0, 0], [0, 0, -sp.I], [0, sp.I, 0]]),
    sp.diag(1, 1, -2) / sp.sqrt(3),
]
generators = [matrix / 2 for matrix in gell_mann]
symmetric_vector = sp.ones(3, 1) / sp.sqrt(3)
casimir = simplify_matrix(sum((matrix**2 for matrix in generators), sp.zeros(3)))
cycle_projector = (identity + cycle + cycle**2) / 3
third_action = generators[2] * symmetric_vector
third_norm = sp.simplify((third_action.H * third_action)[0])
mixed_state = identity / 3
verify("cycle_has_order_three", cycle**3 == identity and cycle != identity)
verify("symmetric_vector_is_cycle_fixed", cycle * symmetric_vector == symmetric_vector)
verify("cycle_projector_rank_one", cycle_projector.rank() == 1)
verify("fundamental_has_no_singlet", sp.Matrix.vstack(*generators).rank() == 3)
verify("symmetric_vector_not_su3_singlet", third_norm == sp.Rational(1, 6))
verify("fundamental_casimir", casimir == sp.Rational(4, 3) * identity)
verify("mixed_state_mean_charges_zero", all(sp.trace(mixed_state * matrix) == 0 for matrix in generators))
verify("mixed_state_charge_squared_nonzero", sp.trace(mixed_state * casimir) == sp.Rational(4, 3))

defect = sp.diag(1, 0, 0)
averaged_defect = sum((cycle**turn * defect * cycle**(-turn) for turn in range(3)), sp.zeros(3)) / 3
cycle_conjugation = operator_matrix(lambda matrix: commutator(cycle, matrix), 3)
su3_conjugation = sp.Matrix.vstack(*[
    operator_matrix(lambda matrix, generator=generator: commutator(generator, matrix), 3)
    for generator in generators
])
verify("diagonal_defect_cycle_average_is_trace", averaged_defect == identity / 3)
verify("trace_operator_commutes_with_su3", all(commutator(generator, averaged_defect) == sp.zeros(3) for generator in generators))
verify("cycle_fixed_operator_space_dimension_three", 9 - cycle_conjugation.rank() == 3)
verify("su3_fixed_operator_space_dimension_one", 9 - su3_conjugation.rank() == 1)
verify("cycle_operator_is_not_su3_invariant", commutator(generators[2], cycle) != sp.zeros(3))
tensor_generators = [
    sp.kronecker_product(generator, identity) - sp.kronecker_product(identity, generator.T)
    for generator in generators
]
trace_vector = identity.reshape(9, 1) / sp.sqrt(3)
tensor_casimir = simplify_matrix(sum((matrix**2 for matrix in tensor_generators), sp.zeros(9)))
tensor_spectrum = tensor_casimir.eigenvals()
verify("trace_vector_is_singlet", all(simplify_matrix(matrix * trace_vector) == sp.zeros(9, 1) for matrix in tensor_generators))
verify("tensor_product_has_exactly_one_singlet", 9 - sp.Matrix.vstack(*tensor_generators).rank() == 1)
verify("tensor_casimir_singlet_plus_octet", tensor_spectrum == {sp.Integer(0): 1, sp.Integer(3): 8})

combined_turn = -cycle
verify("three_combined_turns_give_spinor_sign", combined_turn**3 == -identity)
verify("six_combined_turns_return_vector", combined_turn**6 == identity)
verify("combined_turn_has_order_six", all(combined_turn**turn != identity for turn in range(1, 6)))
verify("symmetric_spinor_returns_after_two_turns", combined_turn**2 * symmetric_vector == symmetric_vector)

first_braid_image = sp.Matrix([[1, 1], [0, 1]])
second_braid_image = sp.Matrix([[1, 0], [-1, 1]])
braid_turn_image = first_braid_image * second_braid_image
central_twist_image = braid_turn_image**3
verify("sl2_images_satisfy_braid_relation", first_braid_image * second_braid_image * first_braid_image == second_braid_image * first_braid_image * second_braid_image)
verify("sl2_central_twist_is_minus_identity", central_twist_image == -sp.eye(2))
verify("sl2_central_twist_commutes_with_generators", all(commutator(central_twist_image, matrix) == sp.zeros(2) for matrix in [first_braid_image, second_braid_image]))
verify("sl2_braid_turn_has_order_six", braid_turn_image**6 == sp.eye(2) and all(braid_turn_image**turn != sp.eye(2) for turn in range(1, 6)))
twist_patterns = {"electron": (-1, -1, -1), "neutrino": (0, 0, 0), "down": (-1, 0, 0), "up": (1, 1, 0)}
twist_orbits = {name: len(set(itertools.permutations(pattern))) for name, pattern in twist_patterns.items()}
verify("equal_twist_patterns_have_one_arrangement", twist_orbits["electron"] == twist_orbits["neutrino"] == 1)
verify("unequal_twist_patterns_have_three_arrangements", twist_orbits["down"] == twist_orbits["up"] == 3)
su4_colour_generators = [sp.diag(generator, sp.zeros(1)) for generator in generators]
su4_colour_casimir = simplify_matrix(sum((matrix**2 for matrix in su4_colour_generators), sp.zeros(4)))
verify("pati_salam_four_has_one_colour_singlet", 4 - sp.Matrix.vstack(*su4_colour_generators).rank() == 1)
spinor_colour_generators = [
    sp.diag(sp.kronecker_product(sp.eye(2), generator), sp.kronecker_product(sp.eye(2), -generator.T))
    for generator in su4_colour_generators
]
spinor_colour_casimir = simplify_matrix(sum((matrix**2 for matrix in spinor_colour_generators), sp.zeros(16)))
verify("pati_salam_generation_has_four_colour_singlets", 16 - sp.Matrix.vstack(*spinor_colour_generators).rank() == 4)
verify("pati_salam_generation_casimir", spinor_colour_casimir.eigenvals() == {sp.Integer(0): 4, sp.Rational(4, 3): 12})

roots = set()
for first, second in itertools.combinations(range(8), 2):
    for first_sign, second_sign in itertools.product([-1, 1], repeat=2):
        coordinates = [sp.Integer(0)] * 8
        coordinates[first] = sp.Integer(first_sign)
        coordinates[second] = sp.Integer(second_sign)
        roots.add(tuple(coordinates))
for signs in itertools.product([-1, 1], repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.add(tuple(sp.Rational(sign, 2) for sign in signs))


def colour_cycle(root):
    return (root[2], root[0], root[1]) + root[3:]


def inner_product(first, second):
    return sum(left * right for left, right in zip(first, second))


neutral_roots = {root for root in roots if colour_cycle(root) == root}
colour_roots = {
    root for root in roots
    if all(coordinate == 0 for coordinate in root[3:]) and sum(root[:3]) == 0
}
colour_simple_roots = [(1, -1, 0, 0, 0, 0, 0, 0), (0, 1, -1, 0, 0, 0, 0, 0)]
orthogonal_roots = {
    root for root in roots
    if all(inner_product(root, simple) == 0 for simple in colour_simple_roots)
}
root_shift_checks = [
    tuple(coordinate + sign * colour_coordinate for coordinate, colour_coordinate in zip(root, colour)) not in roots
    for root in neutral_roots for colour in colour_roots for sign in [-1, 1]
]
verify("e8_has_240_norm_two_roots", len(roots) == 240 and all(inner_product(root, root) == 2 for root in roots))
verify("cycle_preserves_e8_roots", all(colour_cycle(root) in roots for root in roots))
verify("e8_fixed_root_count_72", len(neutral_roots) == 72)
verify("a2_root_count_six", len(colour_roots) == 6)
verify("fixed_roots_are_exactly_a2_orthogonal", neutral_roots == orthogonal_roots)
verify("no_colour_ladder_connects_neutral_root", all(root_shift_checks))
verify("neutral_root_span_rank_six", sp.Matrix(sorted(neutral_roots)).rank() == 6)
verify("colour_root_span_rank_two", sp.Matrix(sorted(colour_roots)).rank() == 2)
verify("root_partition_72_6_162", not (neutral_roots & colour_roots) and len(roots - neutral_roots - colour_roots) == 162)
neutral_split = [
    sum(all(coordinate == 0 for coordinate in root[:3]) for root in neutral_roots),
    sum(root[0] == sp.Rational(1, 2) for root in neutral_roots),
    sum(root[0] == -sp.Rational(1, 2) for root in neutral_roots),
]
verify("neutral_root_split_40_16_16", neutral_split == [40, 16, 16])

source_path = Path(__file__).parent / "_out/168_section3_discrete_scalar_product_rule.out.txt"
source_bytes = source_path.read_bytes()
matrix_rows = [
    list(map(int, line[1:-1].split()))
    for line in source_bytes.decode().splitlines()
    if line.startswith("[") and line.endswith("]")
][:15]
brandt = sp.Matrix(matrix_rows)
spectral_parameter = sp.Symbol("spectral_parameter")
characteristic = brandt.charpoly(spectral_parameter).as_poly()
golden_kernel = (brandt**2 + brandt - sp.eye(15)).nullspace()
verify("brandt_input_is_fifteen_dimensional", brandt.shape == (15, 15))
verify("brandt_row_sums_three", brandt * sp.ones(15, 1) == 3 * sp.ones(15, 1))
verify("brandt_spectrum_is_simple", sp.gcd(characteristic, characteristic.diff()).degree() == 0)
verify("brandt_golden_sector_dimension_two", len(golden_kernel) == 2)

result = {
    "receipt": "169_colour_cycle_singlet_and_braid",
    "arithmetic": "exact SymPy rational and algebraic arithmetic",
    "sympy_version": sp.__version__,
    "checks_passed": len(checks),
    "checks": checks,
    "fundamental": {
        "cycle_fixed_dimension": 1,
        "su3_singlet_dimension": 0,
        "T3_on_symmetric_vector": str(third_action),
        "T3_action_squared_norm": str(third_norm),
        "casimir": "4/3",
    },
    "operator_or_triplet_antitriplet": {
        "cycle_fixed_dimension": 3,
        "su3_singlet_dimension": 1,
        "casimir_multiplicities": {str(value): multiplicity for value, multiplicity in tensor_spectrum.items()},
    },
    "winding": {
        "internal_cycle_operator_order": 3,
        "combined_spin_half_and_cycle_operator_order": 6,
        "assumption": "Each internal turn is also a physical 2pi spin rotation; not established by this calculation.",
    },
    "e8": {
        "root_count": len(roots),
        "neutral_root_count": len(neutral_roots),
        "neutral_rank": 6,
        "colour_root_count": len(colour_roots),
        "mixed_root_count": len(roots - neutral_roots - colour_roots),
        "neutral_split": neutral_split,
        "root_shift_nonmembership_checks": len(root_shift_checks),
        "scope": "Root generators centralize the specified A2; no lepton-state embedding or physical colour identification derived.",
    },
    "full_braid_and_existing_matter_routes": {
        "sl2_braid_turn": str(braid_turn_image),
        "central_twist_image": str(central_twist_image),
        "scope": "An exact SL(2,Z) image of B3, not a faithful representation or a derivation of spatial spin.",
        "twist_pattern_permutation_orbits": twist_orbits,
        "pati_salam_generation_colour_singlets": 4,
        "pati_salam_generation_coloured_dimensions": 12,
        "embedding_boundary": "The SU(3) inside this SO(10)/Pati-Salam matter representation cannot be the same action as an external A2 acting trivially on an entire neutral 16.",
    },
    "brandt": {
        "source": source_path.name,
        "source_sha256": hashlib.sha256(source_bytes).hexdigest(),
        "characteristic_polynomial": str(sp.factor(characteristic.as_expr())),
        "golden_kernel_dimension": len(golden_kernel),
        "scope": "Simple spectrum excludes a nontrivial su3 representation commuting with this fixed operator on this same 15-dimensional space only.",
    },
}
print(json.dumps(result, indent=2))
