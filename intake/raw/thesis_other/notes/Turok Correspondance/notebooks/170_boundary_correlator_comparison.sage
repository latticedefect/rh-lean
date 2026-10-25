from sage.all import BrandtModule, QQ, PolynomialRing, diagonal_matrix, identity_matrix, matrix, vector
from sage.version import version as sage_version
import hashlib
import json


checks = {}


def verify(name, condition):
    checks[name] = bool(condition)
    if not checks[name]:
        raise AssertionError(name)


def block(operator, rows, columns):
    return operator.matrix_from_rows_and_columns(rows, columns)


def schur(operator):
    return block(operator, core_indices, core_indices) - block(operator, core_indices, shed_indices) * block(operator, shed_indices, shed_indices).inverse() * block(operator, shed_indices, core_indices)


def covariance(operator, metric):
    result = operator.inverse() * metric.inverse()
    verify("covariance_symmetry_%s" % len(checks), result == result.transpose())
    return result


def strings(operator):
    return [[str(entry) for entry in row] for row in operator.rows()]


module = BrandtModule(167)
brandt = matrix(QQ, module.hecke_matrix(2))
sheet = matrix(QQ, module.hecke_matrix(167))
size = brandt.nrows()
identity = identity_matrix(QQ, size)
weights = vector(QQ, module.monodromy_weights())
stationary = vector(QQ, [1 / weight for weight in weights])
stationary /= sum(stationary)
metric = diagonal_matrix(stationary)
ones = vector(QQ, [1] * size)
hamiltonian = 3 * identity - brandt
square = hamiltonian**2
core_indices = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
shed_indices = [0, 11, 12]
core_identity = identity_matrix(QQ, len(core_indices))
core_metric = block(metric, core_indices, core_indices)
core_ones = vector(QQ, [1] * len(core_indices))
core_hamiltonian = block(hamiltonian, core_indices, core_indices)
cut_square = core_hamiltonian**2
pinned_square = block(square, core_indices, core_indices)
boundary_penalty = pinned_square - cut_square
golden_projector = (identity - sheet) / 2
core_golden_projector = block(golden_projector, core_indices, core_indices)
golden_basis = (brandt**2 + brandt - identity).right_kernel().basis_matrix().transpose()
core_golden_basis = golden_basis.matrix_from_rows(core_indices)
zero_projector = matrix(QQ, size, size, lambda row, column: stationary[column])
group_inverse = (hamiltonian + zero_projector).inverse() - zero_projector
finite_full_inverse = group_inverse**2
finite_full_covariance = finite_full_inverse * metric.inverse()
finite_core_inverse = block(finite_full_inverse, core_indices, core_indices)
finite_core_covariance = block(finite_full_covariance, core_indices, core_indices)
effective_zero = schur(square)
core_zero_projector = matrix(QQ, len(core_indices), len(core_indices), lambda row, column: QQ(1) / len(core_indices))
core_transverse = core_identity - core_zero_projector
effective_pseudoinverse = (effective_zero + core_zero_projector).inverse() - core_zero_projector
verify("brandt_convention", size == 15 and brandt * ones == 3 * ones)
verify("inherited_weighted_self_adjointness", metric * brandt == brandt.transpose() * metric)
verify("core_metric_is_inherited_not_renormalized", core_metric == QQ(6) / 83 * core_identity)
verify("full_square_rank_fourteen", square.rank() == 14)
verify("golden_projector_rank_two", golden_projector.rank() == 2 and golden_projector**2 == golden_projector)
verify("golden_support_avoids_shed", golden_basis.matrix_from_rows(shed_indices).is_zero())
verify("golden_projector_avoids_shed_rows_and_columns", golden_projector.matrix_from_rows(shed_indices).is_zero() and golden_projector.matrix_from_columns(shed_indices).is_zero())
verify("golden_projector_metric_self_adjoint", metric * golden_projector == golden_projector.transpose() * metric)
verify("golden_subspace_zero_mode_orthogonal", zero_projector * golden_projector == 0 and golden_projector * zero_projector == 0)
verify("golden_core_projector", core_golden_projector.rank() == 2 and core_golden_projector**2 == core_golden_projector)
verify("full_group_inverse_identity", square * finite_full_inverse == identity - zero_projector)
verify("finite_covariance_symmetric", finite_full_covariance == finite_full_covariance.transpose())
verify("boundary_penalty_factorization", boundary_penalty == block(hamiltonian, core_indices, shed_indices) * block(hamiltonian, shed_indices, core_indices))
verify("boundary_penalty_rank_three", boundary_penalty.rank() == 3)
verify("boundary_penalty_positive", boundary_penalty.is_positive_semidefinite())
verify("boundary_penalty_annihilates_golden", boundary_penalty * core_golden_projector == 0)
verify("square_has_no_shed_golden_coupling", block(square, shed_indices, core_indices) * core_golden_projector == 0)
verify("cut_square_positive_definite", (core_metric * cut_square).is_positive_definite())
verify("pinned_square_positive_definite", (core_metric * pinned_square).is_positive_definite())
verify("zero_schur_rank_eleven", effective_zero.rank() == 11)
verify("zero_schur_constant_kernel", effective_zero * core_ones == 0)
verify("zero_schur_positive_semidefinite", (core_metric * effective_zero).is_positive_semidefinite())
verify("zero_schur_pseudoinverse_identity", effective_zero * effective_pseudoinverse == core_transverse)
verify("finite_marginal_matches_schur_on_zero_sum_sources", core_transverse * finite_core_inverse * core_transverse == effective_pseudoinverse)

parameter_ring = PolynomialRing(QQ, "regulator")
regulator = parameter_ring.gen()
fractions = parameter_ring.fraction_field()
golden_inverse_denominator = regulator**2 + 27 * regulator + 121
golden_inverse_numerator = ((regulator + 27) * core_identity - cut_square) * core_golden_projector
verify("golden_regulated_inverse_universal", (cut_square + regulator * core_identity) * golden_inverse_numerator == golden_inverse_denominator * core_golden_projector)
verify("golden_inverse_trace_universal", golden_inverse_numerator.trace() == 2 * regulator + 27)
symbolic_square = square.change_ring(fractions) + regulator * identity.change_ring(fractions)
symbolic_effective = schur(symbolic_square)
verify("schur_golden_kernel_equality_all_regulators", symbolic_effective * core_golden_projector == (cut_square + regulator * core_identity) * core_golden_projector)
verify("pinned_golden_kernel_equality_all_regulators", (pinned_square + regulator * core_identity) * core_golden_projector == (cut_square + regulator * core_identity) * core_golden_projector)
shifted_gold_denominator = (regulator**2 + 7 * regulator + 11)**2
shifted_gold_numerator = (2 * regulator**2 + 14 * regulator + 27) * core_golden_projector - ((core_hamiltonian + regulator * core_identity)**2 * core_golden_projector)
verify("shifted_square_golden_inverse_universal", (core_hamiltonian + regulator * core_identity)**2 * shifted_gold_numerator == shifted_gold_denominator * core_golden_projector)
verify("shifted_square_trace_numerator", shifted_gold_numerator.trace() == 2 * regulator**2 + 14 * regulator + 27)

source = vector(QQ, [0] * len(core_indices))
source[core_indices.index(1)] = 1
source[core_indices.index(2)] = -1
verify("local_contrast_is_zero_sum", sum(source) == 0)
verify("local_contrast_has_no_golden_component", core_golden_projector * source == 0)
regulated_rows = []
for shift in [QQ(1) / 100, QQ(1) / 10, QQ(1), QQ(10)]:
    full_kernel = square + shift * identity
    cut_kernel = cut_square + shift * core_identity
    pinned_kernel = pinned_square + shift * core_identity
    effective_kernel = schur(full_kernel)
    full_covariance = covariance(full_kernel, metric)
    cut_covariance = covariance(cut_kernel, core_metric)
    pinned_covariance = covariance(pinned_kernel, core_metric)
    effective_covariance = covariance(effective_kernel, core_metric)
    marginal_covariance = block(full_covariance, core_indices, core_indices)
    tag = "regulator_%s" % shift
    verify(tag + "_schur_inverse_equals_marginal", effective_covariance == marginal_covariance)
    verify(tag + "_weighted_action_schur", core_metric * effective_kernel == schur(metric * full_kernel))
    verify(tag + "_pinned_is_conditioning", pinned_covariance == marginal_covariance - block(full_covariance, core_indices, shed_indices) * block(full_covariance, shed_indices, shed_indices).inverse() * block(full_covariance, shed_indices, core_indices))
    verify(tag + "_three_full_covariances_differ", cut_covariance != pinned_covariance and cut_covariance != marginal_covariance and pinned_covariance != marginal_covariance)
    verify(tag + "_cut_minus_pinned_psd", (cut_covariance - pinned_covariance).is_positive_semidefinite())
    verify(tag + "_marginal_minus_pinned_psd", (marginal_covariance - pinned_covariance).is_positive_semidefinite())
    expected_golden = golden_inverse_numerator(shift) / golden_inverse_denominator(shift)
    golden_covariances = []
    for name, covariance_matrix in [("cut", cut_covariance), ("pinned", pinned_covariance), ("marginal", marginal_covariance)]:
        response = covariance_matrix * core_metric
        verify(tag + "_" + name + "_golden_response", response * core_golden_projector == expected_golden)
        verify(tag + "_" + name + "_golden_cross_covariance_zero", core_golden_projector * covariance_matrix * (core_identity - core_golden_projector) == 0)
        golden_covariances.append(str((core_golden_projector * response).trace()))
    regulated_rows.append({
        "regulator": str(shift),
        "golden_response_traces": golden_covariances,
        "local_contrast_variance": {
            "cut": str(source * cut_covariance * source),
            "pinned": str(source * pinned_covariance * source),
            "marginal": str(source * marginal_covariance * source),
        },
    })

cut_covariance_zero = covariance(cut_square, core_metric)
pinned_covariance_zero = covariance(pinned_square, core_metric)
zero_covariances = {"cut": cut_covariance_zero, "pinned": pinned_covariance_zero, "marginal_finite_part": finite_core_covariance}
zero_rows = {}
for name, covariance_matrix in zero_covariances.items():
    verify(name + "_zero_golden_response", covariance_matrix * core_metric * core_golden_projector == golden_inverse_numerator(0) / 121)
    verify(name + "_zero_golden_trace", (core_golden_projector * covariance_matrix * core_metric).trace() == QQ(27) / 121)
    variance = source * covariance_matrix * source
    zero_rows[name] = {"variance_exact": str(variance), "variance_decimal": float(variance)}
verify("zero_local_variances_differ", len({row["variance_exact"] for row in zero_rows.values()}) == 3)
verify("pinned_covariance_differs_beyond_golden", (cut_covariance_zero - pinned_covariance_zero).rank() == 3)
verify("zero_full_covariance_residue", zero_projector * metric.inverse() == matrix(QQ, size, size, lambda row, column: 1))
verify("core_finite_part_not_unqualified_pseudoinverse", finite_core_inverse != effective_pseudoinverse)

boundary_projector = diagonal_matrix(QQ, [1 if index in shed_indices else 0 for index in range(size)])
boundary_tests = []
for stiffness in [QQ(1) / 3, QQ(1), QQ(7)]:
    softened_kernel = square + stiffness * boundary_projector
    softened_covariance = covariance(softened_kernel, metric)
    verify("pinning_%s_positive_definite" % stiffness, (metric * softened_kernel).is_positive_definite())
    verify("pinning_%s_golden_unchanged" % stiffness, softened_covariance * metric * golden_projector == finite_full_inverse * golden_projector)
    boundary_tests.append(str(stiffness))

perturbation_edge = None
for first_position, first_vertex in enumerate(core_indices):
    for second_vertex in core_indices[first_position + 1:]:
        if brandt[first_vertex, second_vertex] > 0:
            difference = vector(QQ, [0] * size)
            difference[first_vertex] = 1
            difference[second_vertex] = -1
            if golden_projector * difference != 0:
                perturbation_edge = (first_vertex, second_vertex)
                break
    if perturbation_edge is not None:
        break
verify("bulk_control_edge_found", perturbation_edge is not None)
perturbation_strength = QQ(1) / 10
perturbed_hamiltonian = hamiltonian - perturbation_strength * difference.column() * difference.row()
perturbed_brandt = 3 * identity - perturbed_hamiltonian
verify("bulk_control_preserves_row_sums", perturbed_brandt * ones == 3 * ones)
verify("bulk_control_preserves_nonnegative_hopping", all(entry >= 0 for entry in perturbed_brandt.list()))
verify("bulk_control_preserves_detailed_balance", metric * perturbed_brandt == perturbed_brandt.transpose() * metric)
golden_polynomial = regulator**2 + regulator - 1
verify("bulk_control_removes_golden_factor", parameter_ring(perturbed_brandt.charpoly()).gcd(golden_polynomial).degree() == 0)
perturbed_square = perturbed_hamiltonian**2
perturbed_cut = block(perturbed_hamiltonian, core_indices, core_indices)**2 + core_identity
perturbed_pinned = block(perturbed_square, core_indices, core_indices) + core_identity
perturbed_full_covariance = covariance(perturbed_square + identity, metric)
perturbed_marginal = block(perturbed_full_covariance, core_indices, core_indices)
perturbed_cut_covariance = covariance(perturbed_cut, core_metric)
perturbed_pinned_covariance = covariance(perturbed_pinned, core_metric)
projected_cut = core_golden_projector * perturbed_cut_covariance * core_golden_projector
projected_pinned = core_golden_projector * perturbed_pinned_covariance * core_golden_projector
projected_marginal = core_golden_projector * perturbed_marginal * core_golden_projector
verify("bulk_control_breaks_projected_cut_pinned_equality", projected_cut != projected_pinned)
verify("bulk_control_breaks_projected_pinned_marginal_equality", projected_pinned != projected_marginal)

result = {
    "receipt": "170_boundary_correlator_comparison",
    "sage_version": sage_version,
    "checks_passed": len(checks),
    "checks": checks,
    "conventions": {
        "action": "one half phi^T Pi (H^2 + regulator I) phi, H=3I-B",
        "coordinate_covariance": "(H^2 + regulator I)^(-1) Pi^(-1)",
        "metric": [str(entry) for entry in stationary],
        "core_metric": "(6/83) I12, inherited without renormalization",
        "core_vertices": core_indices,
        "shed_vertices": shed_indices,
        "matrix_sha256": hashlib.sha256(json.dumps(strings(brandt)).encode()).hexdigest(),
        "cut": "(3I12-Bcc)^2; fixed diagonal 3, not the intrinsic degree Laplacian or row-normalized evolved graph",
        "regulator": "Added to H^2, not to H before squaring. The other pencil is tested separately.",
    },
    "boundary_penalty_nonzero_diagonal": {str(core_indices[index]): str(boundary_penalty[index, index]) for index in range(len(core_indices)) if boundary_penalty[index, index]},
    "golden": {
        "projector_core": strings(core_golden_projector),
        "inverse_trace": "(2 regulator + 27)/(regulator^2 + 27 regulator + 121)",
        "inverse_trace_at_zero": "27/121",
        "shifted_square_inverse_trace": "(2 regulator^2 + 14 regulator + 27)/(regulator^2 + 7 regulator + 11)^2",
        "scope": "Exact equality of the full projected covariance and zero mixed blocks, not just eigenvalues or traces, under all three boundary constructions.",
    },
    "regulated_comparisons": regulated_rows,
    "zero_limit_local_contrast_phi1_minus_phi2": zero_rows,
    "zero_mode": {
        "marginal_covariance_divergence": "ones12 ones12^T / regulator",
        "schur_zero_rank": int(effective_zero.rank()),
        "finite_part_prescription": "Subtract the full uniform pole before restricting; for zero-sum core sources this agrees with the zero-Schur pseudoinverse.",
        "finite_part_is_not_unqualified_schur_pseudoinverse": True,
    },
    "finite_pinning_stiffness_tests": boundary_tests,
    "bulk_perturbation_negative_control": {
        "edge": list(perturbation_edge),
        "strength": str(perturbation_strength),
        "operation": "Decrease both directed core-edge weights by 1/10 and add the lost weight to the two self-loops.",
        "preserves": "Nonnegative B, row sums three, inherited detailed balance, and the uniform zero mode.",
        "result": "Golden characteristic factor and equality of covariances projected onto the original golden subspace both fail.",
    },
    "limitations": [
        "Static positive Gaussian quadratic model, not the indefinite Krein path integral.",
        "No continuum fourth-order boundary problem, plasma coupling, or primordial tilt derived.",
        "Golden protection is for this fixed matrix and chosen cut; arbitrary bulk perturbations or evolved weights are not covered.",
        "The zero-mode subtraction fixes a prescription; local field variances do not have a regulator-free marginal limit.",
    ],
}
print(json.dumps(result, indent=2))
