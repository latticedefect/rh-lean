#!/usr/bin/env python3
"""Exact p=167 Hom-lattice degree-two shell export.

Run with Sage's Python, for example:

  DOT_SAGE=/tmp/codex-sage-homshell OPENBLAS_NUM_THREADS=1 \
    /opt/homebrew/Caskroom/miniconda/base/bin/sage -python \
    RHClose/verification/September06HomShellExport.py

The shell vectors are derived from BrandtModule(167).right_ideals().  The
literal Lean B167 matrix and weights are parsed only to audit Sage's class
order and, after enumeration, to compare the independently obtained counts.
"""

from sage.all import BrandtModule, QQ, ZZ, matrix
import sage.version

import hashlib
import itertools
import json
import math
from pathlib import Path
import re
from datetime import datetime, timezone


P = 167
DEGREE = 2
EXPECTED_CLASSES = 15
MAX_TOTAL_BOX_POINTS = 10_000_000

SCRIPT_PATH = Path(__file__).resolve()
LEAN_RH_ROOT = SCRIPT_PATH.parents[2]
THESIS_ROOT = SCRIPT_PATH.parents[4]
SOURCE68_PATH = LEAN_RH_ROOT.parent / "sage/68_brandt_theta_degree_form.sage"
B167_PATH = THESIS_ROOT / "lean/Framework/Brandt/BrandtMatrix167.lean"
WEIGHTS_PATH = THESIS_ROOT / "lean/Framework/Bedrock/BrandtOperator.lean"
JSON_PATH = SCRIPT_PATH.with_suffix(".json")


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rational_data(value):
    value = QQ(value)
    return {"num": int(value.numerator()), "den": int(value.denominator())}


def rational_matrix_data(value):
    return [[rational_data(value[i, j]) for j in range(value.ncols())]
            for i in range(value.nrows())]


def integer_matrix_data(value):
    assert value.base_ring() is ZZ or value.denominator() == 1
    return [[int(value[i, j]) for j in range(value.ncols())]
            for i in range(value.nrows())]


def quaternion_coordinates(value):
    coordinates = list(value)
    assert len(coordinates) == 4
    return [rational_data(x) for x in coordinates]


def parse_b167(path):
    text = path.read_text()
    match = re.search(
        r"def B167\s*:.*?!!\[(.*?)\]\s*\n\s*/-- The explicit Brandt matrix \$B_3",
        text,
        flags=re.DOTALL,
    )
    if match is None:
        raise RuntimeError("could not isolate literal B167 matrix")
    rows = []
    for raw_row in match.group(1).split(";"):
        row = [int(x) for x in re.findall(r"-?\d+", raw_row)]
        if row:
            rows.append(row)
    if len(rows) != EXPECTED_CLASSES or any(len(row) != EXPECTED_CLASSES for row in rows):
        raise RuntimeError("parsed B167 does not have shape 15 x 15")
    return matrix(ZZ, rows)


def parse_brandt_weights(path):
    text = path.read_text()
    match = re.search(
        r"def brandtWeights\s*:.*?\n(.*?)(?=\n\s*/-- The diagonal weight matrix)",
        text,
        flags=re.DOTALL,
    )
    if match is None:
        raise RuntimeError("could not isolate brandtWeights definition")
    body = match.group(1)
    default_match = re.search(r"\|\s*_\s*=>\s*(-?\d+)", body)
    if default_match is None:
        raise RuntimeError("could not parse brandtWeights default")
    weights = [int(default_match.group(1))] * EXPECTED_CLASSES
    for index, value in re.findall(r"\|\s*⟨(\d+),\s*_⟩\s*=>\s*(-?\d+)", body):
        weights[int(index)] = int(value)
    return weights


def exact_coordinate_bounds(hessian_inverse):
    """Bounds for x^T H x = 4: x_k^2 <= 4 (H^-1)_kk."""
    square_bounds = [QQ(4) * hessian_inverse[k, k] for k in range(4)]
    assert all(bound >= 0 for bound in square_bounds)
    absolute_bounds = [math.isqrt(int(bound.floor())) for bound in square_bounds]
    return square_bounds, absolute_bounds


def form_key(value):
    return tuple(QQ(value[i, j]) for i in range(value.nrows())
                 for j in range(value.ncols()))


def main():
    lean_b167 = parse_b167(B167_PATH)
    lean_weights = parse_brandt_weights(WEIGHTS_PATH)

    brandt = BrandtModule(P)
    sage_b167 = brandt.hecke_matrix(DEGREE)
    ideals = brandt.right_ideals()
    sage_weights = [int(x) for x in brandt.monodromy_weights()]
    ideal_norms = [QQ(ideal.norm()) for ideal in ideals]

    assert brandt.dimension() == EXPECTED_CLASSES
    assert len(ideals) == EXPECTED_CLASSES
    assert sage_b167 == lean_b167, "Sage class order does not match literal Lean B167"
    assert sage_weights == lean_weights, "Sage class weights do not match Lean weights"
    assert all(sum(sage_b167[i, j] for j in range(EXPECTED_CLASSES)) == 3
               for i in range(EXPECTED_CLASSES))

    algebra = brandt.quaternion_algebra()
    algebra_a, algebra_b = algebra.invariants()
    ideal_records = []
    for index, ideal in enumerate(ideals):
        basis = ideal.basis()
        assert len(basis) == 4
        ideal_records.append({
            "index": index,
            "norm": rational_data(ideal_norms[index]),
            "basis_in_quaternion_1_i_j_k": [quaternion_coordinates(x) for x in basis],
        })

    # Pass one constructs all 225 forms and proves finite coordinate boxes.  It
    # does not consult entries of B167 to construct a form or choose a count.
    forms = []
    raw_keys = set()
    reduced_keys = set()
    total_box_points = 0
    maximum_box_points = 0
    maximum_coordinate_bound = 0
    minimum_leading_minor = None

    for i in range(EXPECTED_CLASSES):
        for j in range(EXPECTED_CLASSES):
            hom_ideal = ideals[i].multiply_by_conjugate(ideals[j])
            hom_basis = hom_ideal.basis()
            raw_gram = matrix(
                QQ,
                4,
                4,
                lambda k, ell: (
                    hom_basis[k] * hom_basis[ell].conjugate()
                ).reduced_trace() / 2,
            )
            normalized_gram = raw_gram / (ideal_norms[i] * ideal_norms[j])
            hessian_qq = 2 * normalized_gram
            assert hessian_qq.denominator() == 1
            hessian = matrix(ZZ, hessian_qq)
            assert hessian.is_symmetric()

            leading_minors = [hessian_qq[:k, :k].det() for k in range(1, 5)]
            assert all(value > 0 for value in leading_minors)
            local_minimum = min(leading_minors)
            minimum_leading_minor = (
                local_minimum if minimum_leading_minor is None
                else min(minimum_leading_minor, local_minimum)
            )

            hessian_inverse = hessian_qq.inverse()
            square_bounds, absolute_bounds = exact_coordinate_bounds(hessian_inverse)
            box_points = math.prod(2 * bound + 1 for bound in absolute_bounds)
            total_box_points += box_points
            maximum_box_points = max(maximum_box_points, box_points)
            maximum_coordinate_bound = max(maximum_coordinate_bound, *absolute_bounds)

            unimodular = hessian.LLL_gram()
            assert abs(unimodular.det()) == 1
            reduced_hessian = unimodular.transpose() * hessian * unimodular
            assert reduced_hessian.is_symmetric()

            raw_keys.add(form_key(hessian))
            reduced_keys.add(form_key(reduced_hessian))
            forms.append({
                "i": i,
                "j": j,
                "hom_ideal_norm": rational_data(hom_ideal.norm()),
                "hom_ideal_basis_in_quaternion_1_i_j_k": [
                    quaternion_coordinates(x) for x in hom_basis
                ],
                "raw_reduced_norm_gram": rational_matrix_data(raw_gram),
                "normalized_reduced_norm_gram": rational_matrix_data(normalized_gram),
                "normalized_hessian": integer_matrix_data(hessian),
                "leading_principal_minors": [rational_data(x) for x in leading_minors],
                "determinant": rational_data(hessian.det()),
                "inverse_hessian": rational_matrix_data(hessian_inverse),
                "coordinate_square_bounds_for_degree_2": [
                    rational_data(x) for x in square_bounds
                ],
                "coordinate_absolute_bounds": absolute_bounds,
                "enumeration_box_points": box_points,
                "lll_unimodular_transform": integer_matrix_data(unimodular),
                "lll_unimodular_determinant": int(unimodular.det()),
                "lll_reduced_hessian": integer_matrix_data(reduced_hessian),
            })

    estimate = {
        "forms": len(forms),
        "total_enumeration_box_points": total_box_points,
        "maximum_enumeration_box_points": maximum_box_points,
        "maximum_coordinate_absolute_bound": maximum_coordinate_bound,
        "distinct_raw_hessians": len(raw_keys),
        "distinct_lll_reduced_hessian_outputs": len(reduced_keys),
        "minimum_leading_principal_minor": rational_data(minimum_leading_minor),
        "warning": (
            "LLL outputs are exact unimodular reductions but are not asserted "
            "to classify integral forms up to isometry."
        ),
    }
    print("pre-enumeration estimate:", json.dumps(estimate, sort_keys=True))
    if total_box_points > MAX_TOTAL_BOX_POINTS:
        raise RuntimeError(
            "refusing unexpectedly large enumeration: %d points" % total_box_points
        )

    # Pass two exhausts each proven box.  Counts are created before any B167
    # comparison.  Q_H(x)=1/2 x^T H x, hence degree 2 means x^T H x=4.
    counts = [[0] * EXPECTED_CLASSES for _ in range(EXPECTED_CLASSES)]
    for record in forms:
        hessian = matrix(ZZ, record["normalized_hessian"])
        bounds = record["coordinate_absolute_bounds"]
        vectors = []
        ranges = [range(-bound, bound + 1) for bound in bounds]
        for coordinates in itertools.product(*ranges):
            vector = matrix(ZZ, 4, 1, coordinates)
            if (vector.transpose() * hessian * vector)[0, 0] == 2 * DEGREE:
                vectors.append(list(coordinates))
        vectors.sort()
        record["degree_two_vectors"] = vectors
        record["degree_two_count"] = len(vectors)
        counts[record["i"]][record["j"]] = len(vectors)

    derived_brandt = matrix(
        QQ,
        EXPECTED_CLASSES,
        EXPECTED_CLASSES,
        lambda i, j: QQ(counts[i][j]) / (2 * sage_weights[j]),
    )
    count_symmetry = all(
        counts[i][j] == counts[j][i]
        for i in range(EXPECTED_CLASSES) for j in range(EXPECTED_CLASSES)
    )
    theta_match = derived_brandt == sage_b167
    assert count_symmetry
    assert theta_match, "independent degree-two shell counts do not recover B167"

    output = {
        "schema": "September06HomShellExport/v1",
        "generated_at_utc": datetime.now(timezone.utc).isoformat(),
        "provenance": {
            "command_runtime": "sage -python",
            "sage_version": str(sage.version.version),
            "source_script": str(SCRIPT_PATH),
            "source_script_sha256": sha256(SCRIPT_PATH),
            "source68_path": str(SOURCE68_PATH),
            "source68_sha256": sha256(SOURCE68_PATH),
            "lean_b167_path": str(B167_PATH),
            "lean_b167_sha256": sha256(B167_PATH),
            "lean_weights_path": str(WEIGHTS_PATH),
            "lean_weights_sha256": sha256(WEIGHTS_PATH),
            "construction": "BrandtModule(167).right_ideals() in Sage class order",
        },
        "quaternion_algebra": {
            "invariants": [rational_data(algebra_a), rational_data(algebra_b)],
            "ramified_primes": [int(x) for x in algebra.ramified_primes()],
            "is_definite": bool(algebra.is_definite()),
        },
        "parsed_lean_inputs": {
            "B167": integer_matrix_data(lean_b167),
            "brandtWeights": lean_weights,
        },
        "class_order_checks": {
            "class_count": EXPECTED_CLASSES,
            "sage_hecke_matrix_2_equals_literal_lean_B167": bool(sage_b167 == lean_b167),
            "sage_monodromy_weights_equal_literal_lean_weights": bool(
                sage_weights == lean_weights
            ),
            "all_B167_row_sums_equal_3": True,
        },
        "ideal_classes": ideal_records,
        "pre_enumeration_estimate": estimate,
        "degree_convention": {
            "degree": DEGREE,
            "sage_quadratic_form": "Q_H(x) = (1/2) x^T H x",
            "enumerated_equation": "x^T H x = 4",
            "coordinate_bound_proof": (
                "Cauchy-Schwarz in the H inner product gives "
                "x_k^2 <= (x^T H x)(H^-1)_kk = 4(H^-1)_kk."
            ),
        },
        "hom_lattices": forms,
        "derived_degree_two_count_matrix": counts,
        "post_enumeration_checks": {
            "count_matrix_is_symmetric": bool(count_symmetry),
            "count_ij_divided_by_2w_j_equals_B167": bool(theta_match),
            "total_shell_vectors_with_pair_multiplicity": sum(map(sum, counts)),
        },
    }
    JSON_PATH.write_text(json.dumps(output, indent=2, sort_keys=True) + "\n")
    print("post-enumeration checks:", json.dumps(output["post_enumeration_checks"], sort_keys=True))
    print("saved:", JSON_PATH)


if __name__ == "__main__":
    main()
