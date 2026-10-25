#!/usr/bin/env python3
"""Independent exact audit of the E8 golden two-shell adjacency quotient.

This is a small, serial, standard-library computation.  It deliberately does
not import Sage or Lean.  Elements of Q(sqrt(5)) are represented as pairs
``(a, b)`` denoting ``a + b*sqrt(5)``, with ``a`` and ``b`` exact Fractions.

The output is external exact-arithmetic evidence, not Lean certification.
"""

from __future__ import annotations

from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, product
import json
from pathlib import Path
import sys


Q5 = tuple[Fraction, Fraction]
Q5_ZERO: Q5 = (Fraction(0), Fraction(0))
Q5_ONE: Q5 = (Fraction(1), Fraction(0))
SQRT5: Q5 = (Fraction(0), Fraction(1))
PHI: Q5 = (Fraction(1, 2), Fraction(1, 2))


def q5_add(x: Q5, y: Q5) -> Q5:
    return (x[0] + y[0], x[1] + y[1])


def q5_mul(x: Q5, y: Q5) -> Q5:
    # (a + b*sqrt(5)) (c + d*sqrt(5))
    return (x[0] * y[0] + 5 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def q5_inv(x: Q5) -> Q5:
    denominator = x[0] * x[0] - 5 * x[1] * x[1]
    require(denominator != 0, "division by zero in Q(sqrt(5))")
    return (x[0] / denominator, -x[1] / denominator)


def q5_div(x: Q5, y: Q5) -> Q5:
    return q5_mul(x, q5_inv(y))


def q5_square(x: Q5) -> Q5:
    return q5_mul(x, x)


def q5_from_q(x: Fraction | int) -> Q5:
    return (Fraction(x), Fraction(0))


def q5_sum(xs) -> Q5:
    total = Q5_ZERO
    for x in xs:
        total = q5_add(total, x)
    return total


def frac_text(x: Fraction) -> str:
    return str(x.numerator) if x.denominator == 1 else f"{x.numerator}/{x.denominator}"


def q5_json(x: Q5) -> dict[str, str]:
    return {
        "rational": frac_text(x[0]),
        "sqrt5_coefficient": frac_text(x[1]),
        "expression": f"({frac_text(x[0])}) + ({frac_text(x[1])})*sqrt(5)",
    }


def file_sha256(path: Path) -> str:
    digest = sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1 << 16), b""):
            digest.update(block)
    return digest.hexdigest()


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def dot(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> Fraction:
    return sum((a * b for a, b in zip(x, y)), Fraction(0))


def generate_standard_e8_roots() -> tuple[list[tuple[Fraction, ...]], list[str]]:
    """Generate 112 signed coordinate roots and 128 even-parity half roots."""
    roots: list[tuple[Fraction, ...]] = []
    kinds: list[str] = []

    for i, j in combinations(range(8), 2):
        for sign_i, sign_j in product((-1, 1), repeat=2):
            coords = [Fraction(0) for _ in range(8)]
            coords[i] = Fraction(sign_i)
            coords[j] = Fraction(sign_j)
            roots.append(tuple(coords))
            kinds.append("coordinate")

    for signs in product((-1, 1), repeat=8):
        if sum(sign == -1 for sign in signs) % 2 == 0:
            roots.append(tuple(Fraction(sign, 2) for sign in signs))
            kinds.append("half_even_minus")

    return roots, kinds


def project_norm_squared(root: tuple[Fraction, ...], matrix: tuple[tuple[Q5, ...], ...]) -> Q5:
    projected: list[Q5] = []
    for row in matrix:
        projected.append(
            q5_sum(q5_mul(entry, q5_from_q(coord)) for entry, coord in zip(row, root))
        )
    return q5_sum(q5_square(coord) for coord in projected)


def main() -> None:
    generator_path = Path(__file__).resolve()
    verification_dir = generator_path.parent
    rhclose_dir = verification_dir.parent
    project_dir = rhclose_dir.parent
    source_path = (
        project_dir.parent.parent
        / "04_substrate"
        / "sage"
        / "42_e8_even_norms_sign_change.sage"
    ).resolve()
    output_path = generator_path.with_suffix(".json")

    require(source_path.is_file(), f"source script not found: {source_path}")

    zero = Q5_ZERO
    one = Q5_ONE
    minus_one = (Fraction(-1), Fraction(0))
    phi = PHI
    phi_squared = q5_square(phi)
    inv_phi = (Fraction(-1, 2), Fraction(1, 2))  # phi - 1 = 1/phi

    # Exact transcription of script 42, lines 200-205, in Q(sqrt(5)).
    projection_matrix: tuple[tuple[Q5, ...], ...] = (
        (one, phi, zero, minus_one, phi, zero, zero, zero),
        (phi, zero, one, phi, zero, minus_one, zero, zero),
        (zero, one, phi, zero, minus_one, phi, zero, zero),
        (zero, zero, zero, zero, zero, zero, phi_squared, inv_phi),
    )

    # Check the source matrix is conformal before using its scale to normalize.
    row_gram = tuple(
        tuple(q5_sum(q5_mul(x, y) for x, y in zip(row_i, row_j)) for row_j in projection_matrix)
        for row_i in projection_matrix
    )
    conformal_scale = (Fraction(5), Fraction(1))  # 4 + 2*phi = 5 + sqrt(5)
    expected_row_gram = tuple(
        tuple(conformal_scale if i == j else Q5_ZERO for j in range(4)) for i in range(4)
    )
    require(row_gram == expected_row_gram, "R R^T is not (5 + sqrt(5)) I_4")

    roots, kinds = generate_standard_e8_roots()
    require(len(roots) == 240, "expected 240 generated roots")
    require(len(set(roots)) == 240, "generated roots are not unique")
    kind_counts = Counter(kinds)
    require(kind_counts == Counter({"coordinate": 112, "half_even_minus": 128}), "wrong root-type counts")
    root_norms = [dot(root, root) for root in roots]
    require(set(root_norms) == {Fraction(2)}, "not every generated root has norm squared 2")

    expected_norms = {
        (Fraction(4), Fraction(0)): 0,
        (Fraction(6), Fraction(2)): 1,  # 4*phi^2 = 6 + 2*sqrt(5)
    }
    projected_norms = [project_norm_squared(root, projection_matrix) for root in roots]
    unexpected_norms = sorted(set(projected_norms) - set(expected_norms), key=repr)
    require(not unexpected_norms, f"unexpected projected norm classes: {unexpected_norms}")
    shell_of = [expected_norms[norm] for norm in projected_norms]
    shell_counts = Counter(shell_of)
    require(shell_counts == Counter({0: 120, 1: 120}), "shell partition is not 120 + 120")

    normalized_shell_norms = {
        shell: q5_div(norm, conformal_scale) for norm, shell in expected_norms.items()
    }
    expected_normalized_shell_norms = {
        0: (Fraction(1), Fraction(-1, 5)),  # 1 - 1/sqrt(5)
        1: (Fraction(1), Fraction(1, 5)),   # 1 + 1/sqrt(5)
    }
    require(
        normalized_shell_norms == expected_normalized_shell_norms,
        "orthogonally normalized shell norms are not 1 +/- 1/sqrt(5)",
    )
    require(
        q5_add(normalized_shell_norms[0], normalized_shell_norms[1]) == q5_from_q(2),
        "normalized complementary block norms do not sum to root norm squared 2",
    )
    normalized_block_probabilities = {
        shell: (norm[0] / 2, norm[1] / 2) for shell, norm in normalized_shell_norms.items()
    }

    adjacency: list[list[int]] = [[] for _ in roots]
    intra_edges = [0, 0]
    cross_edges = 0
    edge_count = 0
    for i, j in combinations(range(len(roots)), 2):
        if dot(roots[i], roots[j]) == 1:
            adjacency[i].append(j)
            adjacency[j].append(i)
            edge_count += 1
            if shell_of[i] == shell_of[j]:
                intra_edges[shell_of[i]] += 1
            else:
                cross_edges += 1

    degree = [len(neighbors) for neighbors in adjacency]
    same_degree: list[int] = []
    cross_degree: list[int] = []
    for i, neighbors in enumerate(adjacency):
        same_degree.append(sum(shell_of[j] == shell_of[i] for j in neighbors))
        cross_degree.append(sum(shell_of[j] != shell_of[i] for j in neighbors))

    require(set(degree) == {56}, "root adjacency is not uniformly degree 56")
    require(set(same_degree) == {32}, "same-shell neighbor count is not uniformly 32")
    require(set(cross_degree) == {24}, "cross-shell neighbor count is not uniformly 24")
    require(edge_count == 6720, "wrong total adjacency edge count")
    require(intra_edges == [1920, 1920], "wrong intra-shell edge counts")
    require(cross_edges == 2880, "wrong cross-shell edge count")

    quotient = [[32, 24], [24, 32]]
    require(quotient[0][1] * shell_counts[0] == quotient[1][0] * shell_counts[1], "quotient balance failed")
    require([sum(row) for row in quotient] == [56, 56], "quotient row sums failed")

    root_records = []
    for index, root in enumerate(roots):
        twice_coordinates = [int(2 * coordinate) for coordinate in root]
        require(all(Fraction(value, 2) == coordinate for value, coordinate in zip(twice_coordinates, root)), "bad doubled-coordinate encoding")
        root_records.append(
            {
                "index": index,
                "kind": kinds[index],
                "twice_coordinates": twice_coordinates,
                "projected_norm_squared": q5_json(projected_norms[index]),
                "shell": shell_of[index],
                "degree": degree[index],
                "same_shell_neighbors": same_degree[index],
                "cross_shell_neighbors": cross_degree[index],
            }
        )

    receipt = {
        "status": "pass",
        "scope": "external exact-arithmetic evidence; not Lean certification",
        "audit_date": "2026-09-06",
        "implementation": {
            "language": "Python standard library only",
            "execution": "serial",
            "q_sqrt5_representation": "pair (a,b) of exact Fractions denotes a + b*sqrt(5)",
            "python_version": sys.version.split()[0],
            "generator_path": str(generator_path),
            "generator_sha256": file_sha256(generator_path),
            "source_path": str(source_path),
            "source_sha256": file_sha256(source_path),
            "source_projection_lines": "200-205",
            "source_root_convention_lines": "46-65",
        },
        "conventions": {
            "coordinate_order": "0 through 7, matching the eight columns of source R",
            "coordinate_roots": "all permutations of (+/-1,+/-1,0,...,0)",
            "half_roots": "all (+/-1/2)^8 vectors with an even number of minus signs",
            "adjacency": "distinct roots alpha,beta are adjacent iff alpha dot beta = +1",
            "shell_0": "projected norm squared 4",
            "shell_1": "projected norm squared 4*phi^2 = 6 + 2*sqrt(5)",
            "root_encoding": "twice_coordinates stores each root as an integer vector; original root is entry/2",
        },
        "root_system": {
            "total": len(roots),
            "unique": len(set(roots)),
            "type_counts": dict(sorted(kind_counts.items())),
            "norm_squared_values": [frac_text(value) for value in sorted(set(root_norms))],
        },
        "projection": {
            "phi": q5_json(phi),
            "phi_squared": q5_json(phi_squared),
            "inverse_phi": q5_json(inv_phi),
            "row_gram_matrix": [[q5_json(entry) for entry in row] for row in row_gram],
            "conformal_scale": q5_json(conformal_scale),
            "conformal_identity": "R R^T = (4 + 2*phi) I_4 = (5 + sqrt(5)) I_4",
            "norm_classes": [
                {
                    "shell": 0,
                    "raw_norm_squared": q5_json((Fraction(4), Fraction(0))),
                    "orthogonally_normalized_norm_squared": q5_json(normalized_shell_norms[0]),
                    "normalized_block_probability_for_norm2_root": q5_json(normalized_block_probabilities[0]),
                    "count": shell_counts[0],
                },
                {
                    "shell": 1,
                    "raw_norm_squared": q5_json((Fraction(6), Fraction(2))),
                    "orthogonally_normalized_norm_squared": q5_json(normalized_shell_norms[1]),
                    "normalized_block_probability_for_norm2_root": q5_json(normalized_block_probabilities[1]),
                    "count": shell_counts[1],
                },
            ],
            "normalized_norm_sum": q5_json(q5_add(normalized_shell_norms[0], normalized_shell_norms[1])),
            "interpretive_boundary": "the 120/120 shell-indicator basis in C^240 is distinct from splitting one norm-2 vector into normalized parallel/perpendicular 4D blocks; the latter has probabilities (1 +/- 1/sqrt(5))/2 and does not by itself define a pure or coherent shell-label qubit",
            "partition_disjoint": True,
            "partition_exhaustive": True,
        },
        "adjacency": {
            "total_undirected_edges": edge_count,
            "degree_values": sorted(set(degree)),
            "intra_shell_undirected_edges": {"0": intra_edges[0], "1": intra_edges[1]},
            "cross_shell_undirected_edges": cross_edges,
            "same_shell_degree_values": sorted(set(same_degree)),
            "cross_shell_degree_values": sorted(set(cross_degree)),
            "equitable_partition": True,
        },
        "normalized_indicator_states": {
            "ambient_space": "C^240 indexed by the generated roots",
            "normalization": "1/sqrt(120) on a shell and 0 off it",
            "gram_matrix": [[1, 0], [0, 1]],
            "reason": "the two supports are disjoint and each has cardinality 120",
        },
        "quotient": {
            "basis": ["normalized indicator of shell 0", "normalized indicator of shell 1"],
            "matrix": quotient,
            "row_sums": [56, 56],
            "eigenpairs": [
                {"eigenvalue": 56, "unnormalized_eigenvector": [1, 1]},
                {"eigenvalue": 8, "unnormalized_eigenvector": [1, -1]},
            ],
            "conclusion": "the normalized shell-indicator span is invariant under the exact +1 root adjacency",
        },
        "lean_certificate_data": {
            "path": str(output_path),
            "root_records_field": "roots",
            "suggested_use": "decode roots[*].twice_coordinates, recompute exact dot products and shell predicate, then prove the finite cardinality and row-count claims by a checked finite certificate",
        },
        "roots": root_records,
    }

    output_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"PASS: exact E8 two-shell audit ({len(roots)} roots, {edge_count} edges)")
    print(f"shells: {shell_counts[0]} + {shell_counts[1]}; per root: 32 intra + 24 cross")
    print(f"quotient: {quotient}")
    print(f"receipt: {output_path}")
    print("scope: external exact-arithmetic evidence; not Lean certification")


if __name__ == "__main__":
    main()
