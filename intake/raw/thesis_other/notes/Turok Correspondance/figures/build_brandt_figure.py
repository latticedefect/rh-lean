from pathlib import Path
import hashlib
import json
import re

import networkx as nx
import numpy as np
import sympy as sp

from build_figures import Drawing, ROOT, INK, MUTED, RULE, TEAL, GOLD, BLUE, PALE_TEAL, PALE_GOLD, PALE_BLUE, WHITE


def load_and_check():
    source = ROOT.parent / "notebooks/_out/168_section3_discrete_scalar_product_rule.out.txt"
    receipt_path = ROOT.parent / "notebooks/_out/170_boundary_correlator_comparison.json"
    receipt = json.loads(receipt_path.read_text())
    rows = [line[1:-1].split() for line in source.read_text().splitlines()
            if re.fullmatch(r"\[(?:\d+\s+){14}\d+\]", line)]
    assert len(rows) == 15
    digest = hashlib.sha256(json.dumps(rows).encode()).hexdigest()
    assert digest == receipt["conventions"]["matrix_sha256"]
    brandt = sp.Matrix([[int(value) for value in row] for row in rows])
    core = receipt["conventions"]["core_vertices"]
    shed = receipt["conventions"]["shed_vertices"]
    metric = sp.diag(*[sp.Rational(value) for value in receipt["conventions"]["metric"]])
    identity = sp.eye(15)
    ones = sp.ones(15, 1)
    hamiltonian = 3 * identity - brandt
    assert brandt * ones == 3 * ones
    assert metric * brandt == brandt.T * metric
    assert metric.extract(core, core) == sp.Rational(6, 83) * sp.eye(12)
    core_hamiltonian = hamiltonian.extract(core, core)
    square = hamiltonian ** 2
    cut = core_hamiltonian ** 2
    pinned = square.extract(core, core)
    penalty = pinned - cut
    assert penalty == sp.diag(*[2 if vertex == 1 else 3 if vertex == 2 else 1 if vertex == 9 else 0 for vertex in core])
    projector = sp.Matrix(receipt["golden"]["projector_core"])
    assert projector == projector.T and projector ** 2 == projector and sp.trace(projector) == 2
    assert hamiltonian.extract(shed, core) * projector == sp.zeros(3, 12)
    assert square.extract(shed, core) * projector == sp.zeros(3, 12)
    assert core_hamiltonian * projector == projector * core_hamiltonian
    assert (core_hamiltonian ** 2 - 7 * core_hamiltonian + 11 * sp.eye(12)) * projector == sp.zeros(12)
    source_vector = sp.Matrix([1 if vertex == 1 else -1 if vertex == 2 else 0 for vertex in core])
    assert projector * source_vector == sp.zeros(12, 1)
    uniform_projector = ones * (metric * ones).T
    inverse = (hamiltonian + uniform_projector).inv() - uniform_projector
    finite_covariance = inverse ** 2 * metric.inv()
    covariances = [cut.inv() * sp.Rational(83, 6), pinned.inv() * sp.Rational(83, 6),
                   finite_covariance.extract(core, core)]
    values = [(source_vector.T * covariance * source_vector)[0] for covariance in covariances]
    saved = receipt["zero_limit_local_contrast_phi1_minus_phi2"]
    assert values == [sp.Rational(saved[key]["variance_exact"]) for key in ["cut", "pinned", "marginal_finite_part"]]
    for regulator in [sp.Rational(1, 10), sp.Integer(1)]:
        kernel = square + regulator * identity
        marginalized = kernel.extract(core, core) - kernel.extract(core, shed) * kernel.extract(shed, shed).inv() * kernel.extract(shed, core)
        kernels = [cut + regulator * sp.eye(12), pinned + regulator * sp.eye(12), marginalized]
        target = ((regulator + 27) * sp.eye(12) - cut) * projector / (regulator ** 2 + 27 * regulator + 121)
        assert all(operator.inv() * projector == target for operator in kernels)
    return brandt, core, shed, values, digest, receipt_path


def build():
    brandt, core, shed, values, digest, receipt_path = load_and_check()
    drawing = Drawing("figure_03_brandt_boundaries", "One Brandt graph, three boundary treatments", 1050)
    drawing.heading("The actual level-167 matrix: a protected sector does not protect every observable.",
                    "FINITE POSITIVE GAUSSIAN MODEL  |  Not a derived cosmological boundary condition")
    drawing.text(48, 130, "A   Which states are retained?", 23, bold=True)
    graph = nx.Graph()
    graph.add_nodes_from(range(15))
    edges = [(first, second) for first in range(15) for second in range(first + 1, 15) if brandt[first, second] != 0]
    assert all(brandt[first, second] != 0 and brandt[second, first] != 0 for first, second in edges)
    graph.add_edges_from(edges)
    layout = nx.spring_layout(graph, seed=22, iterations=400)
    coordinates = np.array([layout[vertex] for vertex in range(15)])
    coordinates = (coordinates - coordinates.min(axis=0)) / np.ptp(coordinates, axis=0)
    positions = {vertex: (85 + 480 * coordinates[vertex, 0], 190 + 260 * coordinates[vertex, 1]) for vertex in range(15)}
    for vertex in range(15):
        for first, second in edges:
            if vertex in [first, second]:
                continue
            start = np.array(positions[first]); delta = np.array(positions[second]) - start
            fraction = np.clip(np.dot(np.array(positions[vertex]) - start, delta) / np.dot(delta, delta), 0, 1)
            assert np.linalg.norm(np.array(positions[vertex]) - start - fraction * delta) > 14
    for first, second in edges:
        boundary = first in shed or second in shed
        drawing.line(positions[first], positions[second], GOLD if boundary else "#9DADBC", 2, dash=boundary)
        if brandt[first, second] != brandt[second, first]:
            for source, target in [(first, second), (second, first)]:
                begin = np.array(positions[source]); end = np.array(positions[target])
                delta = end - begin
                normal = np.array([-delta[1], delta[0]]) / np.linalg.norm(delta)
                point = begin + .32 * delta + 13 * normal
                drawing.text(*point, str(brandt[source, target]), 15, GOLD, anchor="middle")
    centre = np.array([325, 320])
    for vertex in range(15):
        if brandt[vertex, vertex]:
            position = np.array(positions[vertex])
            direction = position - centre
            direction /= np.linalg.norm(direction)
            loop_center = position + direction * 22
            drawing.ellipse(*loop_center, 16, 16, GOLD if vertex in shed else BLUE, 1.8)
            label_position = position + direction * 49
            drawing.text(label_position[0], label_position[1] + 5, str(brandt[vertex, vertex]), 14, MUTED, anchor="middle")
    for vertex in range(15):
        horizontal, vertical = positions[vertex]
        drawing.ellipse(horizontal, vertical, 12, 12, GOLD if vertex in shed else BLUE, 2,
                        PALE_GOLD if vertex in shed else PALE_BLUE)
        drawing.text(horizontal, vertical + 4, str(vertex), 12, INK, True, anchor="middle")
    drawing.rectangle(650, 171, 308, 293, PALE_BLUE, PALE_BLUE)
    drawing.text(670, 206, "C: 12 retained states", 20, BLUE, True)
    drawing.text(670, 241, "D: 3 boundary states", 20, GOLD, True)
    drawing.text(670, 271, "D = {0, 11, 12}", 19, GOLD)
    drawing.text(670, 315, "H = 3I − B", 25, bold=True)
    drawing.text(670, 351, "K = H² + εI,   ε > 0", 21)
    drawing.text(670, 390, "Keep the inherited metric", 18, MUTED)
    drawing.text(670, 419, "Π on C = (6/83) I", 20)
    drawing.text(48, 501, "Lines show nonzero hopping, not physical distances. Loops and unequal weights are labelled.", 17, MUTED)
    drawing.line((42, 524), (958, 524))
    drawing.text(48, 562, "B   What is done with D?", 23, bold=True)
    cards = [(42, "Cut, then square", "Remove D before forming H²", "(H on C)² + εI", BLUE),
             (355, "Pin the fields", "Set the field on D to zero", "K on C", TEAL),
             (668, "Integrate out", "Marginalize over fields on D", "Schur complement of K", GOLD)]
    for horizontal, title, operation, formula, color in cards:
        drawing.rectangle(horizontal, 588, 290, 126, WHITE, RULE)
        drawing.text(horizontal + 17, 620, title, 21, color, True)
        drawing.text(horizontal + 17, 653, operation, 16, MUTED)
        drawing.text(horizontal + 17, 690, formula, 20, bold=True)
    drawing.text(48, 750, "C   Same golden covariance; different local fluctuations", 23, bold=True)
    drawing.rectangle(42, 769, 916, 59, PALE_TEAL, PALE_TEAL)
    drawing.text(500, 805, "All three: golden covariance trace → 27/121  (orthonormal coordinates)", 21, TEAL, True, anchor="middle")
    drawing.text(48, 862, "Variance of the same local difference, field 1 − field 2, as ε → 0:", 18, MUTED)
    for horizontal, value, color in zip([187, 500, 813], values, [BLUE, TEAL, GOLD]):
        drawing.text(horizontal, 909, f"{float(value):.6f}", 29, color, True, anchor="middle")
        drawing.rectangle(horizontal - 110, 928, 220 * float(value) / 10, 10, color, color)
    drawing.text(500, 976, "The integrated local difference is finite; individual field variances retain the zero-mode pole.", 17, MUTED, anchor="middle")
    drawing.save()
    (ROOT / "figure_03_brandt_boundaries_checks.json").write_text(json.dumps({
        "matrix_sha256": digest, "receipt": str(receipt_path), "core": core, "shed": shed,
        "off_diagonal_support_edges": edges, "local_variances": [str(value) for value in values],
        "checks": "Exact SymPy matrix hash, detailed balance, core metric, boundary penalty, golden support, local variances, and projected covariance at epsilon=1/10 and 1; rendering layout is schematic.",
    }, indent=2) + "\n")
    print("Brandt figure built from the receipt-matched matrix; targeted exact checks passed.")


if __name__ == "__main__":
    build()
