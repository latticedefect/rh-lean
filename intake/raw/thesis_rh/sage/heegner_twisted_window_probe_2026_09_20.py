"""Test toothwise quadratic twists in the level-167 signed golden packet.

This is distinct from Heegner-point Hecke action: ``chi_D(n) * a(n)`` is the
Dirichlet-coefficient model for the twisted automorphic representation. The
test keeps one relative discriminant weight and two positive real-place
weights fixed across every window. It is a floating-point finite-level
diagnostic, not an RH implication or an independent height computation.

Run with ``sage -python heegner_twisted_window_probe_2026_09_20.py``.
Set ``HEEGNER_TWIST_GRID_POINTS=8001`` for the finer-grid check.
"""

import ast
import importlib.util
import json
import os
from pathlib import Path

import numpy as np
from sage.all import QQ, kronecker, matrix


SOURCE = Path(__file__).resolve()
THESIS = SOURCE.parents[2]
N = int(os.environ.get("HEEGNER_TWIST_GRID_POINTS", "4001"))
assert N >= 1001 and N % 2 == 1


def evaluate(expression, y):
    """Evaluate only arithmetic and the quadratic-field symbol ``y``."""
    def visit(node):
        if isinstance(node, ast.Expression):
            return visit(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
            return float(node.value)
        if isinstance(node, ast.Name) and node.id == "y":
            return y
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -visit(node.operand)
        if isinstance(node, ast.BinOp):
            a, b = visit(node.left), visit(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Sub):
                return a - b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div):
                return a / b
            if isinstance(node.op, ast.Pow):
                return a ** b
        raise ValueError(f"unsupported coefficient: {expression}")

    return visit(ast.parse(expression.replace("^", "**"), mode="eval"))


with (THESIS / "04_substrate/sage/_out/216_golden_PQ_shell_sweep.json").open() as handle:
    census = json.load(handle)
with (THESIS / "11_qm_brandt_arithmetic/sage/_out/110_kohnen_coefficients_are_the_heegner_multipliers.json").open() as handle:
    kohnen = json.load(handle)
probe_path = THESIS / "16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06PolyaComparisonProbe.py"
spec = importlib.util.spec_from_file_location("polya_probe", probe_path)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)

P = 167
row = next(item for item in census["rows"] if item["P"] == P)
assert row["golden_multiplicity"] == 1
teeth = [
    (int(item["q"]), item["coefficient_in_y"])
    for item in row["golden_newform_orbits"][0]["wave"]
    if 1 < int(item["q"]) < P
]
assert len(teeth) == 51
places = [(1 + np.sqrt(5)) / 2, (1 - np.sqrt(5)) / 2]
hecke = np.asarray([[evaluate(expr, y) for _, expr in teeth] for y in places])
Ds = (-15, -20)
signed = np.asarray([
    [evaluate(kohnen["c_0_to_400"][abs(D)], y) for D in Ds]
    for y in places
])
characters = np.asarray([[int(kronecker(D, n)) for n, _ in teeth] for D in Ds])
assert set(np.unique(characters)).issubset({-1, 0, 1})
six_Ds = (-15, -20, -23, -35, -40, -43)
six_signed = np.asarray([
    [evaluate(kohnen["c_0_to_400"][abs(D)], y) for D in six_Ds]
    for y in places
])
six_characters_exact = matrix(QQ, [
    [kronecker(D, n) for n, _ in teeth] for D in six_Ds
])
assert six_characters_exact.rank() == 6
six_characters = np.asarray([
    [int(value) for value in row] for row in six_characters_exact.rows()
])
six_character_gram = six_characters_exact * six_characters_exact.transpose()

t = np.linspace(-4.0, 4.0, N)
dt = t[1] - t[0]
quadrature = np.full(N, dt)
quadrature[[0, -1]] *= 0.5
phi_t, _ = probe.phi_and_second(t)
rho = 4 * np.cosh(t / 2) * phi_t
assert abs(float(quadrature @ rho) - 1) < 1e-6
mangoldt = probe.mangoldt(P)


def window(x, radius, frequency):
    return probe.cinf_bump(x / radius) * np.cos(frequency * x)


cases = [(0.7, 0.0), (1.2, 0.0), (1.2, 5.0),
         (0.7, 5.0), (1.6, 0.0), (1.6, 5.0)]
variances = []
quadratic_terms = []
untwisted_energies = []
six_equal_energies = []

for radius, frequency in cases:
    f = window(t, radius, frequency)
    mean = float(quadrature @ (rho * f))
    variance = float(quadrature @ (rho * f * f) - mean * mean)
    tooth = []
    for n, _ in teeth:
        u = np.log(n)
        left, right = t - u / 2, t + u / 2
        phi_left, _ = probe.phi_and_second(left)
        phi_right, _ = probe.phi_and_second(right)
        jump = np.sqrt(np.maximum(phi_left * phi_right, 0)) * (
            window(right, radius, frequency) - window(left, radius, frequency)
        )
        tooth.append(np.sqrt(mangoldt[n] / np.sqrt(n)) * jump)
    tooth = np.asarray(tooth)
    wave15 = (signed[:, 0, None] * hecke * characters[0]) @ tooth
    wave20 = (signed[:, 1, None] * hecke * characters[1]) @ tooth
    a = np.sum(wave15 * wave15 * quadrature, axis=1)
    b = np.sum(wave15 * wave20 * quadrature, axis=1)
    c = np.sum(wave20 * wave20 * quadrature, axis=1)
    quadratic_terms.append((a, b, c))
    variances.append(variance)
    untwisted = signed.sum(axis=1)[:, None] * (hecke @ tooth)
    untwisted_energies.append(np.sum(untwisted * untwisted * quadrature, axis=1))
    six_wave = ((six_signed @ six_characters) * hecke) @ tooth
    six_equal_energies.append(np.sum(six_wave * six_wave * quadrature, axis=1))

variances = np.asarray(variances)
quadratic_terms = np.asarray(quadratic_terms)
untwisted_energies = np.asarray(untwisted_energies)
six_equal_energies = np.asarray(six_equal_energies)


def energies(relative_weight):
    a, b, c = quadratic_terms.transpose(1, 0, 2)
    return relative_weight ** 2 * a + 2 * relative_weight * b + c


def fit_two(relative_weight):
    E = energies(relative_weight)
    if np.linalg.cond(E[:2]) > 1e12:
        return None
    weights = np.linalg.solve(E[:2], variances[:2])
    if np.any(weights <= 0):
        return None
    residuals = (E @ weights - variances) / variances
    return weights, residuals


baseline = fit_two(1.0)
assert baseline is not None
print("P=167 teeth=51 grid=", N, "zero_character_counts=",
      [int(np.sum(character == 0)) for character in characters])
print("six_character_rank=", six_characters_exact.rank(),
      "six_character_gram=", six_character_gram)
print("untwisted_place_ratios=", (untwisted_energies[0] / untwisted_energies[1]).tolist())
print("variance_ratio=", float(variances[0] / variances[1]))
print("twisted_equal_D_place_ratios=", (energies(1.0)[0] / energies(1.0)[1]).tolist())
print("twisted_equal_D_two_window_weights=", baseline[0].tolist())
print("twisted_equal_D_relative_residuals=", baseline[1].tolist())
print("six_equal_D_place_ratios=", (six_equal_energies[0] / six_equal_energies[1]).tolist())
six_weights = np.linalg.solve(six_equal_energies[:2], variances[:2])
print("six_equal_D_two_window_place_weights=", six_weights.tolist())
print("six_equal_D_relative_residuals=",
      ((six_equal_energies @ six_weights - variances) / variances).tolist())

grid = np.concatenate((np.linspace(-100, -10, 901),
                       np.linspace(-10, 10, 4001),
                       np.linspace(10, 100, 901)))
feasible = []
for relative_weight in grid:
    fit = fit_two(relative_weight)
    if fit is not None:
        feasible.append((float(relative_weight), fit[0], fit[1]))
assert feasible
best = min(feasible, key=lambda item: abs(item[2][2]))
print("best_scanned_relative_D15_weight=", best[0])
print("best_scanned_positive_place_weights=", best[1].tolist())
print("best_scanned_relative_residuals=", best[2].tolist())
print("feasible_scanned_weights=", len(feasible), "of", len(grid))

# An exact three-window fit would make this degree-at-most-four determinant
# vanish. Enumerating its real roots avoids mistaking a coarse grid for a
# three-window obstruction; each candidate still has to pass positivity.
Poly = np.polynomial.Polynomial
polys = [
    [Poly([quadratic_terms[k, 2, j],
           2 * quadratic_terms[k, 1, j],
           quadratic_terms[k, 0, j]]) for j in range(2)]
    for k in range(3)
]
determinant = (
    variances[0] * (polys[1][0] * polys[2][1] - polys[1][1] * polys[2][0])
    - variances[1] * (polys[0][0] * polys[2][1] - polys[0][1] * polys[2][0])
    + variances[2] * (polys[0][0] * polys[1][1] - polys[0][1] * polys[1][0])
)
real_roots = sorted(float(root.real) for root in determinant.roots()
                    if abs(root.imag) < 1e-8)
print("three_window_determinant_real_roots=", real_roots)
for root in real_roots:
    fit = fit_two(root)
    print("three_window_root=", root,
          "positive_place_fit=", fit is not None,
          "place_weights=", None if fit is None else fit[0].tolist(),
          "relative_residuals=", None if fit is None else fit[1].tolist())
