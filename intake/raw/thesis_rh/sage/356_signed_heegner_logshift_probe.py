"""Floating-point window test of the literal all-tooth signed golden packet.

Uses receipt 216's level-167 Hecke wave, receipt 110's signed D coefficients,
and GoldenPackingLogShift.polyaLogShiftTooth.  It tests only the golden pair
at one finite level, with unit Brandt eigenline norms; no height scale or
cofinal claim is inferred.
"""

import ast
import importlib.util
import json
import os
from pathlib import Path

import numpy as np


SOURCE = Path(__file__).resolve()
THESIS = SOURCE.parents[2]
N = int(os.environ.get("SIGNED_HEEGNER_GRID_POINTS", "4001"))
suffix = "" if N == 4001 else f"_{N}"
OUT = SOURCE.parent / "_out" / f"356_signed_heegner_logshift_probe{suffix}.json"
with (THESIS / "04_substrate/sage/_out/216_golden_PQ_shell_sweep.json").open() as handle:
    census = json.load(handle)
with (THESIS / "11_qm_brandt_arithmetic/sage/_out/110_kohnen_coefficients_are_the_heegner_multipliers.json").open() as handle:
    kohnen = json.load(handle)
probe_path = THESIS / "16_riemann_hypothesis/lean_rh_final/RHClose/verification/September06PolyaComparisonProbe.py"
spec = importlib.util.spec_from_file_location("polya_probe", probe_path)
probe = importlib.util.module_from_spec(spec)
spec.loader.exec_module(probe)


def evaluate(expression, y):
    """Evaluate only arithmetic and the quadratic-field symbol y."""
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


P = 167
row = next(item for item in census["rows"] if item["P"] == P)
assert row["golden_multiplicity"] == 1
wave = row["golden_newform_orbits"][0]["wave"]
teeth = [(int(item["q"]), item["coefficient_in_y"])
         for item in wave if 1 < int(item["q"]) < P]
assert len(teeth) == 51
phi = (1 + np.sqrt(5)) / 2
places = [phi, 1 - phi]
coefficients = np.array([[evaluate(expr, y) for n, expr in teeth] for y in places])
assert np.allclose(coefficients[:, :3], [[phi - 1, -phi, -phi],
                                         [-phi, phi - 1, phi - 1]])
vm = probe.mangoldt(P)
t = np.linspace(-4.0, 4.0, N)
dt = t[1] - t[0]
quad = np.full(N, dt)
quad[[0, -1]] *= 0.5
phi_t, _ = probe.phi_and_second(t)
rho = 4 * np.cosh(t / 2) * phi_t
mass = float(quad @ rho)
assert abs(mass - 1) < 1e-6


def window(x, radius, frequency):
    return probe.cinf_bump(x / radius) * np.cos(frequency * x)


cases = [(0.7, 0.0), (1.2, 0.0), (1.2, 5.0)]
results = []
for radius, frequency in cases:
    f = window(t, radius, frequency)
    mean = float(quad @ (rho * f))
    variance = float(quad @ (rho * f * f) - mean * mean)
    tooth_values = []
    for n, _ in teeth:
        u = np.log(n)
        left = t - u / 2
        right = t + u / 2
        phi_left, _ = probe.phi_and_second(left)
        phi_right, _ = probe.phi_and_second(right)
        jump = np.sqrt(np.maximum(phi_left * phi_right, 0)) * (
            window(right, radius, frequency) - window(left, radius, frequency))
        tooth_values.append(np.sqrt(vm[n] / np.sqrt(n)) * jump)
    tooth_values = np.asarray(tooth_values)
    prime_diagonal = float(np.sum((tooth_values ** 2) @ quad))
    eigenline_waves = coefficients @ tooth_values
    eigenline_energies = np.sum(eigenline_waves ** 2 * quad, axis=1)
    signed_D = np.array([evaluate(kohnen["c_0_to_400"][15], y) +
                         evaluate(kohnen["c_0_to_400"][20], y) for y in places])
    signed_energies = signed_D ** 2 * eigenline_energies
    results.append({
        "radius": radius,
        "frequency": frequency,
        "variance": variance,
        "prime_diagonal_to_P": prime_diagonal,
        "golden_eigenline_energies_unit_norm": eigenline_energies.tolist(),
        "signed_D_minus15_plus_minus20_energies_unit_norm": signed_energies.tolist(),
        "signed_sum_to_variance_ratios": (signed_energies / variance).tolist(),
    })

target_ratio = results[0]["variance"] / results[1]["variance"]
place_ratios = (np.array(results[0]["signed_D_minus15_plus_minus20_energies_unit_norm"]) /
                np.array(results[1]["signed_D_minus15_plus_minus20_energies_unit_norm"]))
assert target_ratio < min(place_ratios)
output = {
    "level": P,
    "tooth_count_below_level": len(teeth),
    "grid_points": N,
    "grid_range": [-4.0, 4.0],
    "polya_density_mass": mass,
    "places_y": places,
    "cases": results,
    "two_window_positive_scale_test": {
        "variance_ratio_radius_0_7_over_1_2": target_ratio,
        "signed_place_energy_ratios": place_ratios.tolist(),
        "target_below_both_place_ratios": True,
        "scope": "At P=167, no fixed positive combination of these two normalized signed golden-line energies equals both tested Pólya variances.",
    },
    "status": "floating-point finite-level diagnostic; unit eigenline norms, not Neron-Tate heights or an RH limit",
}
OUT.write_text(json.dumps(output, indent=2) + "\n")
print(json.dumps(output, indent=2))
