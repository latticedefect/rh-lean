"""Golden prime-power teeth kept as separate finite energy blocks.

The previous through-level carrier sums every Hecke Laplacian on the same
golden vector space.  This experiment instead takes the orthogonal direct sum
of the golden restriction of each supported prime-power Laplacian.  Its
generalized spectrum is therefore the union of the tooth spectra, rather than
the spectrum of their sum.

Fan--Pall interlacing tests whether the saved finite Pólya energy/covariance
Ritz matrix can be an isometric compression of one positive rescaling of this
direct-sum carrier.  The target quadrature is exploratory, so feasibility is
not a certificate, an all-level construction, or an RH proof.
"""

from sage.all import *
from pathlib import Path
import hashlib
import importlib.util
import json
import numpy as np


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
rh_root = source.parent.parent
target_source = (
    rh_root
    / "lean_rh_final"
    / "RHClose"
    / "verification"
    / "September06PolyaComparisonProbe.json"
)
target_payload = json.loads(target_source.read_text())
probe_source = target_source.with_suffix(".py")
probe_spec = importlib.util.spec_from_file_location("polya_comparison_probe", probe_source)
probe = importlib.util.module_from_spec(probe_spec)
probe_spec.loader.exec_module(probe)


def prime_power_terms(level):
    for prime in prime_range(2, level + 1):
        n = ZZ(prime)
        exponent = 1
        while n <= level:
            yield int(n), int(prime), exponent
            n *= prime
            exponent += 1


def target_cases():
    cases = []
    for case in target_payload["ritz_tests"]:
        if case["grid_points"] != 401:
            continue
        cases.append(
            {
                "basis": case["basis"],
                "rank": int(case["retained_covariance_rank"]),
                "eigenvalues": [float(x) for x in case["full_ritz_eigenvalues"]],
                "radius": float(case["radius"]),
                "prime_end": int(case["prime_end"]),
            }
        )
    def combined_basis(points):
        return np.column_stack(
            [
                probe.polynomial_basis(points),
                probe.gaussian_basis(points),
                probe.compact_even_bump_basis(points),
            ]
        )

    _, _, _, covariance, arch, prime, _ = probe.covariance_and_energy(
        401, 2.0, 64, combined_basis
    )
    eigenvalues, _, rank = probe.generalized_eigenvalues(arch + prime, covariance)
    cases.append(
        {
            "basis": "combined_span_of_all_three_saved_families",
            "rank": int(rank),
            "eigenvalues": [float(x) for x in eigenvalues],
            "radius": 2.0,
            "prime_end": 64,
        }
    )
    return cases


def fan_pall_interval(graph_eigenvalues, target_eigenvalues):
    """Scales alpha for which target compresses alpha times graph."""
    graph = np.asarray(sorted(graph_eigenvalues), dtype=float)
    target = np.asarray(sorted(target_eigenvalues), dtype=float)
    n = len(graph)
    m = len(target)
    if n < m or graph[0] <= 0:
        return None
    lower = max(target[i] / graph[i + n - m] for i in range(m))
    upper = min(target[i] / graph[i] for i in range(m))
    return {
        "lower": float(lower),
        "upper": float(upper),
        "feasible": bool(lower <= upper * (1.0 + 1.0e-10)),
    }


checks = []


def check(name, claim):
    assert bool(claim), name
    checks.append(name)


targets = target_cases()
rows = []

for level in [23, 67, 107, 167, 383]:
    module = BrandtModule(level)
    module.hecke_matrix(level, algorithm="brandt")
    B2 = matrix(QQ, module.hecke_matrix(2, algorithm="brandt"))
    dimension = B2.nrows()
    identity = identity_matrix(QQ, dimension)
    metric = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])
    golden = (B2 * B2 + B2 - identity).right_kernel().basis_matrix().transpose()
    golden_dimension = golden.ncols()
    check(f"{level}_golden_nonempty", golden_dimension > 0)
    check(f"{level}_golden_even_dimension", golden_dimension % 2 == 0)

    norm = golden.transpose() * metric * golden
    norm_float = np.array(norm, dtype=float)
    nvals, nvecs = np.linalg.eigh((norm_float + norm_float.T) / 2.0)
    check(f"{level}_golden_metric_positive", np.min(nvals) > 0)
    norm_sqrt = nvecs @ np.diag(np.sqrt(nvals)) @ nvecs.T
    norm_inv_sqrt = nvecs @ np.diag(1.0 / np.sqrt(nvals)) @ nvecs.T

    tooth_spectrum = []
    gap_normalized_spectrum = []
    tooth_rows = []
    for n, prime, exponent in prime_power_terms(level):
        hecke = matrix(QQ, module.hecke_matrix(n, algorithm="brandt"))
        compressed = norm.inverse() * golden.transpose() * metric * hecke * golden
        check(f"{level}_{n}_invariant", hecke * golden == golden * compressed)
        check(f"{level}_{n}_selfadjoint", norm * compressed == compressed.transpose() * norm)
        degree = 1 if n == level else int(sigma(n, 1))
        beta = float(log(RR(prime)) / sqrt(RR(n)))
        laplacian = degree * np.eye(golden_dimension) - np.array(compressed, dtype=float)
        symmetric_laplacian = norm_sqrt @ laplacian @ norm_inv_sqrt
        check(
            f"{level}_{n}_whitened_symmetric",
            np.max(np.abs(symmetric_laplacian - symmetric_laplacian.T)) < 1.0e-8,
        )
        eigenvalues = np.linalg.eigvalsh(
            (symmetric_laplacian + symmetric_laplacian.T) / 2.0
        )
        weighted = beta * eigenvalues
        check(f"{level}_{n}_golden_laplacian_nonnegative", np.min(weighted) > -1.0e-9)
        positive_weighted = [float(x) for x in weighted if x > 1.0e-10]
        tooth_spectrum.extend(positive_weighted)
        if positive_weighted:
            tooth_minimum = min(positive_weighted)
            gap_normalized_spectrum.extend(
                float(x / (8.0 * tooth_minimum)) for x in positive_weighted
            )
        tooth_rows.append(
            {
                "n": n,
                "prime": prime,
                "exponent": exponent,
                "degree": degree,
                "weighted_eigenvalues": [float(x) for x in weighted],
                "positive_support_dimension": len(positive_weighted),
            }
        )

    tooth_spectrum.sort()
    gap_normalized_spectrum.sort()
    comparisons = {
        target["basis"]: fan_pall_interval(tooth_spectrum, target["eigenvalues"])
        for target in targets
    }
    gap_normalized_comparisons = {
        target["basis"]: fan_pall_interval(
            gap_normalized_spectrum, target["eigenvalues"]
        )
        for target in targets
    }
    for value in gap_normalized_comparisons.values():
        value["admissible_scale_at_least_one"] = bool(
            value["feasible"] and value["upper"] >= 1.0
        )
    check(
        f"{level}_all_saved_targets_fan_pall_feasible",
        all(value is not None and value["feasible"] for value in comparisons.values()),
    )
    rows.append(
        {
            "level": level,
            "brandt_dimension": dimension,
            "golden_dimension_per_tooth": golden_dimension,
            "prime_power_teeth": len(tooth_rows),
            "direct_sum_dimension": len(tooth_spectrum),
            "spectrum_min": tooth_spectrum[0],
            "spectrum_max": tooth_spectrum[-1],
            "spectrum_condition": tooth_spectrum[-1] / tooth_spectrum[0],
            "fan_pall_scale_intervals": comparisons,
            "gap_normalized_spectrum_min": gap_normalized_spectrum[0],
            "gap_normalized_spectrum_max": gap_normalized_spectrum[-1],
            "gap_normalized_fan_pall_scale_intervals": gap_normalized_comparisons,
            "teeth": tooth_rows,
        }
    )
    print(
        level,
        "teeth",
        len(tooth_rows),
        "dimension",
        len(tooth_spectrum),
        "condition",
        rows[-1]["spectrum_condition"],
        "feasible",
        {name: value["feasible"] for name, value in comparisons.items()},
        "shift-admissible",
        {
            name: value["admissible_scale_at_least_one"]
            for name, value in gap_normalized_comparisons.items()
        },
        flush=True,
    )


receipt = {
    "all_pass": True,
    "checks_passed": len(checks),
    "checks": checks,
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "target_source": str(target_source.relative_to(rh_root)),
    "target_source_sha256": hashlib.sha256(target_source.read_bytes()).hexdigest(),
    "target_probe_source": str(probe_source.relative_to(rh_root)),
    "target_probe_source_sha256": hashlib.sha256(probe_source.read_bytes()).hexdigest(),
    "targets": targets,
    "carrier": "Orthogonal direct sum over every prime power n<=P of the positive spectral support of the golden restriction of beta_n*(d_n I-T_n), with one Eichler norm block per retained tooth direction.",
    "comparison": "Fan-Pall necessary-and-sufficient eigenvalue interlacing for an isometric compression, with one positive scale per level and tooth-dependent lift coordinates.",
    "gap_normalization": "For each tooth positive support, weight its norm by eight times its least positive energy eigenvalue. The resulting generalized tooth spectrum starts exactly at 1/8; a further common scale alpha is shift-admissible only when alpha>=1.",
    "rows": rows,
    "scope": "Exact Brandt/golden invariance and self-adjointness checks plus floating-point spectra. The saved Polya target uses uncertified quadrature. Feasibility constructs no canonical vertex map, proves no cross-level convergence, and does not prove RH.",
}
output = source.parent / "_out" / "golden_tooth_resolved_compression_2026_09_12.json"
output.write_text(json.dumps(receipt, indent=2, default=int) + "\n")
print("checks_passed", len(checks), flush=True)
print("receipt", output, flush=True)
