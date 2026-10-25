"""Profile-weighted Hecke edge forms tested against Pólya covariance.

This is an exploratory finite-dimensional compression test.  It uses the
actual through-level von Mangoldt/prime-power Hecke carrier and compares the
generalized spectrum of its positive profile edge form with the saved
five-window Pólya energy/covariance Ritz matrices.  It is not an all-level
theorem, a certified quadrature, or an RH proof.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json
import numpy as np


source = Path(__file__).resolve()
rh_root = source.parent.parent
target_source = (
    rh_root
    / "lean_rh_final"
    / "RHClose"
    / "verification"
    / "September06PolyaComparisonProbe.json"
)
target_payload = json.loads(target_source.read_text())


def prime_power_terms(level):
    for prime in prime_range(2, level + 1):
        n = ZZ(prime)
        while n <= level:
            yield int(n), int(prime)
            n *= prime


def target_cases():
    result = []
    for case in target_payload["ritz_tests"]:
        if case["grid_points"] != 401:
            continue
        result.append(
            {
                "basis": case["basis"],
                "rank": int(case["retained_covariance_rank"]),
                "eigenvalues": [float(x) for x in case["full_ritz_eigenvalues"]],
                "radius": float(case["radius"]),
                "prime_end": int(case["prime_end"]),
            }
        )
    return result


def positive_generalized_eigenvalues(energy, covariance):
    covariance = (covariance + covariance.T) / 2.0
    energy = (energy + energy.T) / 2.0
    cvals, cvecs = np.linalg.eigh(covariance)
    threshold = max(1.0e-12 * cvals[-1], 1.0e-14)
    keep = cvals > threshold
    whitener = cvecs[:, keep] / np.sqrt(cvals[keep])[None, :]
    reduced = whitener.T @ energy @ whitener
    evals = np.linalg.eigvalsh((reduced + reduced.T) / 2.0)
    return evals, cvals, int(np.sum(keep))


def fan_pall_interval(graph_eigenvalues, target_eigenvalues):
    """Scale interval for target to be a compression of scale times graph."""
    graph = np.asarray(graph_eigenvalues, dtype=float)
    target = np.asarray(target_eigenvalues, dtype=float)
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


targets = target_cases()
rows = []
checks = []


def check(name, claim):
    assert bool(claim), name
    checks.append(name)


for level in [23, 67, 107, 167, 383]:
    module = BrandtModule(level)
    # The Brandt-series precomputation is much faster for the full through-level sum.
    module.hecke_matrix(level, algorithm="brandt")
    weights = np.array([float(w) for w in module.monodromy_weights()])
    mu = 1.0 / weights
    metric = np.diag(mu)
    dimension = len(weights)
    identity = np.eye(dimension)

    B2_exact = matrix(QQ, module.hecke_matrix(2, algorithm="brandt"))
    B2 = np.array(B2_exact, dtype=float)
    operator = np.zeros((dimension, dimension), dtype=float)
    for n, prime in prime_power_terms(level):
        hecke = np.array(module.hecke_matrix(n, algorithm="brandt"), dtype=float)
        degree = 1 if n == level else int(sigma(n, 1))
        beta = np.log(float(prime)) / np.sqrt(float(n))
        operator += beta * (degree * identity - hecke)
    gram = metric @ operator
    check(f"{level}_energy_gram_symmetric", np.max(np.abs(gram - gram.T)) < 1.0e-9)
    check(f"{level}_photon_kernel", np.max(np.abs(operator @ np.ones(dimension))) < 1.0e-8)

    golden_basis = (B2_exact * B2_exact + B2_exact - identity_matrix(QQ, dimension)).right_kernel().basis_matrix().transpose()
    check(f"{level}_golden_dimension_two", golden_basis.ncols() == 2)
    golden = np.array(golden_basis, dtype=float)
    golden_metric = golden.T @ metric @ golden
    golden_projector = golden @ np.linalg.inv(golden_metric) @ golden.T @ metric
    leverage = np.diag(golden_projector)
    check(f"{level}_golden_leverage_nonnegative", np.min(leverage) > -1.0e-10)
    check(f"{level}_golden_leverage_at_most_one", np.max(leverage) < 1.0 + 1.0e-10)

    profiles = {
        "constant": np.ones(dimension),
        "sqrt_monodromy": np.sqrt(weights),
        "inv_sqrt_monodromy": 1.0 / np.sqrt(weights),
        # A parameter-free diagnostic tied to the actual golden two-plane.
        "one_plus_golden_leverage": 1.0 + leverage,
        # The floor is the uniform mass of one vertex.  This keeps the profile
        # strictly positive while allowing the golden projector to localize it.
        "dimension_floor_plus_golden_leverage": 1.0 / dimension + leverage,
        "dimension_square_floor_plus_golden_leverage": 1.0 / (dimension * dimension) + leverage,
    }

    for profile_name, raw_profile in profiles.items():
        # Scaling the profile only rescales the energy and is absorbed by the
        # disclosed compression scale.  Weighted-mean one keeps rows comparable.
        phi = raw_profile / (np.dot(mu, raw_profile) / np.sum(mu))
        diagonal = np.diag(phi)
        profile_gram = diagonal @ gram @ diagonal - np.diag(phi * (gram @ phi))
        profile_gram = (profile_gram + profile_gram.T) / 2.0

        stationary = mu * phi
        stationary /= np.sum(stationary)
        covariance = np.diag(stationary) - np.outer(stationary, stationary)
        graph_eigenvalues, covariance_eigenvalues, covariance_rank = (
            positive_generalized_eigenvalues(profile_gram, covariance)
        )

        check(f"{level}_{profile_name}_profile_positive", np.min(phi) > 0)
        check(f"{level}_{profile_name}_constant_kernel", np.max(np.abs(profile_gram @ np.ones(dimension))) < 1.0e-7)
        check(f"{level}_{profile_name}_covariance_rank", covariance_rank == dimension - 1)
        check(f"{level}_{profile_name}_edge_form_psd", graph_eigenvalues[0] > -1.0e-7)

        comparisons = {}
        for target in targets:
            comparisons[target["basis"]] = fan_pall_interval(
                graph_eigenvalues, target["eigenvalues"]
            )

        rows.append(
            {
                "level": level,
                "dimension": dimension,
                "profile": profile_name,
                "profile_min": float(np.min(phi)),
                "profile_max": float(np.max(phi)),
                "covariance_rank": covariance_rank,
                "covariance_positive_min": float(covariance_eigenvalues[-covariance_rank]),
                "covariance_max": float(covariance_eigenvalues[-1]),
                "energy_min": float(graph_eigenvalues[0]),
                "energy_max": float(graph_eigenvalues[-1]),
                "energy_condition_number": float(graph_eigenvalues[-1] / graph_eigenvalues[0]),
                "fan_pall_scale_intervals": comparisons,
            }
        )
        print(
            level,
            profile_name,
            "condition",
            rows[-1]["energy_condition_number"],
            "compact-bump feasible",
            comparisons["five_compact_even_Cinf_bumps"],
            flush=True,
        )


receipt = {
    "all_pass": True,
    "checks_passed": len(checks),
    "checks": checks,
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "target_source": str(target_source.relative_to(rh_root)),
    "target_source_sha256": hashlib.sha256(target_source.read_bytes()).hexdigest(),
    "targets": targets,
    "profiles": {
        "constant": "phi_i = 1",
        "sqrt_monodromy": "phi_i = sqrt(w_i)",
        "inv_sqrt_monodromy": "phi_i = 1/sqrt(w_i)",
        "one_plus_golden_leverage": "phi_i = 1 + diag(P_g)_i, with P_g the Eichler-orthogonal golden projector",
        "dimension_floor_plus_golden_leverage": "phi_i = 1/H + diag(P_g)_i, with P_g the Eichler-orthogonal golden projector",
        "dimension_square_floor_plus_golden_leverage": "phi_i = 1/H^2 + diag(P_g)_i, an extreme localization diagnostic",
    },
    "covariance": "nu_i proportional to (1/w_i) phi_i; C_nu = diag(nu)-nu nu^T",
    "energy": "D_phi K D_phi - diag(phi * (K phi)), K=G sum_{n<=P} Lambda(n)/sqrt(n) L_n",
    "compression_test": "Fan-Pall interlacing for a covariance-preserving isometric compression, with one positive scale per level",
    "rows": rows,
    "scope": "Finite floating-point generalized spectra from exact Brandt matrices and actual prime-power coefficients. Saved Pólya target uses uncertified quadrature. No all-level theorem, vertex sampling map, analytic limit, or RH proof.",
}
output = source.parent / "_out" / "golden_profile_edge_spread_2026_09_12.json"
output.write_text(json.dumps(receipt, indent=2, default=int) + "\n")
print("checks_passed", len(checks), flush=True)
print("receipt", output, flush=True)
