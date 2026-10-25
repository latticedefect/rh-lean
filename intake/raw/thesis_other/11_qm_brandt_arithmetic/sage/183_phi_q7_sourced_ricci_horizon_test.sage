"""Receipt 183: phi-scaled q=7 sourced Ricci flow and horizon/rank-loss test.

QUESTION REGISTERED BEFORE THE RUN
----------------------------------
Can the exact q=7 involution-channel stress from receipt 182, weighted by the
Chapter 12 golden gravity factor, deform the B_2(167) substrate while the
Ward/Goldstone channel stays gapless?  Does that finite flow itself produce a
horizon proxy or loss of the effective 3+1 phase?

EXACT INPUTS
------------
* B_2(167) is the photon/substrate graph and B_7(167) is the gravity-labelled
  Hecke operator.
* The two q=7 cubic response columns C give T_ch = C C^T, rank 2, trace 1.
* alpha_G = (25/27) phi^(-214).
* For every weighted adjacency W, L(W)=D(W)-W obeys L(W) 1 = 0.

MODEL CHOICE (NOT A THEOREM)
----------------------------
Receipt 182 gives a vertex stress density diag(T_ch), but does not give a
unique local edge source on the B_2 graph.  This receipt tests the symmetric
nearest-edge lift

    s_ij = (T_ii + T_jj)/2

and mean-subtracts it in the reversible edge measure.  This is the simplest
local positive-density-to-edge-pressure map; it is a registered hypothesis,
not a derivation from the Brandt algebra.

The positive, total-conductance-normalized flow is

    d log w_ij / dtau = (kbar - kappa_ij)
                        + lambda (s_ij - sbar),

implemented by an exponential step and global conductance normalization.
The same multiplicative factor is applied to both orientations, preserving
the Brandt detailed-balance measure.  Self-loops are held fixed.

PREDICTIONS / FALSIFIERS
------------------------
H1. The lifted source has a nonzero, total-conductance-preserving tangent.
H2. The degree-tracking Laplacian has an exact/numerical Ward zero mode at
    every recorded step for every lambda.
H3. At the physical lambda=alpha_G~1.75e-45, an O(1) dimensionless flow run is
    numerically identical to the unsourced run; the source/curvature tangent
    ratio quantifies the scale separation.
H4. Finite exponential steps cannot create an exact graph disconnection or
    rank-loss event from positive weights.  A vanishing-conductance horizon
    can only be asymptotic or require an explicit surgery/causal rule.
H5. Order-one dimensionless source strengths should measurably change at least
    one flow observable.  If not, this local lift is dynamically irrelevant.

WHAT THIS CANNOT PROVE
----------------------
An irregular finite graph has no supplied momentum-coordinate map or lapse
functional N[W].  Heat-trace spectral dimension and cut conductance are finite
proxies; neither is by itself a derivation of a Lorentzian 3+1 metric or an
event horizon.  The receipt reports that boundary explicitly.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json
import math
import numpy as np


HERE = Path(__file__).resolve().parent
OUT = HERE / "_out"
OUT.mkdir(exist_ok=True)
SRC = Path(__file__).resolve()
if SRC.name.endswith(".sage.py"):
    SRC = SRC.with_suffix("")

checks = []
data = {}


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


def basis_vector(index, n=15, ring=QQ):
    return vector(ring, [1 if j == index else 0 for j in range(n)])


def support_graph(adjacency):
    n = adjacency.nrows()
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if adjacency[i, j] != 0 or adjacency[j, i] != 0]
    graph = Graph([list(range(n)), edges], format="vertices_and_edges")
    distance = {(i, j): (0 if i == j else graph.distance(i, j))
                for i in range(n) for j in range(n)}
    return graph, edges, distance


def ollivier_curvature_float(adjacency, edge, distance):
    """Non-lazy weighted Ollivier curvature in the thesis convention."""
    i, j = edge
    n = adjacency.nrows()
    degree_i = float(sum(adjacency[i, k] for k in range(n)))
    degree_j = float(sum(adjacency[j, k] for k in range(n)))
    if degree_i <= 1e-300 or degree_j <= 1e-300:
        return 0.0
    mu_i = [float(adjacency[i, k]) / degree_i for k in range(n)]
    mu_j = [float(adjacency[j, k]) / degree_j for k in range(n)]
    left = [k for k in range(n) if mu_i[k] > 1e-16]
    right = [k for k in range(n) if mu_j[k] > 1e-16]
    lp = MixedIntegerLinearProgram(maximization=False, solver="GLPK")
    transport = lp.new_variable(real=True, nonnegative=True)
    lp.set_objective(sum(distance[(a, b)] * transport[a, b]
                         for a in left for b in right))
    for a in left:
        lp.add_constraint(sum(transport[a, b] for b in right) == mu_i[a])
    for b in right:
        lp.add_constraint(sum(transport[a, b] for a in left) == mu_j[b])
    lp.solve()
    return 1.0 - float(lp.get_objective_value()) / float(distance[(i, j)])


def all_curvatures(adjacency, edges, distance):
    return {edge: ollivier_curvature_float(adjacency, edge, distance)
            for edge in edges}


def reversible_conductance(adjacency, metric_diag, edge):
    i, j = edge
    left = float(metric_diag[i] * adjacency[i, j])
    right = float(metric_diag[j] * adjacency[j, i])
    # Detailed balance should make these equal; average suppresses roundoff.
    return (left + right) / 2.0


def weighted_mean(values, weights):
    denominator = sum(weights.values())
    return sum(weights[e] * values[e] for e in values) / denominator


def min_conductance_cut(adjacency, metric_diag, edges):
    """Undirected reversible Cheeger proxy, including loops in vertex volume."""
    n = adjacency.nrows()
    conductance = {e: reversible_conductance(adjacency, metric_diag, e)
                   for e in edges}
    volume = [float(metric_diag[i] * sum(adjacency[i, j]
                                        for j in range(n)))
              for i in range(n)]
    total = sum(volume)
    best = None
    # Require vertex zero in S to remove complement duplicates.
    for mask in range(1, 1 << n):
        if not (mask & 1) or mask == (1 << n) - 1:
            continue
        vol_s = sum(volume[i] for i in range(n) if mask & (1 << i))
        denom = min(vol_s, total - vol_s)
        if denom <= 1e-300:
            continue
        cut = sum(c for (i, j), c in conductance.items()
                  if bool(mask & (1 << i)) != bool(mask & (1 << j)))
        ratio = cut / denom
        if best is None or ratio < best[0]:
            subset = [i for i in range(n) if mask & (1 << i)]
            best = (ratio, subset, cut, denom)
    return best


def spectral_metrics(adjacency, metric_diag):
    """Ward, normalized spectrum, heat spectral dimension, and matrix ranks."""
    n = adjacency.nrows()
    W = np.array([[float(adjacency[i, j]) for j in range(n)]
                  for i in range(n)], dtype=float)
    degrees = W.sum(axis=1)
    L = np.diag(degrees) - W
    ward_residual = float(np.max(np.abs(L @ np.ones(n))))

    m = np.array([float(v) for v in metric_diag], dtype=float)
    sqrt_m = np.diag(np.sqrt(m))
    inv_sqrt_m = np.diag(1.0 / np.sqrt(m))
    symmetric_L = sqrt_m @ L @ inv_sqrt_m
    symmetry_residual = float(np.max(np.abs(symmetric_L - symmetric_L.T)))
    inv_sqrt_d = np.diag(1.0 / np.sqrt(degrees))
    normalized_L = inv_sqrt_d @ symmetric_L @ inv_sqrt_d
    eig = np.linalg.eigvalsh((normalized_L + normalized_L.T) / 2.0)
    eig[np.abs(eig) < 1e-13] = 0.0
    zero_multiplicity = int(np.sum(np.abs(eig) < 1e-9))
    gap = float(eig[zero_multiplicity]) if zero_multiplicity < n else 0.0

    times = np.logspace(-2, 3, 500)
    ds = []
    for time in times:
        factors = np.exp(-time * eig)
        ds.append(float(2.0 * time * np.sum(eig * factors) /
                        np.sum(factors)))
    max_index = int(np.argmax(ds))

    singular = np.linalg.svd(W, compute_uv=False)
    scale = max(singular) if len(singular) else 1.0
    adjacency_rank = int(np.sum(singular > 1e-10 * scale))
    return {
        "ward_residual": ward_residual,
        "symmetric_laplacian_residual": symmetry_residual,
        "normalized_laplacian_eigenvalues": [float(v) for v in eig],
        "zero_multiplicity": zero_multiplicity,
        "normalized_gap": gap,
        "heat_spectral_dimension_max": ds[max_index],
        "heat_spectral_dimension_peak_time": float(times[max_index]),
        "adjacency_rank_relative_1e-10": adjacency_rank,
        "adjacency_min_relative_singular_value": float(min(singular) / scale),
    }


def flow_metrics(adjacency, metric_diag, edges):
    weights = [reversible_conductance(adjacency, metric_diag, e)
               for e in edges]
    maximum = max(weights)
    active_threshold = 1e-8 * maximum
    active_edges = [e for e in edges
                    if reversible_conductance(adjacency, metric_diag, e)
                    >= active_threshold]
    active_graph = Graph(len(metric_diag))
    active_graph.add_edges(active_edges)
    component_sizes = sorted(
        [len(component) for component in active_graph.connected_components()],
        reverse=True,
    )
    cut = min_conductance_cut(adjacency, metric_diag, edges)
    result = spectral_metrics(adjacency, metric_diag)
    result.update({
        "min_edge_conductance_over_max": float(min(weights) / maximum),
        "active_edge_relative_threshold": 1e-8,
        "active_edge_count": len(active_edges),
        "active_component_sizes": component_sizes,
        "cheeger_proxy": float(cut[0]),
        "cheeger_minimizing_subset": [int(v) for v in cut[1]],
        "cheeger_cut_weight": float(cut[2]),
        "cheeger_denominator": float(cut[3]),
    })
    return result


# ---------------------------------------------------------------------------
# 1. Exact q=7 channel stress and its local lift to B_2 edges
# ---------------------------------------------------------------------------

module = BrandtModule(167)
B2 = matrix(QQ, module.hecke_matrix(2))
B7 = matrix(QQ, module.hecke_matrix(7))
AtkinLehner = matrix(QQ, module.hecke_matrix(167))
n = B2.nrows()
I15 = identity_matrix(QQ, n)
one = vector(QQ, [1] * n)
metric_diag_exact = vector(QQ, [1 / QQ(w)
                                for w in module.monodromy_weights()])
metric_diag_float = [float(v) for v in metric_diag_exact]

check("B2_Ward_row_sum_is_3", B2 * one == 3 * one)
check("B7_Ward_row_sum_is_8", B7 * one == 8 * one)
check("B2_detailed_balance", diagonal_matrix(metric_diag_exact) * B2 ==
      B2.transpose() * diagonal_matrix(metric_diag_exact))

Q1 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
])
Q2 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0,
])
Pout = I15 - Q1 ** 2 - Q2 ** 2
Rates = PolynomialRing(QQ, names=("omega1", "omega2"))
omega1, omega2 = Rates.gens()
A = omega1 * Q1.change_ring(Rates) + omega2 * Q2.change_ring(Rates)
H7 = (8 * I15 - B7).change_ring(Rates) - A
leading7 = -(Pout.change_ring(Rates) * H7 ** 3 *
             one.change_ring(Rates)) / factorial(3)
c1 = vector(QQ, [entry.monomial_coefficient(omega1 ** 2)
                  for entry in leading7])
c2 = vector(QQ, [entry.monomial_coefficient(omega2 ** 2)
                  for entry in leading7])
C = matrix(QQ, [c1, c2]).transpose()
T_channel = C * C.transpose()
T_diag = vector(QQ, [T_channel[i, i] for i in range(n)])

check("q7_channel_stress_rank_2", T_channel.rank() == 2)
check("q7_channel_stress_trace_1", T_channel.trace() == 1)
check("q7_channel_stress_W_even",
      AtkinLehner * T_channel * AtkinLehner.transpose() == T_channel)

graph2, edges2, distance2 = support_graph(B2)
edge_source_exact = {
    e: (T_diag[e[0]] + T_diag[e[1]]) / 2 for e in edges2
}
check("vertex_density_edge_lift_is_nonconstant",
      len(set(edge_source_exact.values())) > 1)
direct_T_overlap = [e for e in edges2 if T_channel[e[0], e[1]] != 0]

conductance0_exact = {
    e: (metric_diag_exact[e[0]] * B2[e[0], e[1]] +
        metric_diag_exact[e[1]] * B2[e[1], e[0]]) / 2
    for e in edges2
}
source_mean_exact = (
    sum(conductance0_exact[e] * edge_source_exact[e] for e in edges2) /
    sum(conductance0_exact.values())
)
source_tangent_exact = {
    e: conductance0_exact[e] * (edge_source_exact[e] - source_mean_exact)
    for e in edges2
}
check("source_tangent_preserves_total_conductance_exactly",
      sum(source_tangent_exact.values()) == 0)
check("source_tangent_is_nonzero",
      any(value != 0 for value in source_tangent_exact.values()))

source_raw = {e: float(edge_source_exact[e]) for e in edges2}
conductance0 = {e: float(conductance0_exact[e]) for e in edges2}
source_mean0 = weighted_mean(source_raw, conductance0)
source_variance0 = weighted_mean(
    {e: (source_raw[e] - source_mean0) ** 2 for e in edges2},
    conductance0,
)
source_rms0 = math.sqrt(source_variance0)
source_normalized = {
    e: (source_raw[e] - source_mean0) / source_rms0 for e in edges2
}

data["source"] = {
    "definition": "s_ij=(T_ii+T_jj)/2 on B2 support",
    "status": "model choice; symmetric nearest-edge lift",
    "q7_channel_columns": [[str(v) for v in c1], [str(v) for v in c2]],
    "q7_T_diagonal": [str(v) for v in T_diag],
    "B2_edge_count": len(edges2),
    "direct_T_offdiagonal_overlap_edges": [list(e) for e in direct_T_overlap],
    "raw_edge_source": {"%d-%d" % e: str(edge_source_exact[e])
                        for e in edges2},
    "initial_reversible_source_mean": str(source_mean_exact),
    "initial_source_rms_float": source_rms0,
}


# ---------------------------------------------------------------------------
# 2. Initial exact/controlled scale comparison
# ---------------------------------------------------------------------------

curvature0 = all_curvatures(matrix(RDF, B2), edges2, distance2)
kbar0 = weighted_mean(curvature0, conductance0)
ricci_tangent = {
    e: conductance0[e] * (kbar0 - curvature0[e]) for e in edges2
}
source_tangent_normalized = {
    e: conductance0[e] * source_normalized[e] for e in edges2
}
ricci_norm = math.sqrt(sum(v * v for v in ricci_tangent.values()))
source_norm = math.sqrt(sum(v * v for v in source_tangent_normalized.values()))

RF = RealField(200)
phi = (RF(5).sqrt() + 1) / 2
alpha_G = RF(25) / 27 * phi ** (-214)
physical_tangent_ratio = float(alpha_G) * source_norm / ricci_norm

check("initial_Ricci_tangent_preserves_total_conductance_numerically",
      abs(sum(ricci_tangent.values())) < 1e-12)
check("physical_phi_source_is_below_double_precision_flow_resolution",
      float(alpha_G) < 1e-40 and physical_tangent_ratio < 1e-40)

data["initial_scale_comparison"] = {
    "phi": phi.str(digits=30),
    "alpha_G=(25/27)phi^-214": alpha_G.str(digits=30),
    "weighted_mean_curvature": kbar0,
    "Ricci_tangent_Euclidean_norm": ricci_norm,
    "unit_lambda_source_tangent_Euclidean_norm": source_norm,
    "physical_source_to_Ricci_tangent_norm_ratio": physical_tangent_ratio,
    "conclusion": (
        "In the dimensionless normalized flow, alpha_G is a physical unit "
        "conversion too small to alter an O(1) run.  Geometry selection must "
        "be tested with a rescaled dimensionless lambda before restoring G."
    ),
}


# ---------------------------------------------------------------------------
# 3. Positive sourced flow scan
# ---------------------------------------------------------------------------

def run_flow(lambda_value, steps=160, dt=0.05, recompute_every=10):
    adjacency = matrix(RDF, B2)
    initial_total = sum(reversible_conductance(
        adjacency, metric_diag_float, e) for e in edges2)
    curvatures = all_curvatures(adjacency, edges2, distance2)
    trajectory = []

    def record(step):
        metrics = flow_metrics(adjacency, metric_diag_float, edges2)
        metrics["step"] = int(step)
        metrics["tau"] = float(step * dt)
        trajectory.append(metrics)

    record(0)
    for step in range(1, steps + 1):
        conductances = {e: reversible_conductance(
            adjacency, metric_diag_float, e) for e in edges2}
        kbar = weighted_mean(curvatures, conductances)
        sbar = weighted_mean(source_normalized, conductances)

        for i, j in edges2:
            rate = ((kbar - curvatures[(i, j)]) +
                    float(lambda_value) * (source_normalized[(i, j)] - sbar))
            factor = math.exp(dt * rate)
            adjacency[i, j] *= factor
            adjacency[j, i] *= factor

        total = sum(reversible_conductance(
            adjacency, metric_diag_float, e) for e in edges2)
        normalization = initial_total / total
        for i, j in edges2:
            adjacency[i, j] *= normalization
            adjacency[j, i] *= normalization

        if step % recompute_every == 0:
            curvatures = all_curvatures(adjacency, edges2, distance2)
        if step % 40 == 0 or step == steps:
            record(step)

    return adjacency, trajectory


lambda_scan = [
    ("unsourced", 0.0),
    ("physical_alpha_G", float(alpha_G)),
    ("lambda_0p10", 0.10),
    ("quarter_strength", 0.25),
    ("lambda_0p50", 0.50),
    ("lambda_0p75", 0.75),
    ("unit_strength", 1.0),
    ("lambda_1p50", 1.50),
    ("lambda_2p00", 2.00),
    ("lambda_3p00", 3.00),
    ("strong_strength", 4.0),
]

scan_results = {}
final_matrices = {}
for label, lambda_value in lambda_scan:
    print("RUN", label, "lambda=", lambda_value, flush=True)
    final, trajectory = run_flow(lambda_value)
    final_matrices[label] = final
    scan_results[label] = {
        "lambda": lambda_value,
        "trajectory": trajectory,
        "final": trajectory[-1],
    }

all_ward_residuals = [
    row["ward_residual"]
    for result in scan_results.values()
    for row in result["trajectory"]
]
all_zero_multiplicities = [
    row["zero_multiplicity"]
    for result in scan_results.values()
    for row in result["trajectory"]
]
all_cheeger = [
    row["cheeger_proxy"]
    for result in scan_results.values()
    for row in result["trajectory"]
]
all_min_edges = [
    row["min_edge_conductance_over_max"]
    for result in scan_results.values()
    for row in result["trajectory"]
]

check("Ward_zero_mode_survives_every_recorded_flow_step",
      max(all_ward_residuals) < 1e-12)
check("finite_positive_flow_keeps_every_supported_edge_positive",
      min(all_min_edges) > 0)
check("finite_positive_flow_has_nonzero_conductance_proxy",
      min(all_cheeger) > 0 and min(all_min_edges) > 0)

baseline = np.array([[float(final_matrices["unsourced"][i, j])
                      for j in range(n)] for i in range(n)])
physical = np.array([[float(final_matrices["physical_alpha_G"][i, j])
                      for j in range(n)] for i in range(n)])
strong = np.array([[float(final_matrices["strong_strength"][i, j])
                    for j in range(n)] for i in range(n)])
physical_difference = float(np.max(np.abs(physical - baseline)))
strong_difference = float(np.max(np.abs(strong - baseline)))

check("physical_alpha_G_run_equals_unsourced_at_double_precision",
      physical_difference == 0.0)
check("order_one_q7_source_changes_the_flow",
      strong_difference > 1e-4)

effective_horizon_threshold = 1e-8
effective_horizon_candidates = [
    (float(result["lambda"]), label, result["final"]["cheeger_proxy"])
    for label, result in scan_results.items()
    if float(result["lambda"]) > 1e-20 and
    result["final"]["cheeger_proxy"] < effective_horizon_threshold
]
effective_horizon_candidates.sort()
first_scanned_effective_horizon = (
    effective_horizon_candidates[0] if effective_horizon_candidates else None
)

data["flow"] = {
    "equation": (
        "d log w_ij/dtau=(kbar-kappa_ij)+lambda(s_ij-sbar), "
        "with reversible means and total conductance normalization"
    ),
    "steps": 160,
    "dt": 0.05,
    "curvature_recompute_every": 10,
    "lambda_scan": scan_results,
    "physical_final_max_difference_from_unsourced": physical_difference,
    "strong_final_max_difference_from_unsourced": strong_difference,
    "recorded_numerical_zero_multiplicities": all_zero_multiplicities,
    "maximum_numerical_zero_multiplicity": max(all_zero_multiplicities),
    "effective_horizon_proxy_threshold": effective_horizon_threshold,
    "first_scanned_lambda_below_horizon_proxy_threshold": (
        first_scanned_effective_horizon
    ),
    "finite_time_theorem": (
        "The exponential update preserves every initially positive supported "
        "edge at finite step.  Exact disconnection/rank loss therefore "
        "requires an asymptotic limit or an explicit surgery rule.  Additional "
        "eigenvalues below the numerical zero threshold are reported separately "
        "as effective spectral freeze-out, not exact topological disconnection."
    ),
}


# ---------------------------------------------------------------------------
# 4. Honest horizon and 3+1 status
# ---------------------------------------------------------------------------

baseline_final = scan_results["unsourced"]["final"]
strong_final = scan_results["strong_strength"]["final"]
data["horizon_and_dimension_status"] = {
    "horizon_proxy_used": "minimum reversible cut conductance",
    "unsourced_final_cheeger_proxy": baseline_final["cheeger_proxy"],
    "strong_final_cheeger_proxy": strong_final["cheeger_proxy"],
    "unsourced_final_zero_multiplicity": baseline_final["zero_multiplicity"],
    "strong_final_zero_multiplicity": strong_final["zero_multiplicity"],
    "unsourced_heat_dimension_peak": (
        baseline_final["heat_spectral_dimension_max"]
    ),
    "strong_heat_dimension_peak": strong_final["heat_spectral_dimension_max"],
    "strong_active_component_sizes_at_1e-8": (
        strong_final["active_component_sizes"]
    ),
    "verdict": (
        "No finite-time horizon or terminal rank loss is derived by this "
        "positive undirected flow.  Ward masslessness is exact; source-driven "
        "deformation is measurable only after rescaling lambda.  A physical "
        "black-hole test still needs a causal/directed transfer operator and "
        "a derived lapse or band-coordinate metric.  Numerical adjacency rank "
        "or component count is not spacetime dimension."
    ),
    "missing_map": (
        "No momentum-coordinate embedding is supplied, so the heat spectral "
        "dimension cannot be promoted to a Lorentzian rank/signature test."
    ),
}


data["checks"] = checks
data["all_pass"] = all(item["passed"] for item in checks)
data["source_sha256"] = hashlib.sha256(SRC.read_bytes()).hexdigest()

output_path = OUT / "183_phi_q7_sourced_ricci_horizon_test.json"
output_path.write_text(json.dumps(data, indent=2, default=str) + "\n")

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": data["all_pass"],
    "alpha_G": data["initial_scale_comparison"]["alpha_G=(25/27)phi^-214"],
    "physical_source_to_Ricci_tangent_ratio": physical_tangent_ratio,
    "physical_run_max_difference_from_unsourced": physical_difference,
    "strong_run_max_difference_from_unsourced": strong_difference,
    "unsourced_final_cheeger": baseline_final["cheeger_proxy"],
    "strong_final_cheeger": strong_final["cheeger_proxy"],
    "unsourced_final_heat_dimension_peak": (
        baseline_final["heat_spectral_dimension_max"]
    ),
    "strong_final_heat_dimension_peak": (
        strong_final["heat_spectral_dimension_max"]
    ),
    "strong_active_component_sizes_at_1e-8": (
        strong_final["active_component_sizes"]
    ),
    "first_scanned_effective_horizon": first_scanned_effective_horizon,
    "verdict": data["horizon_and_dimension_status"]["verdict"],
    "output": str(output_path),
}, indent=2, default=str))
