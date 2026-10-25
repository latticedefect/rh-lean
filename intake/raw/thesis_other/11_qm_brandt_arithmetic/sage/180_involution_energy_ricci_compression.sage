"""Receipt 180: exact involution energy and conditional Ricci compression.

THEOREM-GRADE FINITE CONTENT
----------------------------
On the level-167 Brandt module this receipt proves exactly that:

  1. the two-phase rotating Atkin-Lehner operator J is an involution;
  2. its infinitesimal flip speed has positive G-Hilbert-Schmidt energy
         E_flip = omega_1^2 + omega_2^2;
  3. this energy is even under either orientation reversal;
  4. the first complex-time output from the photon is
         z^3/3 (omega_1^2 channel_A + omega_2^2 channel_B);
  5. scaling the exact Ricci tangent by the nonnegative channel-B flip energy
     preserves the Ward zero mode when the Hamiltonian is D(W)-W;
  6. at the initial Ricci tangent, curvature +1/3 edges shrink and curvature
     -2/3 edges grow.

IDENTIFICATION / ASSUMPTION BOUNDARY
------------------------------------
The exact algebra does not prove that channel_B is continuum compression, that
compression is Einstein gravity, or that flip energy multiplies the Ricci
vector field.  The final coupling is an explicit conditional model:

    dW/dtau = gamma * E_compression * RicciVectorField(W), gamma >= 0.

Under that stated coupling, the Ward conclusion is exact.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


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


def basis_vector(index, ring=QQ):
    return vector(ring, [1 if j == index else 0 for j in range(15)])


def simple_graph(adjacency):
    n = adjacency.nrows()
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if adjacency[i, j] != 0 or adjacency[j, i] != 0]
    return Graph([list(range(n)), edges], format="vertices_and_edges"), edges


def exact_curvature(adjacency):
    """Exact Ollivier curvature in the receipt-61/179 convention."""
    n = adjacency.nrows()
    graph, edges = simple_graph(adjacency)
    transition = adjacency / 3
    distance = {(a, b): (0 if a == b else graph.distance(a, b))
                for a in range(n) for b in range(n)}
    curvature = matrix(QQ, n)
    for i, j in edges:
        left_support = [k for k in range(n) if transition[i, k] != 0]
        right_support = [l for l in range(n) if transition[j, l] != 0]
        lp = MixedIntegerLinearProgram(maximization=False, solver="PPL")
        transport = lp.new_variable(real=True, nonnegative=True)
        lp.set_objective(sum(distance[(k, l)] * transport[k, l]
                             for k in left_support for l in right_support))
        for k in left_support:
            lp.add_constraint(sum(transport[k, l] for l in right_support)
                              == transition[i, k])
        for l in right_support:
            lp.add_constraint(sum(transport[k, l] for k in left_support)
                              == transition[j, l])
        lp.solve()
        curvature[i, j] = curvature[j, i] = 1 - QQ(lp.get_objective_value())
    return edges, curvature


# ---------------------------------------------------------------------------
# 1. Brandt involution and its two independent angular rates
# ---------------------------------------------------------------------------

module = BrandtModule(167)
B = matrix(QQ, module.hecke_matrix(2))
W = matrix(QQ, module.hecke_matrix(167))
n = B.nrows()
I15 = identity_matrix(QQ, n)
one = vector(QQ, [1] * n)
G = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])

Q1 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
])
Q2 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0,
])
P1 = Q1 ** 2
P2 = Q2 ** 2
P = P1 + P2
Pout = I15 - P

check("Atkin_Lehner_is_involution", W ** 2 == I15)
check("two_generators_are_W_odd", W * Q1 * W == -Q1 and W * Q2 * W == -Q2)
check("rate_planes_are_disjoint", Q1 * Q2 == 0 and P1 * P2 == 0)
check("positive_metric_symmetrizes_B", G * B == B.transpose() * G)
check("W_is_G_orthogonal", W.transpose() * G * W == G)

# Exact finite phase-dependent involution.  z_1 and z_2 stand for e^{i phi_1}
# and e^{i phi_2}; no analytic approximation is used.
Phase = LaurentPolynomialRing(QQ, names=("z1", "z2"))
z1, z2 = Phase.gens()
phase_diagonal = []
for i in range(n):
    phase_diagonal.append(z1 ** Q1[i, i] * z2 ** Q2[i, i])
Rphase = diagonal_matrix(Phase, phase_diagonal)
Jphase = Rphase * W.change_ring(Phase) * Rphase.inverse()
check("spiraling_operator_is_exact_involution",
      Jphase ** 2 == identity_matrix(Phase, n))


# ---------------------------------------------------------------------------
# 2. The natural positive kinetic energy is exactly quadratic in flip rate
# ---------------------------------------------------------------------------

Rates = PolynomialRing(QQ, names=("omega1", "omega2"))
omega1, omega2 = Rates.gens()
Arate = omega1 * Q1.change_ring(Rates) + omega2 * Q2.change_ring(Rates)
Wrate = W.change_ring(Rates)
Grate = G.change_ring(Rates)

# For J(t)=R(t) W R(t)^-1, dot J = i[A,J].  At phi=0, [A,W]
# differs from dot J only by i, which does not change its positive norm.
flip_speed_without_i = Arate * Wrate - Wrate * Arate
check("flip_speed_is_twice_rate_times_involution",
      flip_speed_without_i == 2 * Arate * Wrate)

def G_adjoint(operator):
    return Grate.inverse() * operator.transpose() * Grate


flip_speed_norm = (
    G_adjoint(flip_speed_without_i) * flip_speed_without_i
).trace()
check("flip_speed_norm_exact",
      flip_speed_norm == 8 * (omega1 ** 2 + omega2 ** 2))

E_flip = flip_speed_norm / 8
check("normalized_flip_energy_exact",
      E_flip == omega1 ** 2 + omega2 ** 2)
check("flip_energy_even_in_each_orientation",
      E_flip.subs({omega1: -omega1}) == E_flip and
      E_flip.subs({omega2: -omega2}) == E_flip)

data["involution_energy"] = {
    "definition": "Tr_G([A,W]^dagger_G [A,W])/8",
    "exact_value": str(E_flip),
    "interpretation": (
        "Natural positive kinetic functional of the involution; choosing this "
        "functional as physical energy is a model postulate."
    ),
}


# ---------------------------------------------------------------------------
# 3. Exact quadratic transfer from flip energy to the two output channels
# ---------------------------------------------------------------------------

L0 = 3 * I15 - B
channel_A = basis_vector(3) + basis_vector(5)
channel_B = basis_vector(13)
L = L0.change_ring(Rates)
H = L - Arate
oneR = one.change_ring(Rates)
PoutR = Pout.change_ring(Rates)

check("no_output_at_complex_time_order_1", PoutR * H * oneR == 0)
check("no_output_at_complex_time_order_2", PoutR * H ** 2 * oneR == 0)
H3_output = PoutR * H ** 3 * oneR
expected_H3 = -2 * (
    omega1 ** 2 * channel_A.change_ring(Rates)
    + omega2 ** 2 * channel_B.change_ring(Rates)
)
check("first_output_is_exactly_quadratic", H3_output == expected_H3)

# exp(-zH) contributes -z^3 H^3/3! at this first nonzero order.
leading_output_coefficient = -H3_output / factorial(3)
expected_leading = (
    omega1 ** 2 * channel_A.change_ring(Rates)
    + omega2 ** 2 * channel_B.change_ring(Rates)
) / 3
check("complex_time_leading_output_exact",
      leading_output_coefficient == expected_leading)
check("channel_A_B_are_linearly_independent",
      matrix(QQ, [channel_A, channel_B]).rank() == 2)

data["channel_transfer"] = {
    "first_nonzero_complex_time_order": 3,
    "coefficient": "(omega1^2 channel_A + omega2^2 channel_B)/3",
    "channel_A_support": [3, 5],
    "channel_B_support": [13],
    "physical_assignment": (
        "The thesis proposes A=shear/EM and B=compression/gravity; the exact "
        "Brandt calculation alone proves two channels, not those continuum labels."
    ),
}


# ---------------------------------------------------------------------------
# 4. Conditional coupling of the channel-B flip energy to Ricci compression
# ---------------------------------------------------------------------------

edges, curvature = exact_curvature(B)
kbar = (sum(B[i, j] * curvature[i, j] for i, j in edges) /
        sum(B[i, j] for i, j in edges))
Wdot = matrix(QQ, n, n,
              lambda i, j: B[i, j] * (kbar - curvature[i, j]))
check("weighted_mean_curvature_exact", kbar == -QQ(3) / 20)
check("Ricci_tangent_preserves_total_edge_weight",
      sum(Wdot[i, j] for i, j in edges) == 0)

positive_curvature_edges = [edge for edge in edges
                            if curvature[edge[0], edge[1]] == QQ(1) / 3]
max_negative_curvature_edges = [edge for edge in edges
                                if curvature[edge[0], edge[1]] == -QQ(2) / 3]
check("positive_curvature_edges_shrink",
      all(Wdot[i, j] < 0 for i, j in positive_curvature_edges))
check("most_negative_curvature_edges_grow",
      all(Wdot[i, j] > 0 for i, j in max_negative_curvature_edges))
check("extreme_Ricci_factors_exact",
      kbar - QQ(1) / 3 == -QQ(29) / 60 and
      kbar + QQ(2) / 3 == QQ(31) / 60)

# CONDITIONAL MODEL: identify channel_B as compression and let its nonnegative
# flip energy omega2^2 set the speed along the exact Ricci vector field.
Flow = PolynomialRing(QQ, names=("s", "w1", "w2"))
s, w1, w2 = Flow.gens()
W_energy_driven = B.change_ring(Flow) + s * w2 ** 2 * Wdot.change_ring(Flow)
oneF = vector(Flow, [1] * n)
D_energy_driven = diagonal_matrix(Flow, list(W_energy_driven * oneF))
L_energy_driven = D_energy_driven - W_energy_driven

check("energy_driven_geometric_Laplacian_has_exact_Ward_mode",
      L_energy_driven * oneF == 0)
check("reversing_compression_flip_does_not_reverse_Ricci_direction",
      W_energy_driven.subs({w2: -w2}) == W_energy_driven)
check("zero_compression_rate_stops_conditional_Ricci_motion",
      W_energy_driven.subs({w2: 0}) == B.change_ring(Flow))

data["conditional_Ricci_coupling"] = {
    "assumption": "dW/dtau = gamma * omega2^2 * RicciVectorField(W)",
    "initial_kbar": str(kbar),
    "curvature_plus_one_third_factor": str(kbar - QQ(1) / 3),
    "curvature_minus_two_thirds_factor": str(kbar + QQ(2) / 3),
    "Ward_result": "[D(W)-W] 1 = 0 exactly",
    "rigor_boundary": (
        "The implication is exact after the coupling and channel assignment "
        "are stated; neither is derived from B_2(167) alone."
    ),
}


# The bare output channel is null in the thesis Krein energy form.  This is
# why the flip energy must live upstream in the involution kinetic term (or in
# the completed input-output sector), not in the isolated output vector.
Krein = G * B
check("channel_B_is_Krein_null", channel_B * Krein * channel_B == 0)

data["checks"] = checks
data["all_pass"] = all(c["passed"] for c in checks)
data["source_sha256"] = hashlib.sha256(SRC.read_bytes()).hexdigest()

output_path = OUT / "180_involution_energy_ricci_compression.json"
output_path.write_text(json.dumps(data, indent=2, default=str))

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": data["all_pass"],
    "flip_energy": data["involution_energy"]["exact_value"],
    "channel_transfer": data["channel_transfer"]["coefficient"],
    "Ricci_coupling_status": "conditional",
    "output": str(output_path),
}, indent=2))
