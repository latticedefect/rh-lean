"""Receipt 181: gravity-labelled q=7 versus the 8D-to-3+1 projection chain.

This receipt separates three objects which use similar notation in the thesis:

  * q=7: the Hecke degree in B_7(167), labelled gravity in Chapter 11;
  * Q_1,Q_2: two W-odd diagonal generators on the two Atkin-Lehner pairs;
  * R_ES: the exact Elser-Sloane golden projection R^8 -> R^4.

It tests the finite algebra connecting them.  In particular, equal graph
regularity is not treated as an intertwining theorem.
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


def basis_vector(index, n=15, ring=QQ):
    return vector(ring, [1 if j == index else 0 for j in range(n)])


def vector_support(v):
    return [i for i, value in enumerate(v) if value != 0]


# ---------------------------------------------------------------------------
# 1. The four Hecke degrees and the distinct chiral generators
# ---------------------------------------------------------------------------

module = BrandtModule(167)
n = module.dimension()
I15 = identity_matrix(QQ, n)
one = vector(QQ, [1] * n)
G = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])
W = matrix(QQ, module.hecke_matrix(167))
B = {q: matrix(QQ, module.hecke_matrix(q)) for q in [2, 3, 5, 7]}

check("Brandt_dimension_is_15", n == 15)
check("Atkin_Lehner_is_involution", W ** 2 == I15)

Q1 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
])
Q2 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0,
])
Q = Q1 + Q2
P1 = Q1 ** 2
P2 = Q2 ** 2
P = P1 + P2
Pout = I15 - P

check("Q_generators_are_W_odd", W * Q1 * W == -Q1 and W * Q2 * W == -Q2)
check("Q_planes_are_disjoint", Q1 * Q2 == 0 and P.rank() == 4)

hecke_summary = {}
for q, Bq in B.items():
    check("B%d_has_degree_%d" % (q, q + 1), Bq * one == (q + 1) * one)
    check("B%d_commutes_with_W" % q, Bq * W == W * Bq)
    check("B%d_is_G_self_adjoint" % q, G * Bq == Bq.transpose() * G)

    Lq = Pout * Bq * P
    odd = matrix(QQ, [basis_vector(4) - basis_vector(6),
                       basis_vector(7) - basis_vector(8)]).transpose()
    even = matrix(QQ, [basis_vector(4) + basis_vector(6),
                        basis_vector(7) + basis_vector(8)]).transpose()
    check("B%d_odd_sector_has_no_fixed_cell_exit" % q, Pout * Bq * odd == 0)

    exit_columns = Pout * Bq * even
    support = sorted(set(sum([vector_support(exit_columns.column(j))
                              for j in range(exit_columns.ncols())], [])))
    hecke_summary[str(q)] = {
        "row_sum": q + 1,
        "trace": str(Bq.trace()),
        "commutator_rank_Q1": (Bq * Q1 - Q1 * Bq).rank(),
        "commutator_rank_Q2": (Bq * Q2 - Q2 * Bq).rank(),
        "commutator_rank_Q": (Bq * Q - Q * Bq).rank(),
        "active_to_outside_rank": Lq.rank(),
        "even_exit_rank": exit_columns.rank(),
        "even_exit_support": support,
    }

data["hecke_vs_chiral_generators"] = hecke_summary


# ---------------------------------------------------------------------------
# 2. Exact complex-time response for each q-labelled Hecke operator
# ---------------------------------------------------------------------------

Rates = PolynomialRing(QQ, names=("omega1", "omega2"))
omega1, omega2 = Rates.gens()
A = omega1 * Q1.change_ring(Rates) + omega2 * Q2.change_ring(Rates)
oneR = one.change_ring(Rates)
PoutR = Pout.change_ring(Rates)

responses = {}
response_columns = {}
for q, Bq in B.items():
    Hq = ((q + 1) * I15 - Bq).change_ring(Rates) - A
    order1 = PoutR * Hq * oneR
    order2 = PoutR * Hq ** 2 * oneR
    order3 = PoutR * Hq ** 3 * oneR
    check("q%d_no_output_at_order_1" % q, order1 == 0)
    check("q%d_no_output_at_order_2" % q, order2 == 0)

    # exp(-zH) contributes -H^3/3! at this first candidate order.
    leading = -order3 / factorial(3)
    c11 = vector(QQ, [entry.monomial_coefficient(omega1 ** 2)
                       for entry in leading])
    c12 = vector(QQ, [entry.monomial_coefficient(omega1 * omega2)
                       for entry in leading])
    c22 = vector(QQ, [entry.monomial_coefficient(omega2 ** 2)
                       for entry in leading])
    check("q%d_cubic_response_has_no_mixed_rate" % q, c12 == 0)
    check("q%d_cubic_response_is_quadratic_only" % q,
          leading == (omega1 ** 2 * c11.change_ring(Rates)
                      + omega2 ** 2 * c22.change_ring(Rates)))

    response_columns[q] = matrix(QQ, [c11, c22]).transpose()
    responses[str(q)] = {
        "first_candidate_order": 3,
        "omega1_squared_vector": list(c11),
        "omega1_squared_support": vector_support(c11),
        "omega2_squared_vector": list(c22),
        "omega2_squared_support": vector_support(c22),
        "response_rank": response_columns[q].rank(),
    }

check("q2_response_reproduces_receipt_180",
      response_columns[2].column(0) == (basis_vector(3) + basis_vector(5)) / 3
      and response_columns[2].column(1) == basis_vector(13) / 3)

combined_2_7 = response_columns[2].augment(response_columns[7])
data["complex_time_responses"] = responses
data["q2_q7_response_comparison"] = {
    "q2_rank": response_columns[2].rank(),
    "q7_rank": response_columns[7].rank(),
    "combined_span_rank": combined_2_7.rank(),
    "same_response_subspace": (
        combined_2_7.rank() == response_columns[2].rank()
        and response_columns[2].rank() == response_columns[7].rank()
    ),
}


# Is B7 merely a polynomial in B2?  Solve exactly if possible.
powers = [I15]
for k in range(1, n):
    powers.append(powers[-1] * B[2])
power_columns = matrix(QQ, n * n, n,
                       lambda row, col: powers[col].list()[row])
b7_flat = vector(QQ, B[7].list())
polynomial_relation = None
try:
    coeffs = power_columns.solve_right(b7_flat)
    reconstructed = sum((coeffs[k] * powers[k] for k in range(n)),
                        zero_matrix(QQ, n))
    check("B7_is_exact_polynomial_in_B2", reconstructed == B[7])
    polynomial_relation = [str(c) for c in coeffs]
except ValueError:
    coeffs = None

data["B7_as_polynomial_in_B2"] = {
    "exists_with_degree_at_most_14": polynomial_relation is not None,
    "coefficients_low_to_high": polynomial_relation,
}

# The actual dimensionally compatible doorway to an 8D projection is not the
# 24-vertex D4 graph.  It is the positive spectral/Krein sector of B2.
Krein_B2 = G * B[2]
check("B2_Krein_form_is_symmetric", Krein_B2.is_symmetric())
check("B2_Krein_form_is_nondegenerate", Krein_B2.rank() == 15)
krein_signature_index = QuadraticForm(QQ, Krein_B2).signature()
positive_krein_dimension = (Krein_B2.rank() + krein_signature_index) // 2
negative_krein_dimension = (Krein_B2.rank() - krein_signature_index) // 2
check("B2_Krein_signature_is_8_plus_7_minus",
      positive_krein_dimension == 8 and negative_krein_dimension == 7)
check("B2_and_B7_commute", B[2] * B[7] == B[7] * B[2])
check("B7_is_self_adjoint_for_B2_Krein_form",
      Krein_B2 * B[7] == B[7].transpose() * Krein_B2)
H2_squared = (3 * I15 - B[2]) ** 2
check("q7_preserves_four_derivative_QG_eigenspaces",
      H2_squared * B[7] == B[7] * H2_squared)

data["eight_dimensional_Krein_doorway"] = {
    "signature": [positive_krein_dimension, negative_krein_dimension],
    "B7_commutes_with_B2": True,
    "B7_is_Krein_self_adjoint": True,
    "H2_squared_commutes_with_B7": True,
    "exact_consequence": (
        "B7 preserves the positive 8D and negative 7D spectral sectors of "
        "the G-self-adjoint B2 operator."
    ),
    "missing_bridge": (
        "An explicit canonical isometry from the positive B2 sector to the "
        "E8 coordinate space on which R_ES is written; dimension equality "
        "alone does not choose this frame or identify an E8 root lattice."
    ),
}


# ---------------------------------------------------------------------------
# 3. Exact Elser-Sloane 8 -> 4 projection and a chosen 3+1 splitting
# ---------------------------------------------------------------------------

x = polygen(QQ, "x")
K = NumberField(x ** 2 - x - 1, "phi")
phi = K.gen()
R = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi ** 2, 1 / phi],
])
scale = 5 + K(5).sqrt()

check("Elser_Sloane_map_has_rank_4", R.rank() == 4)
check("Elser_Sloane_rows_are_orthogonal_equal_norm", R * R.transpose() == scale * identity_matrix(K, 4))

Pi4 = R.transpose() * (R * R.transpose()).inverse() * R
check("normalized_8D_projector_is_idempotent", Pi4 ** 2 == Pi4)
check("normalized_8D_projector_has_rank_4", Pi4.rank() == 4)
check("Elser_Sloane_kernel_has_dimension_4", R.right_kernel().dimension() == 4)

# The following coordinate split is an explicit choice, not a consequence of R.
space_from_4 = matrix(QQ, [[1, 0, 0, 0],
                           [0, 1, 0, 0],
                           [0, 0, 1, 0]])
time_from_4 = matrix(QQ, [[0, 0, 0, 1]])
P3 = diagonal_matrix(QQ, [1, 1, 1, 0])
Pt = diagonal_matrix(QQ, [0, 0, 0, 1])
check("chosen_3_plus_1_split_is_complete", P3 + Pt == identity_matrix(QQ, 4))
check("chosen_space_time_projectors_are_orthogonal", P3 * Pt == 0 and Pt * P3 == 0)
check("chosen_space_rank_is_3", space_from_4.rank() == 3)
check("chosen_time_rank_is_1", time_from_4.rank() == 1)

drop_3_to_2 = matrix(QQ, [[1, 0, 0], [0, 1, 0]])
drop_2_to_1 = matrix(QQ, [[1, 0]])
check("chosen_3_to_2_to_1_chain_has_expected_ranks",
      drop_3_to_2.rank() == 2 and drop_2_to_1.rank() == 1
      and (drop_2_to_1 * drop_3_to_2 * space_from_4).rank() == 1)

data["projection_chain"] = {
    "R_ES_shape": [R.nrows(), R.ncols()],
    "R_ES_rank": R.rank(),
    "R_ES_kernel_dimension": R.right_kernel().dimension(),
    "R_ES_conformal_factor": str(scale),
    "chosen_nested_ranks": [8, 4, 3, 2, 1],
    "rigor_boundary": (
        "R_ES is exact.  Calling one selected R4 axis time and the remaining "
        "axes space is extra Lorentzian/splitting data; the further coordinate "
        "drops are exact maps but not dynamically selected by R_ES."
    ),
}


# ---------------------------------------------------------------------------
# 4. D4/FCC comparison and the exact B7--D4 intertwiner obstruction
# ---------------------------------------------------------------------------

d4_roots = []
for i in range(4):
    for j in range(i + 1, 4):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0, 0, 0, 0]
                v[i], v[j] = si, sj
                d4_roots.append(vector(QQ, v))

D4 = matrix(QQ, 24, 24,
            lambda i, j: 1 if (i != j and d4_roots[i].dot_product(d4_roots[j]) == 1) else 0)
one24 = vector(QQ, [1] * 24)
check("D4_root_count_is_24", len(d4_roots) == 24)
check("D4_graph_is_8_regular", D4 * one24 == 8 * one24)
check("B7_graph_is_8_regular", B[7] * one == 8 * one)

projected3 = set(tuple(v[:3]) for v in d4_roots)
fcc12 = set(p for p in projected3 if sum(1 for entry in p if entry != 0) == 2)
check("D4_drop_to_R3_has_18_distinct_points", len(projected3) == 18)
check("FCC_face_diagonal_subset_has_12_points", len(fcc12) == 12)

cp7 = B[7].charpoly("t")
cpD4 = D4.charpoly("t")
common = gcd(cp7, cpD4)
check("B7_and_D4_are_not_cospectral", cp7 != cpD4)

# Solve D4 F = F B7 for every 24x15 matrix F.  This is the actual linear
# intertwining condition.  A shared constant 8-eigenmode always gives a rank-1
# solution; the nullity records whether anything more exists.
variables = 24 * 15
intertwiner_system = matrix(QQ, variables, variables)
def slot(row, col):
    return row * 15 + col

for i in range(24):
    for j in range(15):
        equation = slot(i, j)
        for k in range(24):
            if D4[i, k] != 0:
                intertwiner_system[equation, slot(k, j)] += D4[i, k]
        for l in range(15):
            if B[7][l, j] != 0:
                intertwiner_system[equation, slot(i, l)] -= B[7][l, j]

intertwiner_kernel = intertwiner_system.right_kernel()
intertwiner_nullity = intertwiner_kernel.dimension()
check("B7_D4_intertwiner_space_is_nonempty", intertwiner_nullity >= 1)
intertwiner_basis_ranks = []
for flat in intertwiner_kernel.basis():
    F = matrix(QQ, 24, 15, list(flat))
    check("intertwiner_basis_element_satisfies_equation",
          D4 * F == F * B[7])
    intertwiner_basis_ranks.append(F.rank())
check("unique_B7_D4_intertwiner_has_rank_1",
      intertwiner_nullity == 1 and intertwiner_basis_ranks == [1])

data["B7_vs_D4"] = {
    "B7_shape": [15, 15],
    "D4_shape": [24, 24],
    "shared_regularity": 8,
    "B7_trace": str(B[7].trace()),
    "D4_trace": str(D4.trace()),
    "B7_charpoly": str(cp7),
    "B7_charpoly_factorization": str(cp7.factor()),
    "D4_charpoly": str(cpD4),
    "D4_charpoly_factorization": str(cpD4.factor()),
    "common_charpoly_factor": str(common),
    "intertwiner_space_dimension": intertwiner_nullity,
    "intertwiner_basis_ranks": intertwiner_basis_ranks,
    "interpretation": (
        "Equal valence alone is not an identification.  The exact common "
        "spectral factor and intertwiner nullity state how much equivariant "
        "linear overlap actually exists."
    ),
}


data["status"] = {
    "proved": [
        "B7 is the distinct q=7 Hecke operator; Q1,Q2 are W-odd generators.",
        "Every tested Bq commutes with W and preserves W parity.",
        "The complex-time response and channel supports are computed exactly.",
        "The Elser-Sloane map is a rank-4 conformal projection with a 4D kernel.",
        "A 3+1 split and smaller nested coordinate projections can be written exactly.",
        "The B7--D4 spectral overlap and full linear intertwiner dimension are exact.",
        "B7 preserves the 8-positive/7-negative B2 spectral-Krein splitting.",
    ],
    "not_proved": [
        "B7 dynamically selects the Elser-Sloane projection.",
        "The positive B2 sector is canonically the E8 root-coordinate space.",
        "The selected fourth R4 coordinate is physical Lorentzian time.",
        "The smaller coordinate projections are generated by gravity.",
        "The finite construction satisfies the continuum Einstein equations.",
    ],
}

data["checks"] = checks
data["all_pass"] = all(c["passed"] for c in checks)
data["source_sha256"] = hashlib.sha256(SRC.read_bytes()).hexdigest()

output_path = OUT / "181_gravity_q7_projection_audit.json"
output_path.write_text(json.dumps(data, indent=2, default=str))

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": data["all_pass"],
    "q2_q7_response_comparison": data["q2_q7_response_comparison"],
    "B7_polynomial_in_B2": data["B7_as_polynomial_in_B2"]["exists_with_degree_at_most_14"],
    "B7_D4_common_factor": str(common),
    "B7_D4_intertwiner_dimension": intertwiner_nullity,
    "output": str(output_path),
}, indent=2, default=str))
