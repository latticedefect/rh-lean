"""Receipt 182: exact obstruction to a static Brandt -> E8 -> H4 intertwiner.

This receipt tests the missing map identified in receipt 181.

THEOREM-GRADE FINITE CONTENT
----------------------------
1. Over Q, B2 and B7 have irreducible degree pattern 1+2+12.
2. Over Q(phi), the golden quadratic splits but the wild factor does not:
   the irreducible degree pattern is 1+1+1+12.
3. Since the minimal and characteristic polynomials agree and are squarefree,
   the only invariant-subspace dimensions over Q(phi) are
       0,1,2,3,12,13,14,15.
   In particular there is no invariant subspace or quotient of dimension 8
   or 4.  The real positive 8D Krein sector is not defined over Q(phi).
4. The existing greedy 15x16 partition of the 240 E8 roots has exactly uniform
   inter-block adjacency 64(J-I), not the Brandt operator.
5. The natural rank-2 PSD stress made from the two q=7 cubic output channels
   has unit trace, but its diagonal does not satisfy an affine local scalar
   Einstein relation with the q=7 Ollivier curvature.

This rules out a STATIC LINEAR HECKE-EQUIVARIANT projection.  It does not rule
out a nonlinear, flow-dependent, symmetry-breaking, or coarse-grained map.
"""

from sage.all import *
from pathlib import Path
from itertools import product as cartesian_product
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


def subset_sums(values):
    result = set()
    for choices in cartesian_product([0, 1], repeat=len(values)):
        result.add(sum(c * v for c, v in zip(choices, values)))
    return sorted(result)


def basis_vector(index, n=15, ring=QQ):
    return vector(ring, [1 if j == index else 0 for j in range(n)])


def simple_graph(adjacency):
    n = adjacency.nrows()
    edges = [(i, j) for i in range(n) for j in range(i + 1, n)
             if adjacency[i, j] != 0 or adjacency[j, i] != 0]
    return Graph([list(range(n)), edges], format="vertices_and_edges"), edges


def exact_curvature(adjacency, degree):
    """Exact non-lazy Ollivier curvature in the thesis convention."""
    n = adjacency.nrows()
    graph, edges = simple_graph(adjacency)
    transition = adjacency / degree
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


def pearson_exact_to_float(left, right):
    x = vector(RDF, [float(v) for v in left])
    y = vector(RDF, [float(v) for v in right])
    xc = x - (sum(x) / len(x)) * vector(RDF, [1] * len(x))
    yc = y - (sum(y) / len(y)) * vector(RDF, [1] * len(y))
    return float(xc.dot_product(yc) /
                 sqrt(xc.dot_product(xc) * yc.dot_product(yc)))


# ---------------------------------------------------------------------------
# 1. Exact field-of-definition obstruction
# ---------------------------------------------------------------------------

module = BrandtModule(167)
B2 = matrix(QQ, module.hecke_matrix(2))
B7 = matrix(QQ, module.hecke_matrix(7))
W = matrix(QQ, module.hecke_matrix(167))
G = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])
n = B2.nrows()
I15 = identity_matrix(QQ, n)
one = vector(QQ, [1] * n)

t = polygen(QQ, "t")
f2 = B2.charpoly("t")
f7 = B7.charpoly("t")

check("B2_minpoly_equals_charpoly", B2.minpoly("t") == f2)
check("B7_minpoly_equals_charpoly", B7.minpoly("t") == f7)
check("B2_charpoly_is_squarefree", f2.gcd(f2.derivative()) == 1)
check("B7_charpoly_is_squarefree", f7.gcd(f7.derivative()) == 1)

degrees_B2_Q = sorted([factor.degree() for factor, multiplicity in f2.factor()
                       for _ in range(multiplicity)])
degrees_B7_Q = sorted([factor.degree() for factor, multiplicity in f7.factor()
                       for _ in range(multiplicity)])
check("B2_irreducible_degrees_over_Q_are_1_2_12",
      degrees_B2_Q == [1, 2, 12])
check("B7_irreducible_degrees_over_Q_are_1_2_12",
      degrees_B7_Q == [1, 2, 12])

wild_B2 = [factor for factor, multiplicity in f2.factor()
           if factor.degree() == 12][0]
wild_B2_roots = wild_B2.roots(AA)
wild_B2_positive = sum(multiplicity for root, multiplicity in wild_B2_roots
                       if root > 0)
wild_B2_negative = sum(multiplicity for root, multiplicity in wild_B2_roots
                       if root < 0)
check("B2_wild_degree_12_factor_has_6_positive_6_negative_roots",
      (wild_B2_positive, wild_B2_negative) == (6, 6))

x = polygen(QQ, "x")
Golden = NumberField(x ** 2 - x - 1, "phi")
phi = Golden.gen()
f2K = f2.change_ring(Golden)
f7K = f7.change_ring(Golden)
degrees_B2_K = sorted([factor.degree() for factor, multiplicity in f2K.factor()
                       for _ in range(multiplicity)])
degrees_B7_K = sorted([factor.degree() for factor, multiplicity in f7K.factor()
                       for _ in range(multiplicity)])
check("B2_irreducible_degrees_over_golden_field_are_1_1_1_12",
      degrees_B2_K == [1, 1, 1, 12])
check("B7_irreducible_degrees_over_golden_field_are_1_1_1_12",
      degrees_B7_K == [1, 1, 1, 12])

possible_Q = subset_sums(degrees_B2_Q)
possible_K = subset_sums(degrees_B2_K)
check("possible_Q_invariant_dimensions_exact",
      possible_Q == [0, 1, 2, 3, 12, 13, 14, 15])
check("possible_golden_invariant_dimensions_exact",
      possible_K == [0, 1, 2, 3, 12, 13, 14, 15])
check("no_invariant_8D_subspace_over_golden_field", 8 not in possible_K)
check("no_invariant_4D_subspace_over_golden_field", 4 not in possible_K)
check("no_rank_8_equivariant_quotient_over_golden_field",
      (n - 8) not in possible_K)
check("no_rank_4_equivariant_quotient_over_golden_field",
      (n - 4) not in possible_K)

Krein = G * B2
signature_index = QuadraticForm(QQ, Krein).signature()
nplus = (Krein.rank() + signature_index) // 2
nminus = (Krein.rank() - signature_index) // 2
check("real_Krein_inertia_is_8_7", (nplus, nminus) == (8, 7))
check("B7_commutes_with_B2", B7 * B2 == B2 * B7)

data["field_of_definition"] = {
    "B2_factorization_over_Q": str(f2.factor()),
    "B7_factorization_over_Q": str(f7.factor()),
    "B2_factorization_over_Qphi": str(f2K.factor()),
    "B7_factorization_over_Qphi": str(f7K.factor()),
    "irreducible_degrees_over_Q": degrees_B2_Q,
    "irreducible_degrees_over_Qphi": degrees_B2_K,
    "possible_invariant_dimensions": possible_K,
    "real_Krein_signature": [nplus, nminus],
    "wild_B2_root_signs": [wild_B2_positive, wild_B2_negative],
    "conclusion": (
        "The real positive 8D sector exists and is B7-invariant, but is not a "
        "Q(phi)-rational submodule.  No rank-8 or rank-4 static linear "
        "Hecke-equivariant projection or quotient exists over Q(phi)."
    ),
}


# ---------------------------------------------------------------------------
# 2. Audit the claim that the Elser-Sloane entries are the Brandt spectrum
# ---------------------------------------------------------------------------

R_ES = matrix(Golden, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi ** 2, 1 / phi],
])
entries = sorted(set(R_ES.list()))
entry_eigenvalue_status = {
    str(entry): bool(f2K(entry) == 0) for entry in entries
}
entry_up_to_sign_status = {
    str(entry): bool(f2K(entry) == 0 or f2K(-entry) == 0)
    for entry in entries
}
actual_entry_eigenvalues = [entry for entry in entries if f2K(entry) == 0]
actual_entry_eigenvalues_up_to_sign = [
    entry for entry in entries if f2K(entry) == 0 or f2K(-entry) == 0
]
check("only_one_ES_entry_is_literal_B2_eigenvalue",
      actual_entry_eigenvalues == [phi - 1])
check("only_two_ES_entries_match_B2_eigenvalues_up_to_sign",
      actual_entry_eigenvalues_up_to_sign == [phi - 1, phi])

data["Elser_Sloane_entry_audit"] = {
    "distinct_entries": [str(v) for v in entries],
    "literal_B2_eigenvalue": entry_eigenvalue_status,
    "B2_eigenvalue_up_to_sign": entry_up_to_sign_status,
    "conclusion": (
        "The entry set contains 1/phi literally and phi as the negative of "
        "the -phi eigenvalue.  The other entries are units, zero, or derived "
        "golden powers; entry coincidence does not construct an intertwiner."
    ),
}


# ---------------------------------------------------------------------------
# 3. Recheck the existing 15 x 16 E8-root partition with the current B2
# ---------------------------------------------------------------------------

roots = []
for i in range(8):
    for j in range(i + 1, 8):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0] * 8
                v[i], v[j] = si, sj
                roots.append(vector(QQ, v))
for signs in cartesian_product([1, -1], repeat=8):
    if sum(1 for sign in signs if sign == -1) % 2 == 0:
        roots.append(vector(QQ, [QQ(sign) / 2 for sign in signs]))

check("E8_root_count_is_240", len(roots) == 240)
adj = {i: set() for i in range(240)}
for i in range(240):
    for j in range(i + 1, 240):
        if roots[i].dot_product(roots[j]) == 1:
            adj[i].add(j)
            adj[j].add(i)
check("E8_root_graph_is_56_regular",
      set(len(adj[i]) for i in range(240)) == {56})

classes = [[] for _ in range(15)]
placed_flags = []
for vertex in range(240):
    placed = False
    for cell in range(15):
        if len(classes[cell]) < 16 and all(
                neighbor not in adj[vertex] for neighbor in classes[cell]):
            classes[cell].append(vertex)
            placed = True
            break
    placed_flags.append(placed)
    assert placed, "greedy E8 placement failed at root %d" % vertex

check("all_240_greedy_E8_roots_are_placed", all(placed_flags))
check("E8_partition_has_15_classes_of_16",
      len(classes) == 15 and all(len(cell) == 16 for cell in classes))
check("E8_partition_classes_are_independent",
      all(all(right not in adj[left]
              for position, left in enumerate(cell)
              for right in cell[position + 1:])
          for cell in classes))

root_class = [None] * 240
for cell, members in enumerate(classes):
    for vertex in members:
        root_class[vertex] = cell

M_E8 = zero_matrix(ZZ, 15)
for vertex in range(240):
    for neighbor in adj[vertex]:
        if vertex < neighbor:
            left, right = root_class[vertex], root_class[neighbor]
            M_E8[left, right] += 1
            M_E8[right, left] += 1

J15 = matrix(ZZ, 15, 15, lambda i, j: 1)
off_diagonal_values = sorted(set(
    M_E8[i, j] for i in range(15) for j in range(15) if i != j))
print("Exact E8 inter-block off-diagonal values:", off_diagonal_values)
check("E8_interblock_adjacency_is_exactly_64_times_J_minus_I",
      M_E8 == 64 * (J15 - identity_matrix(ZZ, 15)))
check("E8_interblock_row_sums_are_uniform",
      set(sum(M_E8[i, j] for j in range(15)) for i in range(15)) == {896})
check("uniform_E8_interblock_matrix_is_not_B2",
      M_E8.change_ring(QQ) != B2)
check("current_B2_is_full_15_dimensional", B2.nrows() == 15)
check("current_B2_has_row_sum_3", B2 * one == 3 * one)

data["E8_partition_audit"] = {
    "class_sizes": [len(cell) for cell in classes],
    "interblock_matrix": [[int(v) for v in row] for row in M_E8.rows()],
    "off_diagonal_values": [int(v) for v in off_diagonal_values],
    "interblock_row_sum": int(sum(M_E8[0, j] for j in range(15))),
    "interblock_spectrum": {
        "896": 1,
        "-64": 14,
    },
    "conclusion": (
        "The displayed E8 partition exists and its exact inter-block coupling "
        "is 64*(J-I).  Rechecking against the current full 15D B2 confirms "
        "that this uniform coupling is not the Brandt operator."
    ),
}


# ---------------------------------------------------------------------------
# 4. Natural q=7 output stress versus the local scalar field equation
# ---------------------------------------------------------------------------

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

check("q7_channel_stress_is_rank_2", T_channel.rank() == 2)
check("q7_channel_stress_has_unit_trace", T_channel.trace() == 1)
check("q7_channel_stress_is_W_even",
      W * T_channel * W.transpose() == T_channel)
check("q7_channel_density_is_nonnegative",
      all(value >= 0 for value in T_diag))

edges7, curvature7 = exact_curvature(B7, 8)
R7 = vector(QQ, [
    sum(curvature7[min(i, j), max(i, j)]
        for j in range(n) if j != i and
        (B7[i, j] != 0 or B7[j, i] != 0))
    for i in range(n)
])
R7mean = sum(R7) / n
Einstein7 = R7 - (R7mean / 2) * one

affine_rank = matrix(QQ, [one, T_diag, Einstein7]).transpose().rank()
check("q7_channel_density_does_not_satisfy_affine_local_field_equation",
      affine_rank == 3)

mean_edge_curvature7 = sum(curvature7[i, j] for i, j in edges7) / len(edges7)
check("q7_mean_edge_curvature_is_one_sixth",
      mean_edge_curvature7 == QQ(1) / 6)

correlation = pearson_exact_to_float(Einstein7, T_diag)
edge_source = vector(QQ, [T_channel[i, j] for i, j in edges7])
edge_curvature = vector(QQ, [curvature7[i, j] for i, j in edges7])
edge_affine_rank = matrix(QQ, [
    vector(QQ, [1] * len(edges7)), edge_source, edge_curvature
]).transpose().rank()
edge_source_nonzero = sum(1 for value in edge_source if value != 0)
edge_correlation = pearson_exact_to_float(edge_curvature, edge_source)
data["q7_channel_stress_field_equation_test"] = {
    "channel_1": [str(v) for v in c1],
    "channel_2": [str(v) for v in c2],
    "stress_definition": "T_channel = C*C^T with C=[c1 c2]",
    "rank": T_channel.rank(),
    "trace": str(T_channel.trace()),
    "diagonal_density": [str(v) for v in T_diag],
    "mean_edge_curvature": str(mean_edge_curvature7),
    "vertex_Ricci_scalar": [str(v) for v in R7],
    "Einstein_scalar": [str(v) for v in Einstein7],
    "rank_of_columns_1_T_G": affine_rank,
    "Pearson_G_vs_T": correlation,
    "edge_source_nonzero_count": edge_source_nonzero,
    "edge_count": len(edges7),
    "edge_affine_rank_1_T_kappa": edge_affine_rank,
    "Pearson_kappa_vs_edge_source": edge_correlation,
    "conclusion": (
        "The channel stress is an exact normalized PSD rank-2 object, but its "
        "diagonal is not affinely proportional to the q=7 local Einstein "
        "scalar.  A tensor/coarse-grained source map remains to be defined."
    ),
}


data["logical_conclusion"] = {
    "ruled_out": [
        "A Q(phi)-linear B2- or B7-invariant 8D E8 carrier inside V15.",
        "A rank-8 or rank-4 Q(phi)-linear Hecke-equivariant quotient of V15.",
        "The existing 15x16 E8-root partition as an already-proved Brandt intertwiner.",
        "The literal claim that all Elser-Sloane entries are B2 eigenvalues.",
        "A local affine scalar Einstein equation sourced by the natural q=7 channel diagonal.",
    ],
    "still_open": [
        "A nonlinear or flow-dependent Brandt-to-E8 map.",
        "A symmetry-breaking projection after Ricci surgery.",
        "A coarse-grained tensor source built from off-diagonal channel transport.",
        "A correspondence of observables that is not a linear Hecke intertwiner.",
    ],
    "physical_reading": (
        "If gravity is dimensional compression in this framework, it cannot be "
        "a static symmetry-preserving projection of the undeformed Hecke "
        "operator.  The reduction must occur through the changing Ricci-flow "
        "geometry, symmetry breaking, or a nonlinear coarse-graining."
    ),
}

data["checks"] = checks
data["all_pass"] = all(item["passed"] for item in checks)
data["source_sha256"] = hashlib.sha256(SRC.read_bytes()).hexdigest()

output_path = OUT / "182_e8_bridge_and_field_equation_obstruction.json"
output_path.write_text(json.dumps(data, indent=2, default=str))

print("=" * 78)
print(json.dumps({
    "checks": len(checks),
    "all_pass": data["all_pass"],
    "possible_invariant_dimensions_over_Qphi": possible_K,
    "Krein_signature": [nplus, nminus],
    "E8_interblock_off_diagonal_values": [int(v) for v in off_diagonal_values],
    "q7_channel_stress_rank_trace": [
        T_channel.rank(), str(T_channel.trace())],
    "q7_G_vs_T_Pearson": correlation,
    "q7_kappa_vs_edge_source_Pearson": edge_correlation,
    "output": str(output_path),
}, indent=2, default=str))
