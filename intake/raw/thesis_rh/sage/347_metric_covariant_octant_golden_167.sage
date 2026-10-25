"""Exact metric-covariant octant-to-golden transport at level 167.

Receipts 188 and ``golden_kerr_packing_walk_2026_09_12`` construct the
selected three-dimensional sector

    photon + span{x-y, y-z}

and pull every prime-power Hecke action through it.  The raw receipt-188 map
is equivariant, but it is not normalized for the uniform spherical-octant
metric: its Brandt-side golden Gram is ``2 I_2`` while the octant Gram is the
``A_2`` matrix ``[[2,-1],[-1,2]]``.

This receipt tests the missing normalization exactly.  It uses one fixed
change of golden coordinates

    L = [[1, -1/2], [0, sqrt(3)/2]],
    2 L^T L = A_2,

and the photon scale ``sqrt(6/83)``.  For every prime and prime-power tooth
``n <= 167`` used by the current packing it verifies:

  * the selected golden block is a rational polynomial ``a_n I+b_n M_g``;
  * all selected blocks commute;
  * the same L conjugates every block to an A_2-self-adjoint action;
  * the normalized photon-plus-golden map is an exact isometry from
    ``diag(1,A_2)`` to the reciprocal Eichler metric;
  * that normalized map intertwines every actual Brandt ``T_n`` and sends
    the endpoint to ``diag(1,-1,-1)``.

All equalities are in exact rational or real-algebraic arithmetic.  This is
a finite level-167 algebraic realization.  It does not derive the operators
from Kerr dynamics, construct a cofinal family, or prove the analytic limits
required for RH.
"""

from sage.all import *
from pathlib import Path
import hashlib
import json


SOURCE = Path(__file__).resolve()
if SOURCE.name.endswith(".sage.py"):
    SOURCE = SOURCE.with_suffix("")
OUT = SOURCE.parent / "_out"
OUT.mkdir(exist_ok=True)
CHECKS = []


def check(name, condition):
    passed = bool(condition)
    CHECKS.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


def basis_vector(dimension, index):
    return vector(QQ, [1 if slot == index else 0
                       for slot in range(dimension)])


P = 167
module = BrandtModule(P)
B2 = matrix(QQ, module.hecke_matrix(2))
W = matrix(QQ, module.hecke_matrix(P))
photon = vector(QQ, [1] * B2.nrows())

# ---------------------------------------------------------------------------
# Reconstruct receipt 188's selected map, independently of its saved output.
# ---------------------------------------------------------------------------

cube_vertices = sorted((x, y, z)
                       for x in [-1, 1]
                       for y in [-1, 1]
                       for z in [-1, 1])
cube_index = {vertex: index for index, vertex in enumerate(cube_vertices)}
A = zero_matrix(QQ, 8)
for source, vertex in enumerate(cube_vertices):
    target = cube_index[tuple(-entry for entry in vertex)]
    A[target, source] = 1

x_values = vector(QQ, [vertex[0] for vertex in cube_vertices])
y_values = vector(QQ, [vertex[1] for vertex in cube_vertices])
z_values = vector(QQ, [vertex[2] for vertex in cube_vertices])
xyz_values = vector(QQ, [prod(vertex) for vertex in cube_vertices])
transverse_one = x_values - y_values
transverse_two = y_values - z_values
longitudinal = x_values + y_values + z_values
face_constant = vector(QQ, [1] * 8)

antipodal_pairs = [
    (index, cube_index[tuple(-entry for entry in vertex)])
    for index, vertex in enumerate(cube_vertices)
    if index < cube_index[tuple(-entry for entry in vertex)]
]
even_basis = matrix(QQ, [
    basis_vector(8, left) + basis_vector(8, right)
    for left, right in antipodal_pairs
]).transpose()
even_adapted = matrix(QQ, [
    face_constant,
    even_basis.column(0) - even_basis.column(3),
    even_basis.column(1) - even_basis.column(3),
    even_basis.column(2) - even_basis.column(3),
]).transpose()
domain_basis = block_matrix(QQ, [[
    even_adapted,
    matrix(QQ, [transverse_one, transverse_two,
                longitudinal, xyz_values]).transpose(),
]])

brandt_permutation = []
for column in range(B2.nrows()):
    support_column = [row for row in range(B2.nrows()) if W[row, column] != 0]
    assert len(support_column) == 1 and W[support_column[0], column] == 1
    brandt_permutation.append(support_column[0])
brandt_fixed = [index for index in range(B2.nrows())
                if brandt_permutation[index] == index]
brandt_pairs = [(index, brandt_permutation[index])
                for index in range(B2.nrows())
                if index < brandt_permutation[index]]
brandt_odd = matrix(QQ, [
    basis_vector(B2.nrows(), left) - basis_vector(B2.nrows(), right)
    for left, right in brandt_pairs
]).transpose()

even_targets = matrix(QQ, [
    photon,
    basis_vector(B2.nrows(), brandt_fixed[0]),
    basis_vector(B2.nrows(), brandt_fixed[1]),
    basis_vector(B2.nrows(), brandt_fixed[2]),
]).transpose()
targets = block_matrix(QQ, [[
    even_targets, brandt_odd, zero_matrix(QQ, B2.nrows(), 2)
]])
intertwiner = targets * domain_basis.inverse()

U = matrix(QQ, [face_constant, transverse_one, transverse_two]).transpose()
F = intertwiner * U
Fg = F.matrix_from_columns([1, 2])
endpoint_golden = -identity_matrix(QQ, 2)

check("selected_sector_has_dimension_three", F.rank() == 3)
check("selected_golden_sector_has_dimension_two", Fg.rank() == 2)
check("selected_endpoint_is_photon_plus_negative_golden",
      W * F == F * diagonal_matrix(QQ, [1, -1, -1]))

# ---------------------------------------------------------------------------
# The two exact metrics and their one fixed normalization.
# ---------------------------------------------------------------------------

G15 = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])
A2_gram = matrix(QQ, [[2, -1], [-1, 2]])
octant_gram = block_diagonal_matrix([matrix(QQ, [[1]]), A2_gram])
raw_gram = F.transpose() * G15 * F

check("raw_photon_mass_is_83_over_6", raw_gram[0, 0] == QQ(83) / 6)
check("raw_golden_metric_is_two_identity",
      Fg.transpose() * G15 * Fg == 2 * identity_matrix(QQ, 2))
check("raw_photon_is_orthogonal_to_golden",
      raw_gram.matrix_from_rows_and_columns([0], [1, 2]) == zero_matrix(QQ, 1, 2))

sqrt3 = AA(3).sqrt()
photon_scale = (AA(6) / 83).sqrt()
L = matrix(AA, [[1, -AA(1) / 2], [0, sqrt3 / 2]])
check("one_fixed_L_transports_two_identity_to_A2",
      L.transpose() * (2 * identity_matrix(AA, 2)) * L ==
      A2_gram.change_ring(AA))
check("photon_scale_normalizes_Eichler_mass",
      photon_scale^2 * AA(83) / 6 == 1)

normalized_map = block_matrix(AA, [[
    matrix(AA, B2.nrows(), 1,
           [photon_scale * AA(entry) for entry in photon]),
    Fg.change_ring(AA) * L,
]])
G15_AA = G15.change_ring(AA)
check("normalized_octant_to_Brandt_map_is_isometric",
      normalized_map.transpose() * G15_AA * normalized_map ==
      octant_gram.change_ring(AA))

# ---------------------------------------------------------------------------
# Every actual prime-power Hecke shell through the endpoint.
# ---------------------------------------------------------------------------

primes = list(prime_range(2, P + 1))
support = [n for n in range(2, P + 1) if len(factor(n)) == 1]
check("packing_support_has_52_prime_power_teeth", len(support) == 52)
check("packing_support_contains_every_prime_through_167",
      all(q in support for q in primes))

M_g = Fg.solve_right(B2 * Fg)
check("golden_generator_has_expected_polynomial",
      M_g^2 + M_g - identity_matrix(QQ, 2) == zero_matrix(QQ, 2))

golden_actions = {}
golden_coefficients = {}
normalized_actions = {}
full_actions = {}

for n in support:
    Tn = matrix(QQ, module.hecke_matrix(n))
    Mn = Fg.solve_right(Tn * Fg)
    golden_actions[n] = Mn

    # In the receipt-188 golden basis M_g=[[0,-1],[-1,-1]], so these
    # entries recover the unique rational coefficients in QQ[M_g].
    a_n = Mn[0, 0]
    b_n = -Mn[0, 1]
    golden_coefficients[n] = (a_n, b_n)
    check("T_%03d_golden_action_lies_in_QQ_of_Mg" % n,
          Mn == a_n * identity_matrix(QQ, 2) + b_n * M_g)

    An = L.inverse() * Mn.change_ring(AA) * L
    normalized_actions[n] = An
    check("T_%03d_one_L_action_is_A2_self_adjoint" % n,
          An.transpose() * A2_gram.change_ring(AA) ==
          A2_gram.change_ring(AA) * An)

    photon_eigenvalue = QQ(1) if n == P else sigma(n, 1)
    Kn = block_diagonal_matrix([
        matrix(AA, [[AA(photon_eigenvalue)]]), An
    ])
    full_actions[n] = Kn
    check("T_%03d_normalized_map_intertwines" % n,
          Tn.change_ring(AA) * normalized_map == normalized_map * Kn)
    check("T_%03d_is_self_adjoint_in_octant_metric" % n,
          Kn.transpose() * octant_gram.change_ring(AA) ==
          octant_gram.change_ring(AA) * Kn)

check("all_raw_golden_shell_actions_commute",
      all(golden_actions[m] * golden_actions[n] ==
          golden_actions[n] * golden_actions[m]
          for m in support for n in support))
check("all_normalized_shell_actions_commute",
      all(normalized_actions[m] * normalized_actions[n] ==
          normalized_actions[n] * normalized_actions[m]
          for m in support for n in support))
check("normalized_endpoint_is_geometric_antipode",
      full_actions[P] == diagonal_matrix(AA, [1, -1, -1]))
check("endpoint_is_octant_metric_orthogonal",
      full_actions[P].transpose() * octant_gram.change_ring(AA) * full_actions[P] ==
      octant_gram.change_ring(AA))

payload = {
    "experiment": "347_metric_covariant_octant_golden_167",
    "level_P": P,
    "arithmetic": "exact QQ and AA equalities; no floating tolerances",
    "base_primes_Q_le_P": len(primes),
    "prime_power_teeth_le_P": len(support),
    "support": [int(n) for n in support],
    "raw_selected_metric": [[str(entry) for entry in row]
                            for row in raw_gram.rows()],
    "octant_metric": [[str(entry) for entry in row]
                      for row in octant_gram.rows()],
    "photon_scale": "sqrt(6/83)",
    "golden_change_L": [["1", "-1/2"], ["0", "sqrt(3)/2"]],
    "golden_generator_Mg": [[str(entry) for entry in row]
                            for row in M_g.rows()],
    "golden_QQ_Mg_coefficients": {
        str(n): {"a_identity": str(golden_coefficients[n][0]),
                 "b_Mg": str(golden_coefficients[n][1])}
        for n in support
    },
    "endpoint": [[1, 0, 0], [0, -1, 0], [0, 0, -1]],
    "checks": CHECKS,
    "check_count": len(CHECKS),
    "all_pass": all(item["passed"] for item in CHECKS),
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "inputs": {
        "receipt_188": "04_substrate/sage/188_pentagonal_hexagonal_cubic_sheet_selection.sage",
        "receipt_336": "16_riemann_hypothesis/sage/336_wave_function_across_golden_rungs.sage",
        "packing_receipt": "16_riemann_hypothesis/sage/golden_kerr_packing_walk_2026_09_12.sage",
    },
    "status_boundary": {
        "discharged_at_P_167": (
            "For all 52 prime-power teeth n<=167, one exact normalized map "
            "is simultaneously isometric, intertwining, endpoint-compatible, "
            "and metric-covariant on photon plus golden modes."
        ),
        "not_discharged": (
            "The packing actions are still pullbacks of actual Brandt Hecke "
            "operators rather than a derivation from Kerr dynamics. No cofinal "
            "all-level construction or Polya energy/variance convergence follows."
        ),
    },
}

output = OUT / "347_metric_covariant_octant_golden_167.json"
output.write_text(json.dumps(payload, indent=2,
                             default=lambda value: int(value)) + "\n")
print(json.dumps({
    "checks": payload["check_count"],
    "all_pass": payload["all_pass"],
    "base_primes": payload["base_primes_Q_le_P"],
    "prime_power_teeth": payload["prime_power_teeth_le_P"],
    "metric": payload["octant_metric"],
    "photon_scale": payload["photon_scale"],
    "output": str(output),
}, indent=2, default=lambda value: int(value)))
