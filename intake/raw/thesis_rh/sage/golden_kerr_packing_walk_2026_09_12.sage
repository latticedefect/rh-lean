"""Golden Kerr-packing walk on the selected photon plus transverse sector.

This is the finite level-167 realization of Tom Blackburn's statement that
walking the Hecke shell Q up to the golden endpoint P is the interference
pattern of the packing involution.

Receipt 188 constructs an axis-selected map from the cuboctahedron's eight
triangular-face modes to the level-167 Brandt module.  Its physical image is
the uniform face mode (the photon) plus the two [111]-transverse antipode-odd
modes (the golden sector).  Here we prove, exactly, that this three-dimensional
image is invariant under every Hecke operator needed by the Q <= P wave.  We
therefore pull every T_n back to a 3 x 3 operator K_n on the selected packing
modes.  At n=P the pullback is diag(1,-1,-1), the geometric antipode.

The coherent wave is summed before squaring.  Its endpoint interference is
minus its complete norm, its Born square is endpoint-even, and its photon load
is the same norm.  The off-diagonal Gram entries certify that the result is a
genuine cross-Q interference pattern rather than an incoherent diagonal sum.

This is a finite theorem/computation at P=167.  It does not construct the
cofinal family of golden levels or prove the Pólya energy/variance limits.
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
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name, flush=True)
    assert passed, name


def basis_vector(dimension, index):
    return vector(QQ, [1 if slot == index else 0
                       for slot in range(dimension)])


P = 167
module = BrandtModule(P)
B2 = matrix(QQ, module.hecke_matrix(2))
W = matrix(QQ, module.hecke_matrix(P))
I15 = identity_matrix(QQ, 15)
photon = vector(QQ, [1] * 15)

# The eight triangular-face normals and their antipode.
cube_vertices = sorted((x, y, z)
                       for x in [-1, 1] for y in [-1, 1] for z in [-1, 1])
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

# The actual W-odd golden sector at level 167.
brandt_permutation = []
for column in range(15):
    support = [row for row in range(15) if W[row, column] != 0]
    assert len(support) == 1 and W[support[0], column] == 1
    brandt_permutation.append(support[0])
brandt_fixed = [index for index in range(15)
                if brandt_permutation[index] == index]
brandt_pairs = [(index, brandt_permutation[index])
                for index in range(15)
                if index < brandt_permutation[index]]
brandt_odd = matrix(QQ, [
    basis_vector(15, left) - basis_vector(15, right)
    for left, right in brandt_pairs
]).transpose()

even_targets = matrix(QQ, [
    photon,
    basis_vector(15, brandt_fixed[0]),
    basis_vector(15, brandt_fixed[1]),
    basis_vector(15, brandt_fixed[2]),
]).transpose()
targets = block_matrix(QQ, [[
    even_targets, brandt_odd, zero_matrix(QQ, 15, 2)
]])
intertwiner = targets * domain_basis.inverse()

# U is the selected packing sector: one even photon plus two odd transverse
# modes.  F is its exact image in the Brandt cells.
U = matrix(QQ, [face_constant, transverse_one, transverse_two]).transpose()
F = intertwiner * U
endpoint = diagonal_matrix(QQ, [1, -1, -1])
check("selected_packing_modes_are_independent", U.rank() == 3)
check("selected_Brandt_image_is_independent", F.rank() == 3)
check("geometric_antipode_on_selected_modes", A * U == U * endpoint)
check("Brandt_endpoint_on_selected_modes", W * F == F * endpoint)
check("endpoint_is_involution", endpoint^2 == identity_matrix(QQ, 3))
check("photon_plus_golden_image",
      F.column(0) == photon and
      (F.matrix_from_columns([1, 2])).column_space() == brandt_odd.column_space())
check("golden_B2_polynomial_on_transverse_sector",
      (B2^2 + B2 - I15) * F.matrix_from_columns([1, 2]) ==
      zero_matrix(QQ, 15, 2))

primes = list(prime_range(2, P + 1))
prime_powers = [n for n in range(2, P + 1) if len(factor(n)) == 1]
support = sorted(set(prime_powers + [P]))

induced = {}
for n in support:
    Tn = matrix(QQ, module.hecke_matrix(n))
    Kn = F.solve_right(Tn * F)
    induced[n] = Kn
    check("T_%03d_preserves_selected_packing_sector" % n, Tn * F == F * Kn)

check("all_prime_shells_are_present", all(q in induced for q in primes))
check("terminal_shell_is_geometric_antipode", induced[P] == endpoint)
check("K2_is_photon_plus_golden_block",
      induced[2] == block_diagonal_matrix([matrix(QQ, [[3]]),
                                           matrix(QQ, [[0, -1], [-1, -1]])]))
check("endpoint_commutes_with_every_packing_shell",
      all(endpoint * induced[n] == induced[n] * endpoint for n in support))
check("all_selected_packing_shells_commute",
      all(induced[m] * induced[n] == induced[n] * induced[m]
          for m in support for n in support))

# The good-prime Frobenius recursion survives the pullback, including every
# prime power in the finite wave.  The ramified P endpoint is degree one and is
# deliberately excluded from this quadratic recurrence.
recurrence_ok = True
for q in primes:
    if q == P:
        continue
    d = 2
    while q^d <= P:
        recurrence_ok = recurrence_ok and (
            induced[q^d] == induced[q] * induced[q^(d-1)] -
            q * (identity_matrix(QQ, 3) if d == 2 else induced[q^(d-2)])
        )
        d += 1
check("all_good_prime_power_recursions_on_packing_sector", recurrence_ok)

# Pull back the actual Eichler metric.  Every selected K_n is self-adjoint in
# this one Q-independent positive metric.
G15 = diagonal_matrix(QQ, [1 / QQ(w) for w in module.monodromy_weights()])
G3 = F.transpose() * G15 * F
check("selected_packing_metric_positive_definite", G3.is_positive_definite())
check("all_packing_shells_self_adjoint_in_one_metric",
      all(Kn.transpose() * G3 == G3 * Kn for Kn in induced.values()))
check("endpoint_is_metric_orthogonal", endpoint.transpose() * G3 * endpoint == G3)

# A rational coherent walk through all prime-power teeth.  The particular 1/n
# coefficients only make the receipt reproducible; the identities below hold
# for arbitrary coefficients because every tooth is endpoint-odd.
seed = vector(QQ, [0, 1, 0])
tooth = {n: induced[n] * seed for n in support}
check("seed_is_endpoint_odd", endpoint * seed == -seed)
check("every_Q_tooth_is_endpoint_odd",
      all(endpoint * tooth[n] == -tooth[n] for n in support))

coeff = {n: QQ(1) / n for n in support}
wave3 = sum((coeff[n] * tooth[n] for n in support), zero_vector(QQ, 3))
wave15 = F * wave3
norm = (wave3 * G3 * wave3)
endpoint_interference = wave3 * G3 * endpoint * wave3
rho15 = vector(QQ, [entry^2 for entry in wave15])
photon_load = photon * G15 * rho15

check("complete_wave_is_endpoint_odd", endpoint * wave3 == -wave3)
check("endpoint_interference_is_negative_complete_norm",
      endpoint_interference == -norm)
check("Born_square_is_endpoint_even", W * rho15 == rho15)
check("Born_photon_load_is_complete_norm", photon_load == norm)
check("golden_one_eighth_is_endpoint_interference",
      QQ(1) / 8 * photon_load == -QQ(1) / 8 * endpoint_interference)

# Expand the norm to expose the cross-Q interference.  It is not a diagonal
# sum: many off-diagonal tooth pairings are nonzero.
diagonal = sum(coeff[n]^2 * (tooth[n] * G3 * tooth[n]) for n in support)
cross = 2 * sum(coeff[m] * coeff[n] * (tooth[m] * G3 * tooth[n])
                for i, m in enumerate(support) for n in support[i + 1:])
off_diagonal_nonzero = sum(
    tooth[m] * G3 * tooth[n] != 0
    for i, m in enumerate(support) for n in support[i + 1:]
)
check("complete_norm_is_diagonal_plus_cross_interference",
      norm == diagonal + cross)
check("cross_Q_interference_is_genuinely_present", off_diagonal_nonzero > 0)

# Walking Q through the base primes gives a sequence of cumulative coherent
# interference values, all in the same endpoint-odd packing sector.
cumulative = zero_vector(QQ, 3)
walk = []
for q in primes:
    cumulative += QQ(1) / q * tooth[q]
    cumulative_norm = cumulative * G3 * cumulative
    incoherent = sum(QQ(1) / r^2 * (tooth[r] * G3 * tooth[r])
                     for r in primes if r <= q)
    walk.append({
        "Q": int(q),
        "norm": str(cumulative_norm),
        "cross_interference": str(cumulative_norm - incoherent),
    })
    check("cumulative_walk_through_Q_%03d_is_endpoint_odd" % q,
          endpoint * cumulative == -cumulative)

payload = {
    "experiment": "golden_kerr_packing_walk_2026_09_12",
    "level_P": P,
    "base_primes_Q_le_P": len(primes),
    "prime_power_teeth_le_P": len(prime_powers),
    "selected_packing_dimension": 3,
    "selected_sector": ["uniform photon", "x-y", "y-z"],
    "endpoint_matrix": [[int(x) for x in row] for row in endpoint.rows()],
    "pulled_back_metric": [[str(x) for x in row] for row in G3.rows()],
    "induced_K2": [[str(x) for x in row] for row in induced[2].rows()],
    "support": [int(n) for n in support],
    "induced_operators": {
        str(n): [[str(x) for x in row] for row in induced[n].rows()]
        for n in support
    },
    "off_diagonal_nonzero_pairings": int(off_diagonal_nonzero),
    "off_diagonal_pairings_total": len(support) * (len(support) - 1) // 2,
    "coherent_norm": str(norm),
    "diagonal_part": str(diagonal),
    "cross_interference": str(cross),
    "walk": walk,
    "checks": checks,
    "check_count": len(checks),
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
    "inputs": {
        "receipt_188": "04_substrate/sage/188_pentagonal_hexagonal_cubic_sheet_selection.sage",
        "receipt_336": "16_riemann_hypothesis/sage/336_wave_function_across_golden_rungs.sage",
    },
    "status_boundary": {
        "exact": (
            "At P=167 the selected photon plus two transverse packing modes are "
            "invariant under every T_Q and T_(Q^e) through P; the endpoint is "
            "diag(1,-1,-1); the complete endpoint interference, Born parity, "
            "photon-load identity, and cross-Q expansion are exact."
        ),
        "open": (
            "A cofinal realization at every golden P, the physical Kerr rate and "
            "coupling, and the normalized window limits identifying this finite "
            "norm and energy with Pólya variance and energy."
        ),
    },
}

output = OUT / "golden_kerr_packing_walk_2026_09_12.json"
output.write_text(json.dumps(payload, indent=2,
                             default=lambda value: int(value)) + "\n")
print(json.dumps({
    "checks": payload["check_count"],
    "all_pass": payload["all_pass"],
    "base_primes": payload["base_primes_Q_le_P"],
    "prime_power_teeth": payload["prime_power_teeth_le_P"],
    "off_diagonal_nonzero": payload["off_diagonal_nonzero_pairings"],
    "off_diagonal_total": payload["off_diagonal_pairings_total"],
    "output": str(output),
}, indent=2, default=lambda value: int(value)))
