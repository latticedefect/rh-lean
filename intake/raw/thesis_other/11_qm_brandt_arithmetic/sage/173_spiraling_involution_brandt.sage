# 173_spiraling_involution_brandt.sage  (2026-09-08)
#
# Exact finite construction prompted by the OpenAI Navier-Stokes comparison.
#
# Scope:
#   * reconstruct B_2(167) and the level-prime Atkin-Lehner involution W;
#   * locate the two nontrivial W-swaps;
#   * build a local self-adjoint chirality Q with W Q W = -Q;
#   * verify that J_phi = exp(i phi Q) W exp(-i phi Q) is an involution;
#   * separate static isospectral phase dressing from the dynamic chiral mass;
#   * find the exact full-system resonance omega^2 = 165/29;
#   * compare the phase-averaged covariance for one common phase with the
#     covariance for two independent phases.
#
# This is exact finite linear algebra. It is not a continuum limit, a
# Navier-Stokes discretization, or a derivation of a physical stress tensor.

from sage.all import *
import json
import os

OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(OUT, exist_ok=True)

module = BrandtModule(167)
B = matrix(QQ, module.hecke_matrix(2))
W = matrix(QQ, module.hecke_matrix(167))
n = B.nrows()
I = identity_matrix(QQ, n)
weights = list(module.monodromy_weights())
G = diagonal_matrix(QQ, [1 / QQ(weight) for weight in weights])

assert n == 15
assert W^2 == I
assert W * B == B * W
assert W.transpose() * G * W == G
assert G * B == B.transpose() * G


def basis_vector(index):
    return vector(QQ, [1 if slot == index else 0 for slot in range(n)])


def positive_adjoint(operator):
    return G.inverse() * operator.transpose() * G


def covariance_from_exponents(exponents):
    """Phase average of v v* for v_i = exp(i exponent_i . phi)/2.

    The average over the independent phase torus is 1/4 precisely when the
    exponent vectors agree and zero otherwise.
    """
    result = zero_matrix(QQ, n)
    for left, left_exponent in exponents.items():
        for right, right_exponent in exponents.items():
            if left_exponent == right_exponent:
                result[left, right] = QQ(1) / 4
    return result


# W is a permutation matrix. Derive rather than assume its fixed points/swaps.
permutation = []
for column in range(n):
    support = [row for row in range(n) if W[row, column] != 0]
    assert len(support) == 1 and W[support[0], column] == 1
    permutation.append(support[0])

fixed = [index for index in range(n) if permutation[index] == index]
pairs = [(index, permutation[index])
         for index in range(n) if index < permutation[index]]
active = sorted([index for pair in pairs for index in pair])

assert fixed == [0, 1, 2, 3, 5, 9, 10, 11, 12, 13, 14]
assert pairs == [(4, 6), (7, 8)]
assert active == [4, 6, 7, 8]
assert W.trace() == 11

# Each Q_pair is diagonal, with opposite signs on a W-swapped pair.
Q_parts = []
for left, right in pairs:
    diagonal = [0] * n
    diagonal[left] = 1
    diagonal[right] = -1
    Q_parts.append(diagonal_matrix(QQ, diagonal))

Q1, Q2 = Q_parts
Q = Q1 + Q2
P = Q^2

assert W * Q1 * W == -Q1
assert W * Q2 * W == -Q2
assert W * Q * W == -Q
assert positive_adjoint(Q) == Q
assert Q1 * Q2 == 0 and Q2 * Q1 == 0
assert P^2 == P and P.rank() == 4
assert Q^3 == Q

# The induced graph on the four active cells is a connected bipartite path.
# Its bipartite coloring selects the relative sign between Q1 and Q2; only
# the overall reversal Q -> -Q remains free.
x = polygen(QQ, "x")
active_edges = sorted([
    (left, right)
    for position, left in enumerate(active)
    for right in active[position + 1:]
    if B[left, right] != 0 or B[right, left] != 0
])
active_graph = Graph([active, active_edges])
assert active_edges == [(4, 8), (6, 7), (7, 8)]
assert active_graph.is_connected() and active_graph.is_bipartite()
assert active_graph.degree_sequence() == [2, 2, 1, 1]

internal_B = P * B * P
assert P * (B * Q + Q * B) * P == 0
active_B = B.matrix_from_rows_and_columns(active, active)
assert active_B.charpoly() == x^4 - 3 * x^2 + 1

valid_colorings = []
for sign1 in [-1, 1]:
    for sign2 in [-1, 1]:
        candidate = sign1 * Q1 + sign2 * Q2
        if P * (B * candidate + candidate * B) * P == 0:
            valid_colorings.append(candidate)
assert len(valid_colorings) == 2
assert Q in valid_colorings and -Q in valid_colorings

# Phase-dressing B by exp(i phi Q) gives a Peierls phase
# z^(q_i-q_j) on the i,j hopping. The actual graph has three internal
# active edges at doubled phase rate and six active-to-fixed exits at
# the single phase rate.
q_diagonal = list(Q.diagonal())
graph_edges = sorted([
    (left, right)
    for left in range(n)
    for right in range(left + 1, n)
    if B[left, right] != 0 or B[right, left] != 0
])
charged_edges = [
    (left, right, abs(q_diagonal[left] - q_diagonal[right]))
    for left, right in graph_edges
    if q_diagonal[left] != q_diagonal[right]
]
single_rate_edges = [
    (left, right) for left, right, charge in charged_edges if charge == 1]
double_rate_edges = [
    (left, right) for left, right, charge in charged_edges if charge == 2]
assert single_rate_edges == [
    (3, 4), (3, 6), (4, 5), (5, 6), (7, 13), (8, 13)]
assert double_rate_edges == active_edges
assert len(single_rate_edges) == 6
assert len(double_rate_edges) == 3

# In each swapped plane, the winding involution has the exact Laurent block
# [[0,z^2],[z^-2,0]].
Lz = LaurentPolynomialRing(QQ, "z")
z = Lz.gen()
J_pair = matrix(Lz, [[0, z^2], [z^(-2), 0]])
assert J_pair^2 == identity_matrix(Lz, 2)
phase_rotation = diagonal_matrix(Lz, [z^charge for charge in q_diagonal])
phase_dressed_B = phase_rotation * B * phase_rotation.inverse()
assert phase_dressed_B.charpoly() == B.change_ring(Lz).charpoly()
for row, column in graph_edges:
    if B[row, column] != 0:
        assert (phase_dressed_B[row, column]
                == z^(q_diagonal[row] - q_diagonal[column]) * B[row, column])
    if B[column, row] != 0:
        assert (phase_dressed_B[column, row]
                == z^(q_diagonal[column] - q_diagonal[row]) * B[column, row])

# The W-odd basis is exactly the two-dimensional golden sector.
odd_basis = matrix(QQ, [basis_vector(left) - basis_vector(right)
                         for left, right in pairs]).transpose()
local_even_basis = matrix(QQ, [basis_vector(left) + basis_vector(right)
                                for left, right in pairs]).transpose()

assert W * odd_basis == -odd_basis
assert W * local_even_basis == local_even_basis
assert odd_basis.rank() == local_even_basis.rank() == 2
assert Q * odd_basis == local_even_basis
assert Q * local_even_basis == odd_basis

B_odd = odd_basis.solve_right(B * odd_basis)
assert B_odd == matrix(QQ, [[0, -1], [-1, -1]])
assert B_odd.charpoly() == x^2 + x - 1

local_even_B = local_even_basis.solve_right(internal_B * local_even_basis)
assert local_even_B == matrix(QQ, [[0, 1], [1, 1]])
assert local_even_B.charpoly() == x^2 - x - 1

# The Perron/photon vector couples through Q directly and only to the golden
# W-odd sector.  Its linear shift vanishes; ordinary self-adjoint
# perturbation theory gives the exact quadratic coefficient -60/913.
photon = vector(QQ, [1] * n)
assert B * photon == 3 * photon
photon_flip = Q * photon
assert photon_flip == odd_basis * vector(QQ, [1, 1])
assert photon * G * photon_flip == 0
H_odd = 3 * identity_matrix(QQ, 2) - B_odd
golden_response_coordinates = H_odd.solve_right(vector(QQ, [1, 1]))
assert golden_response_coordinates == vector(QQ, [QQ(3)/11, QQ(2)/11])
photon_norm = photon * G * photon
photon_quadratic_numerator = (
    photon_flip * G * (odd_basis * golden_response_coordinates)
)
photon_quadratic_shift = -photon_quadratic_numerator / photon_norm
assert photon_norm == QQ(83)/6
assert photon_quadratic_numerator == QQ(10)/11
assert photon_quadratic_shift == -QQ(60)/913

# On the active P4, a constant connection/flip rate is an exact chiral mass.
# Since A = PBP anticommutes with Q and Q^2 = P, the centered generator
# D_omega = A + omega Q obeys D_omega^2 = A^2 + omega^2 P.  Its gap grows
# with |omega|, although its matrix dimension remains four.
Romega = PolynomialRing(QQ, "omega")
omega = Romega.gen()
active_A_omega = active_B.change_ring(Romega)
active_Q_omega = Q.matrix_from_rows_and_columns(active, active).change_ring(Romega)
D_omega = active_A_omega + omega * active_Q_omega
assert D_omega^2 == active_A_omega^2 + omega^2 * identity_matrix(Romega, 4)
E = D_omega.charpoly().parent().gen()
massive_charpoly = (
    E^4 - (2 * omega^2 + 3) * E^2 + omega^4 + 3 * omega^2 + 1
)
assert D_omega.charpoly() == massive_charpoly

# Reconnect the active path to the eleven fixed cells.  The local monotone
# mass-gap statement does not extend globally: the photon-zero Hamiltonian
# H = 3I-B develops a second exact zero at omega^2 = 165/29.
full_H_omega = (
    3 * identity_matrix(Romega, n)
    - B.change_ring(Romega)
    - omega * Q.change_ring(Romega)
)
assert full_H_omega.det() == 36 * omega^2 * (29 * omega^2 - 165)
W_omega = W.change_ring(Romega)
assert W_omega * full_H_omega * W_omega == full_H_omega.subs({omega: -omega})

Kres = NumberField(29 * x^2 - 165, "rho")
rho = Kres.gen()
full_H_resonant = (
    3 * identity_matrix(Kres, n)
    - B.change_ring(Kres)
    - rho * Q.change_ring(Kres)
)
assert full_H_resonant.rank() == 14
resonant_vector = vector(Kres, [
    1, 1, QQ(33)/43, QQ(53)/43,
    QQ(29)/43*rho + QQ(58)/43,
    1,
    -QQ(29)/43*rho + QQ(58)/43,
    -QQ(29)/43*rho - QQ(87)/43,
    QQ(29)/43*rho - QQ(87)/43,
    QQ(23)/43, QQ(13)/43, QQ(33)/43, QQ(23)/43,
    -QQ(67)/43, -QQ(27)/43,
])
assert full_H_resonant * resonant_vector == 0
W_resonant = W.change_ring(Kres)
G_resonant = G.change_ring(Kres)
resonant_even = (resonant_vector + W_resonant * resonant_vector) / 2
resonant_odd = (resonant_vector - W_resonant * resonant_vector) / 2
assert resonant_even != 0 and resonant_odd != 0
assert W_resonant * resonant_even == resonant_even
assert W_resonant * resonant_odd == -resonant_odd
resonant_total_norm = resonant_vector * G_resonant * resonant_vector
resonant_even_norm = resonant_even * G_resonant * resonant_even
resonant_odd_norm = resonant_odd * G_resonant * resonant_odd
assert resonant_total_norm == resonant_even_norm + resonant_odd_norm
resonant_Q_expectation = (
    resonant_vector * G_resonant * Q.change_ring(Kres) * resonant_vector
)
resonant_crossing_slope = -resonant_Q_expectation / resonant_total_norm
assert resonant_crossing_slope == -QQ(33640)/112669 * rho

# Let the two W-swapped planes carry rates omega_1 and omega_2.  The active
# chiral anticommutation survives exactly iff the rates are locked.  The
# squared entry norm of the defect is 4(omega_1-omega_2)^2.
Rrates = PolynomialRing(QQ, names=("omega_1", "omega_2"))
omega_1, omega_2 = Rrates.gens()
active_A_rates = active_B.change_ring(Rrates)
active_Q1_rates = Q1.matrix_from_rows_and_columns(active, active).change_ring(Rrates)
active_Q2_rates = Q2.matrix_from_rows_and_columns(active, active).change_ring(Rrates)
unequal_rate_mass = omega_1 * active_Q1_rates + omega_2 * active_Q2_rates
rate_lock_defect = (
    active_A_rates * unequal_rate_mass + unequal_rate_mass * active_A_rates
)
assert sum(entry^2 for entry in rate_lock_defect.list()) == 4 * (omega_1 - omega_2)^2
assert rate_lock_defect.subs({omega_2: omega_1}) == zero_matrix(Rrates, 4)

# The W-odd differences cancel exactly at every exit from the active path.
# Their W-even partners couple to the fixed sector with rank two.
assert (I - P) * B * odd_basis == 0
assert ((I - P) * B * local_even_basis).rank() == 2

# Q does not commute with the physical flip-rate/Hecke operator. Its
# commutator is a nonzero W-odd coupling between the sheet sectors.
commutator = B * Q - Q * B
assert commutator.rank() == 4
assert positive_adjoint(commutator) == -commutator
assert (positive_adjoint(commutator) * commutator).trace() == 36
assert (positive_adjoint(B * Q) * (B * Q)).trace() == 12

outside_coupling = (I - P) * B * P
assert outside_coupling.rank() == 2

# Start with the normalized W-even vector supported equally on all four
# nontrivial cells. After the winding involution its four nonzero amplitudes
# have phase exponents +/-2.
same_phase_exponents = {
    4: (2,),
    6: (-2,),
    7: (2,),
    8: (-2,),
}

# Giving the two swaps independent phases replaces one circle by a two-torus.
independent_phase_exponents = {
    4: (2, 0),
    6: (-2, 0),
    7: (0, 2),
    8: (0, -2),
}

covariance_one_phase = covariance_from_exponents(same_phase_exponents)
covariance_two_phases = covariance_from_exponents(independent_phase_exponents)

assert covariance_one_phase.trace() == 1
assert covariance_two_phases.trace() == 1
assert covariance_one_phase.rank() == 2
assert covariance_two_phases.rank() == 4
assert covariance_two_phases == P / 4
assert W * covariance_one_phase * W == covariance_one_phase
assert W * covariance_two_phases * W == covariance_two_phases
assert sorted(covariance_one_phase.eigenvalues()) == [0] * 13 + [QQ(1) / 2] * 2
assert sorted(covariance_two_phases.eigenvalues()) == [0] * 11 + [QQ(1) / 4] * 4

nonzero_commutator = [
    [row, column, int(commutator[row, column])]
    for row in range(n)
    for column in range(n)
    if commutator[row, column] != 0
]
outside_edges = [
    [row, column, int(outside_coupling[row, column])]
    for row in range(n)
    for column in range(n)
    if outside_coupling[row, column] != 0
]

record = {
    "level": 167,
    "hecke_prime": 2,
    "dimension": n,
    "fixed_cells_zero_based": fixed,
    "swapped_pairs_zero_based": [list(pair) for pair in pairs],
    "active_cells_zero_based": active,
    "active_edges_zero_based": [list(edge) for edge in active_edges],
    "Q_diagonal": [int(value) for value in Q.diagonal()],
    "exact_checks": {
        "W_squared_is_I": bool(W^2 == I),
        "W_commutes_with_B": bool(W * B == B * W),
        "W_Q_W_is_minus_Q": bool(W * Q * W == -Q),
        "Q_is_G_self_adjoint": bool(positive_adjoint(Q) == Q),
        "J_pair_squared_is_I": bool(J_pair^2 == identity_matrix(Lz, 2)),
        "W_odd_sector_is_golden": bool(B_odd.charpoly() == x^2 + x - 1),
        "active_graph_is_connected_bipartite_path": bool(
            active_graph.is_connected()
            and active_graph.is_bipartite()
            and active_graph.degree_sequence() == [2, 2, 1, 1]),
        "Q_anticommutes_with_internal_B": bool(
            P * (B * Q + Q * B) * P == 0),
        "static_phase_dressing_is_isospectral": bool(
            phase_dressed_B.charpoly() == B.change_ring(Lz).charpoly()),
        "active_flip_rate_is_exact_chiral_mass": bool(
            D_omega^2
            == active_A_omega^2 + omega^2 * identity_matrix(Romega, 4)),
        "full_connection_has_exact_nonzero_resonance": bool(
            full_H_omega.det() == 36 * omega^2 * (29 * omega^2 - 165)
            and full_H_resonant.rank() == 14),
        "opposite_rate_resonances_are_W_conjugate": bool(
            W_omega * full_H_omega * W_omega
            == full_H_omega.subs({omega: -omega})),
        "internal_coloring_unique_up_to_sign": bool(
            len(valid_colorings) == 2
            and Q in valid_colorings
            and -Q in valid_colorings),
        "Q_maps_photon_directly_to_golden_odd_sector": bool(
            photon_flip == odd_basis * vector(QQ, [1, 1])),
        "one_phase_covariance_is_W_even": bool(
            W * covariance_one_phase * W == covariance_one_phase),
        "two_phase_covariance_is_W_even": bool(
            W * covariance_two_phases * W == covariance_two_phases),
    },
    "B_on_W_odd_basis": [[int(value) for value in row] for row in B_odd.rows()],
    "B_on_local_W_even_basis": [
        [int(value) for value in row] for row in local_even_B.rows()],
    "photon_flip_golden_coordinates": [1, 1],
    "photon_quadratic_shift_coefficient": str(photon_quadratic_shift),
    "active_path_charpoly": str(active_B.charpoly()),
    "active_massive_charpoly": str(D_omega.charpoly()),
    "full_H_omega_determinant": str(full_H_omega.det()),
    "nonzero_resonance_omega_squared": "165/29",
    "nonzero_resonance_kernel_dimension": int(
        full_H_resonant.right_kernel().dimension()),
    "nonzero_resonance_vector": [str(value) for value in resonant_vector],
    "nonzero_resonance_W_even_norm_fraction": str(
        resonant_even_norm / resonant_total_norm),
    "nonzero_resonance_W_odd_norm_fraction": str(
        resonant_odd_norm / resonant_total_norm),
    "nonzero_resonance_crossing_slope": str(resonant_crossing_slope),
    "unequal_rate_chiral_defect_norm_squared": str(
        sum(entry^2 for entry in rate_lock_defect.list())),
    "single_rate_edges_zero_based": [
        list(edge) for edge in single_rate_edges],
    "double_rate_edges_zero_based": [
        list(edge) for edge in double_rate_edges],
    "odd_exit_coupling_rank": int(((I - P) * B * odd_basis).rank()),
    "even_exit_coupling_rank": int(
        ((I - P) * B * local_even_basis).rank()),
    "commutator_rank": int(commutator.rank()),
    "commutator_positive_norm_squared": int(
        (positive_adjoint(commutator) * commutator).trace()),
    "B_Q_positive_norm_squared": int(
        (positive_adjoint(B * Q) * (B * Q)).trace()),
    "outside_coupling_rank": int(outside_coupling.rank()),
    "nonzero_commutator_entries": nonzero_commutator,
    "outside_coupling_entries": outside_edges,
    "one_phase_covariance": {
        "rank": int(covariance_one_phase.rank()),
        "trace": str(covariance_one_phase.trace()),
        "nonzero_eigenvalues": ["1/2", "1/2"],
    },
    "two_phase_covariance": {
        "rank": int(covariance_two_phases.rank()),
        "trace": str(covariance_two_phases.trace()),
        "nonzero_eigenvalues": ["1/4", "1/4", "1/4", "1/4"],
    },
}

output_path = os.path.join(OUT, "173_spiraling_involution_brandt.json")
with open(output_path, "w") as handle:
    json.dump(record, handle, indent=2, sort_keys=True, default=str)

print("173_spiraling_involution_brandt: exact finite checks passed")
print("W fixed cells (zero-based):", fixed)
print("W swapped pairs (zero-based):", pairs)
print("active induced path edges (zero-based):", active_edges)
print("The W-odd sector is the golden sector, with B block:")
print(B_odd)
print("The local W-even partners have internal B block:")
print(local_even_B)
print("Q times photon = d1+d2 in the golden W-odd sector:",
      photon_flip == odd_basis * vector(QQ, [1, 1]))
print("photon quadratic shift coefficient:", photon_quadratic_shift)
print("active P4 characteristic polynomial:", active_B.charpoly())
print("active massive characteristic polynomial:", D_omega.charpoly())
print("active D_omega^2 = A^2 + omega^2 I:",
      D_omega^2 == active_A_omega^2 + omega^2 * identity_matrix(Romega, 4))
print("unequal-rate chiral defect squared norm:",
      sum(entry^2 for entry in rate_lock_defect.list()))
print("static phase dressing is isospectral:",
      phase_dressed_B.charpoly() == B.change_ring(Lz).charpoly())
print("full H_omega determinant:", full_H_omega.det())
print("nonzero full-system resonance omega^2 = 165/29; kernel dimension:",
      full_H_resonant.right_kernel().dimension())
print("resonant W-even/W-odd positive-norm fractions:",
      resonant_even_norm / resonant_total_norm,
      resonant_odd_norm / resonant_total_norm)
print("nonzero resonance crossing slope:", resonant_crossing_slope)
print("Q diagonal:", list(Q.diagonal()))
print("W Q W = -Q:", W * Q * W == -Q)
print("P {B,Q} P = 0:", P * (B * Q + Q * B) * P == 0)
print("bipartite coloring unique up to Q -> -Q:", len(valid_colorings) == 2)
print("phase-rate edge counts: single =", len(single_rate_edges),
      "; double =", len(double_rate_edges))
print("single-rate exits:", single_rate_edges)
print("double-rate active edges:", double_rate_edges)
print("J_phi pair block =")
print(J_pair)
print("J_phi^2 = I:", J_pair^2 == identity_matrix(Lz, 2))
print("[B,Q] rank:", commutator.rank())
print("positive-metric squared norm of [B,Q]:",
      (positive_adjoint(commutator) * commutator).trace())
print("rank of coupling from the four active cells to the fixed sector:",
      outside_coupling.rank())
print("W-odd exit rank:", ((I - P) * B * odd_basis).rank(),
      "; local W-even exit rank:",
      ((I - P) * B * local_even_basis).rank())
print("one common phase: covariance rank =", covariance_one_phase.rank(),
      ", trace =", covariance_one_phase.trace(),
      ", nonzero eigenvalues = [1/2, 1/2]")
print("two independent phases: covariance rank =", covariance_two_phases.rank(),
      ", trace =", covariance_two_phases.trace(),
      ", nonzero eigenvalues = [1/4, 1/4, 1/4, 1/4]")
print("Interpretation boundary: phase rank increases while total covariance trace stays 1.")
print("No continuum, PDE, or physical stress identification is claimed.")
print("JSON:", output_path)
