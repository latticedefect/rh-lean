# 174_spiraling_involution_stress_transfer.sage  (2026-09-08)
#
# Exact stress-transfer follow-up to receipt 173.
#
# Scope:
#   * reconstruct the level-167 Brandt exit map L = (I-P) B P;
#   * identify its two exact W-even output channels;
#   * push locked, independent, and quadrature phase covariances through L;
#   * determine the attainable two-channel covariance cone;
#   * keep the radial/axial Navier-Stokes identification explicitly open.
#
# This is finite positive-metric linear algebra.  It does not define a fluid
# stress tensor, a discrete divergence, or a continuum limit.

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
assert G * B == B.transpose() * G


def basis_vector(index, ring=QQ):
    return vector(ring, [1 if slot == index else 0 for slot in range(n)])


def outer(left, right):
    return left.column() * right.row()


def positive_adjoint(operator):
    ring = operator.base_ring()
    metric = G.change_ring(ring)
    return metric.inverse() * operator.conjugate_transpose() * metric


def phase_covariance(carrier, ring):
    """Average v v* over phases encoded by equal exponent labels.

    carrier maps a cell to (coefficient, exponent tuple).  Distinct exponent
    tuples average to zero.  Coefficients may lie in QQ or QQ(i).
    """
    result = zero_matrix(ring, n)
    for left, (left_coefficient, left_exponent) in carrier.items():
        for right, (right_coefficient, right_exponent) in carrier.items():
            if left_exponent == right_exponent:
                result[left, right] = (
                    left_coefficient * right_coefficient.conjugate()
                )
    return result


def eichler_weights(adjacency):
    """Recover the positive diagonal symmetrizer, normalized to minimum 1."""
    size = adjacency.nrows()
    result = [None] * size
    result[0] = QQ(1)
    changed = True
    while changed:
        changed = False
        for left in range(size):
            for right in range(size):
                if (result[left] is not None
                        and result[right] is None
                        and adjacency[left, right] != 0):
                    result[right] = (
                        result[left]
                        * adjacency[right, left]
                        / adjacency[left, right]
                    )
                    changed = True
    minimum = min(result)
    return [QQ(value / minimum) for value in result]


# Receipt 173's graph-selected chirality and active projector.
active = [4, 6, 7, 8]
fixed = [0, 1, 2, 3, 5, 9, 10, 11, 12, 13, 14]
Q1 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
])
Q2 = diagonal_matrix(QQ, [
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0,
])
Q = Q1 + Q2
P = Q^2

assert W * Q * W == -Q
assert P^2 == P
assert positive_adjoint(P) == P

# L transports amplitudes from the active golden path to the fixed sector.
L = (I - P) * B * P
assert L.rank() == 2
assert positive_adjoint(L) == P * B * (I - P)

nonzero_output_rows = [
    row for row in range(n)
    if any(L[row, column] != 0 for column in range(n))
]
nonzero_input_columns = [
    column for column in range(n)
    if any(L[row, column] != 0 for row in range(n))
]
assert nonzero_output_rows == [3, 5, 13]
assert nonzero_input_columns == active

# Match the three exit cells to the j-indexed supersingular module using an
# eight-Hecke diagonal fingerprint plus the Eichler weight.  Each match is
# unique.  These are arithmetic CM labels, not spatial directions.
fingerprint_primes = [2, 3, 5, 7, 11, 13, 17, 19]
Brandt_hecke = {
    prime: matrix(QQ, module.hecke_matrix(prime))
    for prime in fingerprint_primes
}
Brandt_eichler_weights = eichler_weights(B)
Brandt_fingerprints = {
    cell: tuple(
        int(Brandt_hecke[prime][cell, cell])
        for prime in fingerprint_primes
    ) + (str(Brandt_eichler_weights[cell]),)
    for cell in nonzero_output_rows
}

supersingular_module = SupersingularModule(167)
supersingular_points = supersingular_module.supersingular_points()[0]
supersingular_hecke = {
    prime: matrix(QQ, supersingular_module.hecke_matrix(prime))
    for prime in fingerprint_primes
}
supersingular_eichler_weights = eichler_weights(supersingular_hecke[2])
supersingular_fingerprints = {
    str(supersingular_points[index]): tuple(
        int(supersingular_hecke[prime][index, index])
        for prime in fingerprint_primes
    ) + (str(supersingular_eichler_weights[index]),)
    for index in range(len(supersingular_points))
}
exit_j_matches = {
    cell: sorted([
        j_value
        for j_value, fingerprint in supersingular_fingerprints.items()
        if fingerprint == Brandt_fingerprints[cell]
    ])
    for cell in nonzero_output_rows
}
assert exit_j_matches == {3: ["131"], 5: ["30"], 13: ["27"]}
assert int(GF(167)(-32768)) == 131       # D = -11
assert int(GF(167)(-884736)) == 30       # D = -19
assert int(GF(167)(-12288000)) == 27     # D = -27
exit_CM_discriminants = {3: -11, 5: -19, 13: -27}

# The two neutral channel vectors have disjoint support.  Channel A is
# duplicated on cells 3 and 5; channel B exits on cell 13.
channel_A = basis_vector(3) + basis_vector(5)
channel_B = basis_vector(13)
assert channel_A * G * channel_B == 0
assert channel_A * G * channel_A == 2
assert channel_B * G * channel_B == 1
assert W * channel_A == channel_A
assert W * channel_B == channel_B

odd_basis = matrix(QQ, [
    basis_vector(4) - basis_vector(6),
    basis_vector(7) - basis_vector(8),
]).transpose()
even_basis = matrix(QQ, [
    basis_vector(4) + basis_vector(6),
    basis_vector(7) + basis_vector(8),
]).transpose()
channel_basis = matrix(QQ, [channel_A, channel_B]).transpose()

assert L * odd_basis == zero_matrix(QQ, n, 2)
assert L * even_basis == 2 * channel_basis

# The thesis's ergosphere dictionary uses the indefinite energy form K = GB,
# not the positive probability metric G.  The two bare output channels are a
# totally null plane for K.  Together with their two bright input partners,
# they form a nondegenerate neutral sector of exact signature (2,2).
Krein_metric = G * B
assert Krein_metric == Krein_metric.transpose()
output_Krein_gram = channel_basis.transpose() * Krein_metric * channel_basis
assert output_Krein_gram == zero_matrix(QQ, 2)

completed_channel_basis = matrix(QQ, [
    channel_A,
    channel_B,
    even_basis.column(0),
    even_basis.column(1),
]).transpose()
completed_Krein_gram = (
    completed_channel_basis.transpose()
    * Krein_metric
    * completed_channel_basis
)
expected_completed_gram = matrix(QQ, [
    [0, 0, 4, 0],
    [0, 0, 0, 2],
    [4, 0, 0, 2],
    [0, 2, 2, 2],
])
assert completed_Krein_gram == expected_completed_gram
assert completed_Krein_gram.det() == 64

# Exact congruence to diag(8,4,-8,-4) certifies signature (2+,2-).
I2 = identity_matrix(QQ, 2)
Z2 = zero_matrix(QQ, 2)
C_pairing = diagonal_matrix(QQ, [4, 2])
D_active = matrix(QQ, [[0, 2], [2, 2]])
shift = QQ(1)/2 * C_pairing.inverse() * D_active
eliminate_active_block = block_matrix([
    [I2, -shift],
    [Z2, I2],
])
hyperbolic_gram = block_matrix([
    [Z2, C_pairing],
    [C_pairing, Z2],
])
assert (
    eliminate_active_block.transpose()
    * completed_Krein_gram
    * eliminate_active_block
    == hyperbolic_gram
)
plus_minus_basis = block_matrix([
    [I2, I2],
    [I2, -I2],
])
Krein_diagonal = (
    plus_minus_basis.transpose()
    * hyperbolic_gram
    * plus_minus_basis
)
assert Krein_diagonal == diagonal_matrix(QQ, [8, 4, -8, -4])

# The rotating-frame term has the same algebraic H-mu*Q shape as a chemical
# potential, but Q is not an equilibrium conserved charge: it drives mixing.
chemical_drive_commutator = B * Q - Q * B
assert chemical_drive_commutator.rank() == 4

# All three carriers have total active covariance trace one.
half = QQ(1) / 2
locked_carrier = {
    4: (half, (2,)),
    6: (half, (-2,)),
    7: (half, (2,)),
    8: (half, (-2,)),
}
independent_carrier = {
    4: (half, (2, 0)),
    6: (half, (-2, 0)),
    7: (half, (0, 2)),
    8: (half, (0, -2)),
}

C_locked = phase_covariance(locked_carrier, QQ)
C_independent = phase_covariance(independent_carrier, QQ)
assert C_locked.trace() == C_independent.trace() == 1
assert C_locked.rank() == 2
assert C_independent == P / 4 and C_independent.rank() == 4

Sigma_locked = L * C_locked * positive_adjoint(L)
Sigma_independent = L * C_independent * positive_adjoint(L)

expected_locked = half * outer(channel_A + channel_B, channel_A + channel_B)
expected_independent = half * (
    outer(channel_A, channel_A) + outer(channel_B, channel_B)
)

assert Sigma_locked == expected_locked
assert Sigma_independent == expected_independent
assert Sigma_locked.rank() == 1
assert Sigma_independent.rank() == 2
assert Sigma_locked.trace() == Sigma_independent.trace() == QQ(3) / 2
assert sorted(Sigma_locked.eigenvalues()) == [0] * 14 + [QQ(3) / 2]
assert sorted(Sigma_independent.eigenvalues()) == [0] * 13 + [QQ(1) / 2, 1]
assert positive_adjoint(Sigma_locked) == Sigma_locked
assert positive_adjoint(Sigma_independent) == Sigma_independent

# A second independent phase is sufficient but not necessary for two output
# channels.  One common circle with the second pair in exact quadrature also
# produces the same rank-two output covariance.
Gaussian = QuadraticField(-1, "ii")
ii = Gaussian.gen()
half_Gaussian = Gaussian(1) / 2
quadrature_carrier = {
    4: (half_Gaussian, (2,)),
    6: (half_Gaussian, (-2,)),
    7: (-ii * half_Gaussian, (2,)),
    8: (ii * half_Gaussian, (-2,)),
}
C_quadrature = phase_covariance(quadrature_carrier, Gaussian)
L_Gaussian = L.change_ring(Gaussian)
Sigma_quadrature = (
    L_Gaussian * C_quadrature * positive_adjoint(L_Gaussian)
)

assert C_quadrature.trace() == 1
assert C_quadrature.rank() == 2
assert Sigma_quadrature == expected_independent.change_ring(Gaussian)
assert Sigma_quadrature.rank() == 2
assert Sigma_quadrature.trace() == QQ(3) / 2

# In the unnormalized channel coordinates, every real two-channel covariance
# has the form [[r,t],[t,s]].  Physical covariance positivity imposes
# r >= 0, s >= 0, t^2 <= r*s.  Independent phases give t=0; phase locking
# reaches the boundary t^2=r*s; quadrature also gives t=0 using one S^1.
Rcone = PolynomialRing(QQ, names=("r", "s", "t"))
r, s, t = Rcone.gens()
channel_covariance = matrix(Rcone, [[r, t], [t, s]])
assert channel_covariance.det() == r * s - t^2

embedding = channel_basis.change_ring(Rcone)
Sigma_general = embedding * channel_covariance * embedding.transpose()
assert Sigma_general.trace() == 2 * r + s

# With zero cross-correlation, the two nonzero output eigenvalues are 2r and
# s because channel A is duplicated.  Equal output weights require s=2r.
Sigma_diagonal = Sigma_general.subs({t: 0})
assert Sigma_diagonal * channel_A.change_ring(Rcone) == (
    2 * r * channel_A.change_ring(Rcone)
)
assert Sigma_diagonal * channel_B.change_ring(Rcone) == (
    s * channel_B.change_ring(Rcone)
)

record = {
    "level": int(167),
    "hecke_prime": int(2),
    "dimension": int(n),
    "active_cells_zero_based": [int(value) for value in active],
    "fixed_cells_zero_based": [int(value) for value in fixed],
    "exit_map_rank": int(L.rank()),
    "exit_rows_zero_based": [int(value) for value in nonzero_output_rows],
    "exit_columns_zero_based": [
        int(value) for value in nonzero_input_columns
    ],
    "channel_A_support_zero_based": [int(3), int(5)],
    "channel_B_support_zero_based": [int(13)],
    "exit_j_invariants": {
        str(cell): matches[0] for cell, matches in exit_j_matches.items()
    },
    "exit_CM_discriminants": {
        str(cell): int(discriminant)
        for cell, discriminant in exit_CM_discriminants.items()
    },
    "j_identification_fingerprint_primes": [
        int(prime) for prime in fingerprint_primes
    ],
    "channel_A_positive_norm_squared": "2",
    "channel_B_positive_norm_squared": "1",
    "Krein_channel_structure": {
        "output_gram": "[[0,0],[0,0]]",
        "output_plane_is_totally_null": True,
        "completed_input_output_gram": str(completed_Krein_gram),
        "completed_gram_determinant": "64",
        "completed_signature": "(2+,2-)",
        "exact_congruent_diagonal": "diag(8,4,-8,-4)",
    },
    "chemical_drive": {
        "rotating_frame_form": "H_mu=3I-B-mu*Q",
        "B_Q_commutator_rank": int(chemical_drive_commutator.rank()),
        "Q_is_conserved_charge": False,
        "interpretation": (
            "Q is an exact driven mixing generator, not yet the conserved "
            "Hartnoll-Yang grand-canonical charge."
        ),
    },
    "exact_checks": {
        "odd_golden_sector_is_dark": bool(
            L * odd_basis == zero_matrix(QQ, n, 2)),
        "even_golden_partners_map_to_two_channels": bool(
            L * even_basis == 2 * channel_basis),
        "three_exit_j_matches_are_unique": bool(
            exit_j_matches == {3: ["131"], 5: ["30"], 13: ["27"]}),
        "output_channels_are_Krein_null": bool(
            output_Krein_gram == zero_matrix(QQ, 2)),
        "completed_channels_have_signature_two_two": bool(
            Krein_diagonal == diagonal_matrix(QQ, [8, 4, -8, -4])),
        "locked_output_is_rank_one": bool(Sigma_locked.rank() == 1),
        "independent_output_is_rank_two": bool(
            Sigma_independent.rank() == 2),
        "single_phase_quadrature_output_is_rank_two": bool(
            Sigma_quadrature.rank() == 2),
        "quadrature_matches_independent_output": bool(
            Sigma_quadrature
            == expected_independent.change_ring(Gaussian)),
        "output_trace_is_preserved_across_cases": bool(
            Sigma_locked.trace()
            == Sigma_independent.trace()
            == Sigma_quadrature.trace()
            == QQ(3) / 2),
    },
    "locked_phase": {
        "active_covariance_rank": int(C_locked.rank()),
        "output_covariance_rank": int(Sigma_locked.rank()),
        "output_nonzero_eigenvalues": ["3/2"],
    },
    "independent_phases": {
        "active_covariance_rank": int(C_independent.rank()),
        "output_covariance_rank": int(Sigma_independent.rank()),
        "output_nonzero_eigenvalues": ["1", "1/2"],
    },
    "single_phase_quadrature": {
        "active_covariance_rank": int(C_quadrature.rank()),
        "output_covariance_rank": int(Sigma_quadrature.rank()),
        "output_nonzero_eigenvalues": ["1", "1/2"],
    },
    "general_channel_cone": {
        "matrix": "[[r,t],[t,s]]",
        "determinant": "r*s-t^2",
        "physical_psd_conditions": ["r>=0", "s>=0", "t^2<=r*s"],
        "independent_or_quadrature_slice": "t=0",
        "locked_boundary": "t^2=r*s",
        "equal_output_eigenweights_condition": "s=2*r",
    },
    "interpretation_boundary": (
        "The thesis already defines shear/EM and compression/gravity channels. "
        "The exact basis (u,v) still requires an explicit alignment with that "
        "elastic basis and then with radial/axial Navier-Stokes fluxes."
    ),
}

output_path = os.path.join(
    OUT, "174_spiraling_involution_stress_transfer.json"
)
with open(output_path, "w") as handle:
    json.dump(record, handle, indent=2, sort_keys=True)

print("174_spiraling_involution_stress_transfer: exact checks passed")
print("exit map rank:", L.rank())
print("exit rows (zero-based):", nonzero_output_rows)
print("exit j-invariants:", exit_j_matches)
print("exit CM discriminants:", exit_CM_discriminants)
print("channel A support:", [3, 5], "; squared norm:", 2)
print("channel B support:", [13], "; squared norm:", 1)
print("Krein output gram:")
print(output_Krein_gram)
print("completed channel Krein signature: (2+,2-); diagonal congruence:",
      list(Krein_diagonal.diagonal()))
print("[B,Q] rank (driven, not conserved chemical charge):",
      chemical_drive_commutator.rank())
print("locked common phase: output rank 1, eigenvalue [3/2]")
print("two independent phases: output rank 2, eigenvalues [1, 1/2]")
print("one common phase in quadrature: output rank 2, same covariance")
print("general channel determinant:", channel_covariance.det())
print("PSD cone: r >= 0, s >= 0, t^2 <= r*s")
print("equal channel eigenweights on t=0 require s = 2*r")
print("Interpretation boundary: align (u,v) with the existing thesis")
print("shear/compression basis, then with radial/axial Navier-Stokes fluxes.")
print("JSON:", output_path)
