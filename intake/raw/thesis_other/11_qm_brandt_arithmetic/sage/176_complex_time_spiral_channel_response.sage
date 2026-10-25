# =============================================================================
# 176_complex_time_spiral_channel_response.sage
#
# Exact short-complex-time response of the level-167 Brandt photon under
# independent spiral drives on the two active Atkin-Lehner pairs.
#
# For H = L - omega_1 Q_1 - omega_2 Q_2, L=3I-B, and U(z)=exp(-zH),
# determine the
# first drive-dependent amplitude that reaches the fixed/output sector.
# No numerical matrix exponential is used: the Taylor coefficient follows
# exactly from powers of H over QQ[omega_1,omega_2].
# =============================================================================

from sage.all import *
import json
from pathlib import Path

module = BrandtModule(167)
B_QQ = matrix(QQ, module.hecke_matrix(2))
W_QQ = matrix(QQ, module.hecke_matrix(167))
n = B_QQ.nrows()
I_QQ = identity_matrix(QQ, n)
L_QQ = 3 * I_QQ - B_QQ


def basis_vector(index, ring=QQ):
    return vector(ring, [1 if slot == index else 0 for slot in range(n)])


Q1_QQ = diagonal_matrix(QQ, [
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
])
Q2_QQ = diagonal_matrix(QQ, [
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0,
])
Q_QQ = Q1_QQ + Q2_QQ
P_QQ = Q_QQ^2
Pout_QQ = I_QQ - P_QQ

photon_QQ = vector(QQ, [1] * n)
channel_A_QQ = basis_vector(3) + basis_vector(5)
channel_B_QQ = basis_vector(13)

assert B_QQ * photon_QQ == 3 * photon_QQ
assert L_QQ * photon_QQ == 0
assert W_QQ * B_QQ * W_QQ == B_QQ
assert W_QQ * L_QQ * W_QQ == L_QQ
assert W_QQ * Q_QQ * W_QQ == -Q_QQ

R.<omega_1, omega_2> = PolynomialRing(QQ, 2)
L = L_QQ.change_ring(R)
Q1 = Q1_QQ.change_ring(R)
Q2 = Q2_QQ.change_ring(R)
Pout = Pout_QQ.change_ring(R)
photon = photon_QQ.change_ring(R)
channel_A = channel_A_QQ.change_ring(R)
channel_B = channel_B_QQ.change_ring(R)
H = L - omega_1 * Q1 - omega_2 * Q2


def monomial_coefficient(vector_polynomial, exponent_1, exponent_2):
    monomial = omega_1^exponent_1 * omega_2^exponent_2
    return vector(QQ, [entry.monomial_coefficient(monomial)
                       for entry in vector_polynomial])


# At orders z and z^2, no quadratic drive amplitude has reached the output.
out_H1 = Pout * H * photon
out_H2 = Pout * H^2 * photon
assert monomial_coefficient(out_H1, 2, 0) == 0
assert monomial_coefficient(out_H1, 0, 2) == 0
assert monomial_coefficient(out_H2, 2, 0) == 0
assert monomial_coefficient(out_H2, 0, 2) == 0

# At order z^3, the route photon -> odd -> even -> output first appears.
out_H3 = Pout * H^3 * photon
coefficient_omega1_squared = monomial_coefficient(out_H3, 2, 0)
coefficient_omega2_squared = monomial_coefficient(out_H3, 0, 2)
coefficient_mixed = monomial_coefficient(out_H3, 1, 1)

assert coefficient_omega1_squared == -2 * channel_A_QQ
assert coefficient_omega2_squared == -2 * channel_B_QQ
assert coefficient_mixed == 0

# Since exp(-zH) has cubic coefficient -z^3 H^3/3!, the leading driven
# output is +(z^3/3)(omega_1^2 channel_A + omega_2^2 channel_B).
leading_channel_A_factor = QQ(1) / 3
leading_channel_B_factor = QQ(1) / 3

# Equal rates lock the leading amplitudes.  Independent rates weight the two
# channels separately; the response is even in each rate at this order.
equal_rate_H = L - omega_1 * (Q1 + Q2)
equal_rate_out_H3 = Pout * equal_rate_H^3 * photon
assert monomial_coefficient(equal_rate_out_H3, 2, 0) == -2 * (
    channel_A_QQ + channel_B_QQ
)

# The W conjugacy proves evenness of the trace for every complex z.  Checking
# power traces through the full matrix dimension is a finite receipt of the
# formal identity Tr(H(omega)^k)=Tr(H(-omega)^k).
S.<omega> = PolynomialRing(QQ)
H_equal = L_QQ.change_ring(S) - omega * Q_QQ.change_ring(S)
for power in range(n + 1):
    trace_polynomial = (H_equal^power).trace()
    assert trace_polynomial(omega=-omega) == trace_polynomial

output_path = Path(__file__).resolve().parent / "_out" / "176_complex_time_spiral_channel_response.json"
output_path.parent.mkdir(parents=True, exist_ok=True)
payload = {
    "receipt": "176_complex_time_spiral_channel_response",
    "checks": "exact",
    "first_quadratic_drive_exit_order_in_complex_time": int(3),
    "omega1_squared_H3_output": [str(entry) for entry in coefficient_omega1_squared],
    "omega2_squared_H3_output": [str(entry) for entry in coefficient_omega2_squared],
    "omega1_omega2_H3_output": [str(entry) for entry in coefficient_mixed],
    "leading_exponential_output": (
        "+(z^3/3)*(omega_1^2*channel_A + omega_2^2*channel_B)"
    ),
    "equal_rate_leading_output": "+(z^3*omega^2/3)*(channel_A+channel_B)",
    "trace_even_in_equal_flip_rate": True,
    "interpretation_boundary": (
        "This is an exact finite complex-time amplitude response.  Identifying "
        "channel_A/B with continuum shear/compression stresses still requires "
        "the closure-phase and continuum maps."
    ),
}
output_path.write_text(json.dumps(payload, indent=2) + "\n")

print("176_complex_time_spiral_channel_response: exact checks passed")
print("first quadratic-drive exit order in z: 3")
print("omega_1^2 coefficient in Pout*H^3*photon:", coefficient_omega1_squared)
print("omega_2^2 coefficient in Pout*H^3*photon:", coefficient_omega2_squared)
print("omega_1*omega_2 coefficient:", coefficient_mixed)
print("leading output: +(z^3/3)*(omega_1^2*A + omega_2^2*B)")
print("equal-rate trace is even in omega: checked through power", n)
print("JSON:", output_path)
