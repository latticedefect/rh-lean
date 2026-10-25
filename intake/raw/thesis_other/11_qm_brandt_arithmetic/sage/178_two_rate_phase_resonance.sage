# =============================================================================
# 178_two_rate_phase_resonance.sage
#
# Exact determinant and phase-direction resonance for the two independently
# driven Atkin-Lehner pairs of B_2(167).
#
# This extends receipt 173's equal-rate zero at omega^2=165/29 and tests
# whether the finite Brandt operator itself produces a symmetric two-minimum
# closure-phase potential.  It does not: the two rate directions are unequal.
# A nonzero zero-mode resonance exists only when both drives participate.
# =============================================================================

from sage.all import *
import json
from pathlib import Path

module = BrandtModule(167)
B_QQ = matrix(QQ, module.hecke_matrix(2))
n = B_QQ.nrows()
I_QQ = identity_matrix(QQ, n)
L_QQ = 3 * I_QQ - B_QQ

R.<w1, w2> = PolynomialRing(QQ, 2)
Q1 = diagonal_matrix(R, [
    0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0,
])
Q2 = diagonal_matrix(R, [
    0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0,
])
H = L_QQ.change_ring(R) - w1 * Q1 - w2 * Q2
determinant = H.det()
expected = 36 * (
    29 * w1^2 * w2^2
    - 132 * w1^2
    + 66 * w1 * w2
    - 99 * w2^2
)
assert determinant == expected

# Receipt 173 is the equal-rate diagonal.
S.<w> = PolynomialRing(QQ)
equal_rate = S(determinant(w1=w, w2=w))
opposite_rate = S(determinant(w1=w, w2=-w))
first_only = S(determinant(w1=w, w2=0))
second_only = S(determinant(w1=0, w2=w))
assert equal_rate == 36 * w^2 * (29 * w^2 - 165)
assert opposite_rate == 36 * w^2 * (29 * w^2 - 297)
assert first_only == -4752 * w^2
assert second_only == -3564 * w^2

# Resolve the rates into a fixed total scale Omega and a phase direction:
#   w1=Omega*cos(chi/2), w2=Omega*sin(chi/2).
# In terms of c=cos(chi), s=sin(chi), the determinant is
#   261 Omega^4 s^2 - 594 Omega^2 (7+c-2s).
T.<Omega2, c, s> = PolynomialRing(QQ, 3)
phase_determinant = 261 * Omega2^2 * s^2 - 594 * Omega2 * (7 + c - 2 * s)

# The quadratic coefficient is strictly negative on c^2+s^2=1 because
# c-2s >= -sqrt(5), hence 7+c-2s >= 7-sqrt(5)>0.
# Its antipodal extrema are nondegenerate and unequal: 7 +/- sqrt(5).
K.<sqrt5> = QuadraticField(5)
quadratic_direction_min = 7 - sqrt5
quadratic_direction_max = 7 + sqrt5
assert quadratic_direction_min > 0

# For sin(chi) != 0 the nonzero determinant root is
#   Omega_res^2 = 66(7+c-2s)/(29 s^2).
# It diverges at either pure-channel endpoint s=0.  At equal signed rates,
# chi=pi/2 and Omega^2=2 w^2, recovering w^2=165/29.
Omega2_resonance_numerator = 66 * (7 + c - 2 * s)
Omega2_resonance_denominator = 29 * s^2
equal_direction_Omega2 = QQ(330) / 29
equal_individual_rate_squared = equal_direction_Omega2 / 2
opposite_direction_Omega2 = QQ(594) / 29
opposite_individual_rate_squared = opposite_direction_Omega2 / 2
assert equal_individual_rate_squared == QQ(165) / 29
assert opposite_individual_rate_squared == QQ(297) / 29

# Direct substitution checks for the phase determinant.
assert phase_determinant(Omega2=2*w^2, c=0, s=1) == equal_rate
assert phase_determinant(Omega2=2*w^2, c=0, s=-1) == opposite_rate

output_path = Path(__file__).resolve().parent / "_out" / "178_two_rate_phase_resonance.json"
output_path.parent.mkdir(parents=True, exist_ok=True)
payload = {
    "receipt": "178_two_rate_phase_resonance",
    "checks": "exact",
    "two_rate_determinant": str(determinant),
    "equal_rate_determinant": str(equal_rate),
    "opposite_rate_determinant": str(opposite_rate),
    "first_pair_only_determinant": str(first_only),
    "second_pair_only_determinant": str(second_only),
    "phase_determinant": (
        "261*Omega^4*sin(chi)^2 "
        "- 594*Omega^2*(7+cos(chi)-2*sin(chi))"
    ),
    "phase_resonance_Omega_squared": (
        "66*(7+cos(chi)-2*sin(chi))/(29*sin(chi)^2)"
    ),
    "equal_rate_resonance_each_rate_squared": str(equal_individual_rate_squared),
    "opposite_rate_resonance_each_rate_squared": str(opposite_individual_rate_squared),
    "pure_channel_nonzero_resonance": False,
    "quadratic_angular_extrema": [
        str(quadratic_direction_min),
        str(quadratic_direction_max),
    ],
    "interpretation_boundary": (
        "The determinant generates angular dependence but not a degenerate "
        "antipodal two-channel potential.  A finite nonzero zero-mode resonance "
        "requires both pair drives.  Converting log determinant into a physical "
        "effective action requires a specified measure and contour."
    ),
}
output_path.write_text(json.dumps(payload, indent=2) + "\n")

print("178_two_rate_phase_resonance: exact checks passed")
print("det(L-w1 Q1-w2 Q2) =", determinant.factor())
print("equal rates:", equal_rate.factor())
print("opposite rates:", opposite_rate.factor())
print("phase determinant:", phase_determinant)
print("Omega_res^2 = 66*(7+c-2*s)/(29*s^2), for s != 0")
print("equal signed rate resonance w^2 =", equal_individual_rate_squared)
print("opposite signed rate resonance w^2 =", opposite_individual_rate_squared)
print("pure-channel endpoints have no finite nonzero determinant root")
print("JSON:", output_path)
