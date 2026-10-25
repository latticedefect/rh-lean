# =============================================================================
# 177_closure_phase_channel_lift.sage
#
# Exact audit of the proposed complex-closure phase lift into the two Brandt
# output channels.  This receipt separates three logically different claims:
#
#   1. exact U(1) hat -> massless Goldstone, but no selected angular channels;
#   2. generic Z2 anisotropy -> two selected channels, but a massive phase;
#   3. quartically flat Z2 anisotropy -> two selected channels and zero
#      quadratic phase mass, at the cost of an additional flatness condition.
#
# It also records a minimal nonnegative rate partition that sends the two
# angular endpoints into the exact output channels from receipts 174 and 176.
# The partition is a candidate lift, not a derivation from the Brandt operator.
# =============================================================================

from sage.all import *
import json
from pathlib import Path

rho, chi, a, b, kappa = var("rho chi a b kappa")

# The U(1)-symmetric Mexican hat used in the thesis.
F_U1 = -a * rho^2 / 2 + b * rho^4 / 4
v_squared = a / b
radial_mass_squared = F_U1.diff(rho, 2).subs(rho=sqrt(a / b)).simplify_full()
phase_curvature_U1 = F_U1.diff(chi, 2).simplify_full()
assert radial_mass_squared == 2 * a
assert phase_curvature_U1 == 0

# A generic two-minimum anisotropy.  At chi=0,pi it does not move the radial
# minimum, but it produces a nonzero canonical angular mass.  For kinetic term
# (rho^2/2)(partial chi)^2, divide d_chi^2 F by rho^2.
F_Z2_generic = F_U1 + kappa * rho^2 * sin(chi)^2
generic_phase_curvature = (
    F_Z2_generic.diff(chi, 2).subs(chi=0).simplify_full()
)
generic_phase_mass_squared = (generic_phase_curvature / rho^2).simplify_full()
assert generic_phase_curvature == 2 * kappa * rho^2
assert generic_phase_mass_squared == 2 * kappa
assert F_Z2_generic.diff(rho).subs({rho: sqrt(a / b), chi: 0}).simplify_full() == 0
assert F_Z2_generic.diff(rho).subs({rho: sqrt(a / b), chi: pi}).simplify_full() == 0

# The simplest angularly quartic alternative has the same two minima but zero
# quadratic phase mass.  Its first nonzero angular derivative is fourth order.
F_Z2_flat = F_U1 + kappa * rho^4 * sin(chi)^4
flat_phase_curvature = F_Z2_flat.diff(chi, 2).subs(chi=0).simplify_full()
flat_phase_fourth = F_Z2_flat.diff(chi, 4).subs(chi=0).simplify_full()
assert flat_phase_curvature == 0
assert flat_phase_fourth == 24 * kappa * rho^4
assert F_Z2_flat.diff(rho).subs({rho: sqrt(a / b), chi: 0}).simplify_full() == 0
assert F_Z2_flat.diff(rho).subs({rho: sqrt(a / b), chi: pi}).simplify_full() == 0

# Exact semialgebraic channel selector.  Set c=cos(chi-chi0), with -1<=c<=1.
# The total squared rate is fixed while the phase partitions it between the
# two active Atkin-Lehner pairs.
R.<c, Omega2> = PolynomialRing(QQ, 2)
omega1_squared = Omega2 * (1 + c) / 2
omega2_squared = Omega2 * (1 - c) / 2
assert omega1_squared + omega2_squared == Omega2

n = 15


def basis_vector(index):
    return vector(R, [1 if slot == index else 0 for slot in range(n)])


channel_A = basis_vector(3) + basis_vector(5)
channel_B = basis_vector(13)
leading_rate_vector = omega1_squared * channel_A + omega2_squared * channel_B


def substitute_vector(vector_polynomial, substitutions):
    return vector(R, [entry.subs(substitutions) for entry in vector_polynomial])


assert substitute_vector(leading_rate_vector, {c: 1}) == Omega2 * channel_A
assert substitute_vector(leading_rate_vector, {c: -1}) == Omega2 * channel_B
assert substitute_vector(leading_rate_vector, {c: 0}) == (
    Omega2 * (channel_A + channel_B) / 2
)

output_path = Path(__file__).resolve().parent / "_out" / "177_closure_phase_channel_lift.json"
output_path.parent.mkdir(parents=True, exist_ok=True)
payload = {
    "receipt": "177_closure_phase_channel_lift",
    "checks": "exact",
    "U1_radial_mass_squared": str(radial_mass_squared),
    "U1_phase_curvature": str(phase_curvature_U1),
    "generic_Z2_anisotropy": "kappa*rho^2*sin(chi)^2",
    "generic_Z2_phase_mass_squared": str(generic_phase_mass_squared),
    "flat_Z2_anisotropy": "kappa*rho^4*sin(chi)^4",
    "flat_Z2_phase_curvature": str(flat_phase_curvature),
    "flat_Z2_first_nonzero_angular_derivative": {
        "order": int(4),
        "value": str(flat_phase_fourth),
    },
    "candidate_rate_partition": {
        "omega1_squared": "Omega^2*(1+c)/2",
        "omega2_squared": "Omega^2*(1-c)/2",
        "c": "cos(chi-chi0)",
        "total": "Omega^2",
    },
    "endpoint_map_up_to_channel_swap": {
        "c=+1": "channel_A",
        "c=-1": "channel_B",
        "c=0": "equal raw amplitudes",
    },
    "interpretation_boundary": (
        "A generic two-channel anisotropy lifts the Goldstone.  Keeping zero "
        "quadratic phase mass requires exact U(1), which does not select the "
        "channels, or an additional quartic-flatness condition.  The displayed "
        "rate partition is a candidate complex-time lift, not operator-selected."
    ),
}
output_path.write_text(json.dumps(payload, indent=2) + "\n")

print("177_closure_phase_channel_lift: exact checks passed")
print("U(1) hat: radial mass^2 =", radial_mass_squared,
      "; phase curvature =", phase_curvature_U1)
print("generic Z2 phase mass^2 =", generic_phase_mass_squared)
print("quartically flat Z2: phase curvature =", flat_phase_curvature,
      "; fourth derivative =", flat_phase_fourth)
print("rate partition: omega1^2 =", omega1_squared,
      "; omega2^2 =", omega2_squared)
print("endpoint map: c=+1 -> A, c=-1 -> B, c=0 -> equal raw amplitudes")
print("Interpretation boundary: channel selection and exact Goldstone masslessness")
print("cannot both follow from a generic angular anisotropy.")
print("JSON:", output_path)
