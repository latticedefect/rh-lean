"""Exact scale-factor quartic versus its degree-two quotient, 2026-09-08."""

import json

from sage.all import EllipticCurve, GF, PolynomialRing, QQ


checks = {}


def check(name, condition):
    checks[name] = bool(condition)
    if not checks[name]:
        raise AssertionError(name)


parameter_ring = PolynomialRing(QQ, "parameter")
parameter_field = parameter_ring.fraction_field()
parameter = parameter_field.gen()
cosmological_parameter = (1 + parameter)**2 / parameter
quotient = EllipticCurve(
    parameter_field, [0, -(1 + parameter), 0, parameter, 0]
)
full = EllipticCurve(
    parameter_field, [0, 2 * (1 + parameter), 0, (1 - parameter)**2, 0]
)
full_j = 16 * (cosmological_parameter + 12)**3 / (cosmological_parameter - 4)**2
quotient_j = 256 * (cosmological_parameter - 3)**3 / (cosmological_parameter - 4)
check("full_weierstrass_j", full.j_invariant() == full_j)
check("quotient_weierstrass_j", quotient.j_invariant() == quotient_j)
check("generic_curves_not_isomorphic", full_j != quotient_j)

kernel_ring = PolynomialRing(parameter_field, "kernel")
isogeny = quotient.isogeny(kernel_ring.gen())
check("isogeny_degree_two", isogeny.degree() == 2)
check("isogeny_codomain_j", isogeny.codomain().j_invariant() == full_j)

quartic_ring = PolynomialRing(parameter_field, ["coordinate", "velocity"])
coordinate, velocity = quartic_ring.gens()
quartic_relation = velocity**2 - (1 - coordinate**2) * (1 - parameter * coordinate**2)
quotient_relation = (parameter * coordinate * velocity)**2 - (
    (parameter * coordinate**2)
    * (parameter * coordinate**2 - 1)
    * (parameter * coordinate**2 - parameter)
)
check("degree_two_quotient_map", quotient_relation == parameter**2 * coordinate**2 * quartic_relation)

birational_coordinate = 2 * (velocity + 1) - (1 + parameter) * coordinate**2
full_relation_cleared = (
    4 * birational_coordinate**2
    - birational_coordinate**3
    - 2 * (1 + parameter) * birational_coordinate**2 * coordinate**2
    - (1 - parameter)**2 * birational_coordinate * coordinate**4
)
check("quartic_birational_to_full", full_relation_cleared.reduce([quartic_relation]) == 0)

quartic_invariant = parameter**2 + 14 * parameter + 1
quartic_covariant = 2 * (1 + parameter) * (parameter**2 - 34 * parameter + 1)
check(
    "binary_quartic_j_independent",
    6912 * quartic_invariant**3 / (4 * quartic_invariant**3 - quartic_covariant**2) == full_j,
)
modular_relation = (
    full_j**3 + quotient_j**3 - full_j**2 * quotient_j**2
    + 1488 * (full_j**2 * quotient_j + full_j * quotient_j**2)
    - 162000 * (full_j**2 + quotient_j**2)
    + 40773375 * full_j * quotient_j
    + 8748000000 * (full_j + quotient_j) - 157464000000000
)
check("classical_modular_polynomial_level_two", modular_relation == 0)

cosmology_ring = PolynomialRing(QQ, "cosmology")
cosmology = cosmology_ring.gen()
check("full_zero_only_negative_twelve", 16 * (cosmology + 12)**3 == 16 * (cosmology - (-12))**3)
check("full_1728_parameters", 16 * (cosmology + 12)**3 - 1728 * (cosmology - 4)**2 == 16 * cosmology * (cosmology - 36)**2)

samples = []
finite_field = GF(167)
for value, expected_full, expected_quotient in [
    (QQ(0), 1728, 1728),
    (QQ(3), 54000, 0),
    (QQ(63) / 16, 16581375, -3375),
    (QQ(8), 8000, 8000),
    (QQ(36), 1728, 287496),
    (QQ(5), 78608, 2048),
]:
    measured_full = 16 * (value + 12)**3 / (value - 4)**2
    measured_quotient = 256 * (value - 3)**3 / (value - 4)
    check("full_j_at_" + str(value), measured_full == expected_full)
    check("quotient_j_at_" + str(value), measured_quotient == expected_quotient)
    full_reduction = finite_field(measured_full)
    quotient_reduction = finite_field(measured_quotient)
    full_supersingular = EllipticCurve(finite_field, j=full_reduction).is_supersingular()
    quotient_supersingular = EllipticCurve(finite_field, j=quotient_reduction).is_supersingular()
    check("supersingularity_agrees_at_" + str(value), full_supersingular == quotient_supersingular)
    samples.append({
        "x": str(value),
        "j_full": str(measured_full),
        "j_quotient": str(measured_quotient),
        "full_mod_167": int(full_reduction),
        "quotient_mod_167": int(quotient_reduction),
        "supersingular": bool(full_supersingular),
    })

print(json.dumps({
    "receipt": "171_scale_factor_torus_and_quotient",
    "checks_passed": sum(checks.values()),
    "checks": checks,
    "full_j_of_x": "16*(x+12)^3/(x-4)^2",
    "quotient_j_of_x": "256*(x-3)^3/(x-4)",
    "samples": samples,
    "scope": "Smooth curves, m not 0 or 1; physical range x>=0 with x!=4, lambda*r>0.",
}, indent=2))
