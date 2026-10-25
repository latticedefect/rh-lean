import json

import sympy as sp


checks = {}


def verify(name, expression):
    checks[name] = sp.simplify(expression) == 0
    if not checks[name]:
        raise AssertionError(name)


auxiliary, response, integration_variable = sp.symbols(
    "auxiliary response integration_variable", real=True
)
metric = sp.symbols("metric", positive=True)
action = metric * (auxiliary * response - auxiliary**2 / 2)
verify("stationary_auxiliary", sp.diff(action, auxiliary).subs(auxiliary, response))
verify(
    "negative_real_auxiliary_hessian",
    sp.diff(action, auxiliary, 2) + metric,
)
verify(
    "completed_auxiliary_square",
    action - metric * response**2 / 2
    + metric * (auxiliary - response)**2 / 2,
)
verify(
    "imaginary_contour_action",
    action.subs(auxiliary, sp.I * integration_variable)
    - metric * integration_variable**2 / 2
    - sp.I * metric * integration_variable * response,
)
fourier_gaussian = sp.integrate(
    sp.exp(-metric * integration_variable**2 / 2)
    * sp.cos(metric * integration_variable * response),
    (integration_variable, -sp.oo, sp.oo),
)
verify(
    "convergent_fourier_gaussian",
    fourier_gaussian
    - sp.sqrt(2 * sp.pi / metric) * sp.exp(-metric * response**2 / 2),
)
coupling = sp.symbols("coupling", real=True)
candidate = sp.Rational(3, 2) - coupling / 2 + 3 * coupling**2 / 8
exponential = (
    sp.Rational(3, 2) - coupling / 2
    + 7 * coupling**2 / 8 - coupling**3 / 8
)
verify(
    "quartic_difference_not_only_higher_order",
    (exponential - candidate).coeff(coupling, 2) - sp.Rational(1, 2),
)
gravity, number_density, scale = sp.symbols(
    "gravity number_density scale", positive=True
)
kappa = 8 * sp.pi * gravity
spin_squared = number_density**2 / (8 * scale**6)
verify(
    "natural_unit_spin_coefficient",
    -kappa * spin_squared / 4
    + kappa * number_density**2 / (32 * scale**6),
)
expansion, shear_first, shear_second = sp.symbols(
    "expansion shear_first shear_second", real=True
)
shear_matrix = sp.diag(shear_first, shear_second, -shear_first - shear_second)
momentum = scale**3 * (shear_matrix - 2 * expansion * sp.eye(3))
verify(
    "finite_volume_tensor_momentum_norm",
    sp.trace(momentum.T * momentum)
    - scale**6 * (sp.trace(shear_matrix.T * shear_matrix) + 12 * expansion**2),
)
shear_charge = sp.symbols("shear_charge", real=True)
verify(
    "conserved_shear_not_suppressed_at_floor",
    (scale**6 * sp.trace(shear_matrix.T * shear_matrix)).subs(
        {shear_first: shear_charge / scale**3,
         shear_second: -shear_charge / scale**3}
    ) - 2 * shear_charge**2,
)
print(json.dumps({
    "checks": checks,
    "checks_passed": sum(checks.values()),
    "checks_total": len(checks),
    "scope": (
        "Auxiliary-contour algebra and normalization, coefficient comparison, "
        "natural-unit spin-fluid substitution, and tensor boundary controls. "
        "No interacting Ward identity or microscopic source derivation."
    ),
}, indent=2))
