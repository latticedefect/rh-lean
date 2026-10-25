"""Boundary-floor, BTZ integer-limit and corner-row audit, 2026-09-08."""

import json

import mpmath as mp
import sympy as sp
from sage.all import CyclotomicField, QQ, matrix, vector


checks = {}


def check(name, condition):
    checks[name] = bool(condition)
    if not checks[name]:
        raise AssertionError(name)


def zero(name, expression):
    check(name, sp.simplify(expression) == 0)


time = sp.symbols("time", real=True)
coupling, dust, spin, radiation, vacuum, scale = sp.symbols(
    "coupling dust spin radiation vacuum scale", positive=True
)
volume = spin / dust + sp.Rational(9, 4) * coupling * dust * time**2
hubble = sp.diff(volume, time) / (3 * volume)
hubble_dot = sp.diff(hubble, time)
zero("dust_full_friedmann_solution", hubble**2 - coupling * (dust / volume - spin / volume**2))
zero("dust_acceleration_equation", hubble_dot + hubble**2 - coupling * (-dust / (2 * volume) + 2 * spin / volume**2))
zero("dust_boundary_density", hubble * volume - sp.Rational(3, 2) * coupling * dust * time)
zero("dust_boundary_momentum_vanishes", (hubble * volume).subs(time, 0))
zero("dust_bounce_acceleration", hubble_dot.subs(time, 0) - sp.Rational(3, 2) * coupling * dust**2 / spin)
zero("dust_even_volume", volume.subs(time, -time) - volume)
zero("dust_ricci_at_bounce", (6 * (hubble_dot + 2 * hubble**2)).subs(time, 0) - 9 * coupling * dust**2 / spin)

general_hubble_squared = coupling * (dust / scale**3 + radiation / scale**4 - spin / scale**6) + vacuum / 3
balance = dust * scale**3 + radiation * scale**2 + vacuum * scale**6 / (3 * coupling)
zero("flat_root_balance", general_hubble_squared * scale**6 / coupling - (balance - spin))
zero("flat_balance_derivative", sp.diff(balance, scale) - (3 * dust * scale**2 + 2 * radiation * scale + 2 * vacuum * scale**5 / coupling))
general_hubble_dot = scale * sp.diff(general_hubble_squared, scale) / 2
zero(
    "flat_general_bounce_acceleration",
    general_hubble_dot.subs(spin, balance)
    - (sp.Rational(3, 2) * coupling * dust / scale**3 + coupling * radiation / scale**4 + vacuum),
)
zero("radiation_only_root", (coupling * (radiation / scale**4 - spin / scale**6)).subs(spin, radiation * scale**2))
zero("flat_positive_density_no_floor", general_hubble_squared.subs(spin, 0) - (coupling * dust / scale**3 + coupling * radiation / scale**4 + vacuum / 3))
zero("mixed_example_root", general_hubble_squared.subs({coupling: 1, dust: 1, radiation: 2, vacuum: 3, spin: 4, scale: 1}))
zero("mixed_example_acceleration", general_hubble_dot.subs({coupling: 1, dust: 1, radiation: 2, vacuum: 3, spin: 4, scale: 1}) - sp.Rational(13, 2))

curvature, vacuum_density, radiation_density, squared_scale = sp.symbols(
    "curvature vacuum_density radiation_density squared_scale", positive=True
)
closed_hubble_squared = (radiation_density / squared_scale**2 + vacuum_density) / 3 - curvature / squared_scale
closed_hubble_dot = squared_scale * sp.diff(closed_hubble_squared, squared_scale)
closed_example = {curvature: 1, vacuum_density: 1, radiation_density: 2, squared_scale: 2}
zero("positive_curvature_example_root", closed_hubble_squared.subs(closed_example))
zero("positive_curvature_example_acceleration", closed_hubble_dot.subs(closed_example) - sp.Rational(1, 6))

shear, boundary_volume = sp.symbols("shear boundary_volume", positive=True)
extrinsic = sp.diag(shear, -shear, 0)
momentum = boundary_volume * (extrinsic - sp.trace(extrinsic) * sp.eye(3))
zero("anisotropic_mean_expansion_zero", sp.trace(extrinsic))
zero("anisotropic_boundary_obstruction", sp.trace(momentum.T * momentum) - 2 * shear**2 * boundary_volume**2)

golden = (1 + sp.sqrt(5)) / 2
zero("golden_conjugation", (1 / golden).subs(sp.sqrt(5), -sp.sqrt(5)) + golden)
zero("golden_cosine_72", 2 * sp.cos(2 * sp.pi / 5) - 1 / golden)
zero("golden_cosine_144", 2 * sp.cos(4 * sp.pi / 5) + golden)
phase = sp.symbols("phase", real=True)
phase_matrix = sp.Matrix([[sp.exp(sp.I * phase), sp.exp(-sp.I * phase)],
                         [sp.exp(-sp.I * phase), sp.exp(sp.I * phase)]])
check(
    "banner_symmetric_eigenvector",
    (phase_matrix * sp.Matrix([1, 1]) - 2 * sp.cos(phase) * sp.Matrix([1, 1])).applyfunc(sp.simplify) == sp.zeros(2, 1),
)
check(
    "banner_antisymmetric_eigenvector",
    (phase_matrix * sp.Matrix([1, -1]) - 2 * sp.I * sp.sin(phase) * sp.Matrix([1, -1])).applyfunc(sp.simplify) == sp.zeros(2, 1),
)
for label, angle in [("72", 2 * sp.pi / 5), ("144", 4 * sp.pi / 5)]:
    check("other_banner_eigenvalue_not_real_" + label, sp.sin(angle).is_positive)

real_part, imaginary_part, width = sp.symbols("real_part imaginary_part width", positive=True)
green_real = real_part / (real_part**2 + imaginary_part**2)
green_imag = imaginary_part / (real_part**2 + imaginary_part**2)
phase_sine_double = 2 * real_part * imaginary_part / (real_part**2 + imaginary_part**2)
phase_cosine_double = (imaginary_part**2 - real_part**2) / (real_part**2 + imaginary_part**2)
van_vleck = -green_imag / phase_sine_double
action_curvature = green_real + phase_cosine_double * green_imag / phase_sine_double
zero("btz_dimension_two_van_vleck", van_vleck + 1 / (2 * real_part))
zero("btz_dimension_two_action_curvature", action_curvature - 1 / (2 * real_part))
real_chi = van_vleck**2 * width**2 / (1 + action_curvature**2 * width**4)
zero("btz_dimension_two_gaussian_width", real_chi - width**2 / (4 * real_part**2 + width**4))
zero("btz_dimension_two_real_component_variance", 1 / (4 * real_chi) - (real_part**2 / width**2 + width**2 / 4))

mp.mp.dps = 80
numerical_checks = []
for depth in [10, 30, 100]:
    frequency = mp.mpf(1)
    packet_width = mp.mpf("0.2")
    for dimension_text in ["1.9999", "2", "2.0001"]:
        dimension = mp.mpf(dimension_text)
        inverse_green = (
            depth - mp.euler - mp.re(mp.digamma((dimension + 1j * frequency) / 2))
            - 0.5j * mp.pi * mp.coth(mp.pi * (frequency + 1j * dimension) / 2)
        )
        green = 1 / inverse_green
        exterior = (
            mp.power(2, 1j * frequency) * mp.gamma(dimension - 1) * mp.gamma(1 - 1j * frequency)
            / mp.gamma((dimension - 1j * frequency) / 2)**2
        )
        interior = (
            mp.power(2, 1 - 1j * frequency) * mp.gamma(1 + 1j * frequency)
            / (mp.gamma((2 - dimension + 1j * frequency) / 2)
               * mp.gamma((dimension + 1j * frequency) / 2)) * inverse_green
        )
        measured_phase = mp.arg(exterior * interior)
        measured_van_vleck = -mp.im(green) / mp.sin(2 * measured_phase)
        measured_curvature = mp.re(green) + mp.cot(2 * measured_phase) * mp.im(green)
        measured_chi = measured_van_vleck**2 * packet_width**2 / (1 + measured_curvature**2 * packet_width**4)
        check("btz_positive_width_" + str(depth) + "_" + dimension_text, measured_chi > 0 and mp.isfinite(measured_chi))
        if dimension == 2:
            shifted_depth = depth - mp.euler - mp.re(mp.digamma(1 + 0.5j * frequency))
            expected_chi = packet_width**2 / (4 * shifted_depth**2 + packet_width**4)
            check("btz_gamma_reconstruction_" + str(depth), abs(measured_chi / expected_chi - 1) < mp.mpf("1e-65"))
        numerical_checks.append({
            "depth": depth, "dimension": dimension_text,
            "real_chi": mp.nstr(measured_chi, 30),
            "real_component_variance": mp.nstr(1 / (4 * measured_chi), 30),
        })

cyclotomic = CyclotomicField(12)
root = cyclotomic.gen()
imaginary_unit = root**3
cube_root = root**4
digits = vector(QQ, [1, -2, 16, -8, -97, 113, 35, -26])
constraint = matrix(QQ, [
    [1, 1, 1, 1, 1, 1, 1, 1], [-1, 1, -1, 1, -1, 1, -1, 1],
    [1, 2, 3, 4, 5, 6, 7, 8], [1, -2, 3, -4, 5, -6, 7, -8],
    [0, -1, 0, 1, 0, -1, 0, 1], [1, 0, -1, 0, 1, 0, -1, 0],
    [1, 0, 0, 1, 0, 0, 1, 0], [0, 1, 0, 0, 1, 0, 0, 1],
])
rhs = vector(QQ, [32, 122, 243, -625, -145, -147, 28, -125])
check("digit_determinant", constraint.det() == -768)
check("digit_rhs", constraint * digits == rhs)


def character(index):
    return vector(cyclotomic, [root**(index * slot) for slot in range(1, 9)])


expected_rows = [
    character(0), character(6),
    vector(cyclotomic, list(range(1, 9))),
    vector(cyclotomic, [-slot * root**(6 * slot) for slot in range(1, 9)]),
    (character(3) + character(9)) / 2,
    (character(3) - character(9)) / (2 * imaginary_unit),
    (character(0) + cube_root**-1 * character(4) + cube_root**-2 * character(8)) / 3,
    (character(0) + cube_root**-2 * character(4) + cube_root**-4 * character(8)) / 3,
]
for index, expected in enumerate(expected_rows):
    check("digit_row_" + str(index + 1), vector(cyclotomic, constraint.row(index)) == expected)
check("time_characters_annihilate_order_three", all((index in [0, 3, 6, 9]) == (root**(8 * index) == 1) for index in range(12)))
check("space_characters_annihilate_order_four", all((index in [0, 4, 8]) == (root**(9 * index) == 1) for index in range(12)))
row_totals = [sum(digits[slot - 1] for slot in range(1, 9) if slot % 4 == residue) for residue in range(4)]
column_totals = [sum(digits[slot - 1] for slot in range(1, 9) if slot % 3 == residue) for residue in range(3)]
check("digit_crt_row_totals", row_totals == [-34, -96, 111, 51])
check("digit_crt_column_totals", column_totals == [129, 28, -125])
check("digit_wick_square_parity", all(imaginary_unit**(2 * slot) == (-1)**slot for slot in range(1, 9)))

print(json.dumps({
    "receipt": "172_boundary_floor_banner_audit",
    "checks_passed": sum(checks.values()),
    "exact_checks": len(checks) - len(numerical_checks) - 3,
    "numerical_checks": len(numerical_checks) + 3,
    "checks": checks,
    "btz_gamma_reconstruction": numerical_checks,
    "scope": {
        "floor": "Conditional effective Einstein-fluid model; no Brandt-derived stress tensor.",
        "boundary": "Gravitational coframe condition; matter boundary data and boundary selection separate.",
        "btz": "Near-singularity coefficients retaining finite digamma terms, not a full finite-radius hypergeometric evolution.",
        "digits": "Existing row decomposition verified; right-hand-side selection not derived.",
    },
}, indent=2))
