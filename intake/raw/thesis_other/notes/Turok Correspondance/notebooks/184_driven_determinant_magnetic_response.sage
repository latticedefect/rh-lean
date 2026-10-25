from sage.all import *
import json
from pathlib import Path

directory = Path(__file__).resolve().parent
output_directory = directory / "_out"
output_directory.mkdir(exist_ok=True)
checks = []
module = BrandtModule(167)
brandt = matrix(QQ, module.hecke_matrix(2))
involution = matrix(QQ, module.hecke_matrix(167))
dimension = brandt.nrows()
identity = identity_matrix(QQ, dimension)
laplacian = 3 * identity - brandt
metric = diagonal_matrix(QQ, [1 / QQ(weight) for weight in module.monodromy_weights()])
polynomial_ring = PolynomialRing(QQ, "u")
fugacity = polynomial_ring.gen()
fraction_field = polynomial_ring.fraction_field()
real_field = RealField(400)
series_ring = PowerSeriesRing(QQ, "u", default_prec=9)
pair_first = diagonal_matrix(QQ, [0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0])
pair_second = diagonal_matrix(QQ, [0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0])
drives = {"locked": pair_first + pair_second, "pair_first": pair_first,
          "pair_second": pair_second, "opposed": pair_first - pair_second}


def check(name, condition):
    checks.append({"name": name, "passed": bool(condition)})
    assert condition, name


def determinant_polynomial(operator):
    return polynomial_ring(list(reversed(operator.charpoly().list())))


def series_of(rational):
    return (series_ring(rational.numerator()) / series_ring(rational.denominator())).add_bigoh(9)


baseline = determinant_polynomial(brandt)
check("Brandt metric symmetry", metric * brandt == brandt.transpose() * metric)
check("involution is metric orthogonal", involution.transpose() * metric * involution == metric)
check("involution commutes with Brandt", involution * brandt == brandt * involution)
check("nonnegative row sum three", min(brandt.list()) >= 0 and all(sum(row) == 3 for row in brandt.rows()))
check("Laplacian has zero-energy photon", laplacian * vector(QQ, [1] * dimension) == 0)
coefficients = {}
for name, drive in drives.items():
    check(f"{name}: self-adjoint drive", metric * drive == drive.transpose() * metric)
    check(f"{name}: odd under involution", involution * drive * involution == -drive)
    hamiltonian = laplacian - drive
    physical_kernel = (1 - 3 * fugacity) * identity + fugacity * hamiltonian
    check(f"{name}: shifted Laplacian kernel equals magnetic kernel",
          physical_kernel == identity - fugacity * (brandt + drive))
    check(f"{name}: changing drive sign preserves magnetic determinant",
          determinant_polynomial(brandt + drive) == determinant_polynomial(brandt - drive))
    at_one = determinant_polynomial(brandt + drive)
    at_two = determinant_polynomial(brandt + 2 * drive)
    fourth = (at_two - baseline - 4 * (at_one - baseline)) / 12
    second = at_one - baseline - fourth
    for rate in [-3, -2, -1, 0, 1, 2, 3]:
        check(f"{name}: exact determinant at rate {rate}",
              determinant_polynomial(brandt + rate * drive) == baseline + rate**2 * second + rate**4 * fourth)
    logarithmic_second = fraction_field(second / baseline)
    response_second = -fugacity * logarithmic_second.derivative()
    logarithmic_fourth = fraction_field(fourth / baseline) - logarithmic_second**2 / 2
    response_fourth = -fugacity * logarithmic_fourth.derivative()
    check(f"{name}: leading response coefficient", series_of(response_second)[2] == (drive**2).trace())
    check(f"{name}: no linear fugacity response", series_of(response_second)[0] == series_of(response_second)[1] == 0)
    coefficients[name] = {"second": second, "fourth": fourth,
                          "response_second": response_second, "response_fourth": response_fourth}

locked = coefficients["locked"]
check("full Hamiltonian determinant recovered at u=1/3",
      baseline(QQ(1)/3) == 0 and
      3**dimension * locked["second"](QQ(1)/3) == -36 * 165 and
      3**dimension * locked["fourth"](QQ(1)/3) == 36 * 29)
mixed_second = (locked["response_second"] - coefficients["pair_first"]["response_second"]
                - coefficients["pair_second"]["response_second"]) / 2
check("opposed drive reverses mixed susceptibility",
      coefficients["opposed"]["response_second"] == coefficients["pair_first"]["response_second"]
      + coefficients["pair_second"]["response_second"] - 2 * mixed_second)
check("no mixed rate term at leading u squared", series_of(mixed_second)[2] == 0)

probe_fugacity = QQ(1)/1000
resolvent = (identity - probe_fugacity * brandt).inverse()
for name, drive in drives.items():
    direct_second = -probe_fugacity**2 * (resolvent * drive * resolvent * drive).trace() / 2
    check(f"{name}: log determinant susceptibility from matrix inverse",
          direct_second == coefficients[name]["second"](probe_fugacity) / baseline(probe_fugacity))
    kernel_positive = identity - probe_fugacity * (brandt + drive)
    kernel_negative = identity - probe_fugacity * (brandt - drive)
    inverse_positive = kernel_positive.inverse()
    inverse_negative = kernel_negative.inverse()
    check(f"{name}: conjugate inverse traces equal", inverse_positive.trace() == inverse_negative.trace())
    check(f"{name}: inverse convexity sign at exact probe", inverse_positive.trace() > resolvent.trace())
    probe_polynomial = baseline + coefficients[name]["second"] + coefficients[name]["fourth"]
    direct_response = inverse_positive.trace() - resolvent.trace()
    polynomial_response = -probe_fugacity * (probe_polynomial.derivative()(probe_fugacity) / probe_polynomial(probe_fugacity)
                                            - baseline.derivative()(probe_fugacity) / baseline(probe_fugacity))
    check(f"{name}: exact trace and log derivative responses agree", direct_response == polynomial_response)

audit = json.loads((output_directory / "183_magnetic_moment_input_audit.json").read_text())
rates_squared = [("unit normalization control", QQ(1)), ("existing full-graph critical rate", QQ(165)/29)]
comparison_rows = []
for source in audit["rows"]:
    value = real_field(source["root"])
    source_delta = QQ(source["delta"])
    for label, rate_squared in rates_squared:
        driven_polynomial = baseline + rate_squared * locked["second"] + rate_squared**2 * locked["fourth"]
        delta_response = -value * (driven_polynomial.derivative()(value) / driven_polynomial(value)
                                   - baseline.derivative()(value) / baseline(value))
        lower_kernel_bound = 1 - value * (3 + real_field(rate_squared).sqrt())
        check(f"{source['name']} {label}: kernel safely positive", lower_kernel_bound > real_field("0.99"))
        check(f"{source['name']} {label}: induced source positive", delta_response > 0)
        comparison_rows.append({"probe_name": source["name"], "probe_level": source["level"],
                                "operator_level": 167, "fugacity": str(value),
                                "rate_label": label, "rate_squared": str(rate_squared),
                                "induced_response": str(delta_response),
                                "quadratic_approximation": str(rate_squared * locked["response_second"](value)),
                                "source_delta": str(source_delta),
                                "ratio_to_source_magnitude": str(delta_response / abs(source_delta)) if source_delta else None,
                                "kernel_lower_bound": str(lower_kernel_bound)})

small_rate = real_field(1) / 10000
probe = real_field("0.0012")
small_polynomial = baseline + small_rate**2 * locked["second"] + small_rate**4 * locked["fourth"]
small_response = -probe * (small_polynomial.derivative()(probe) / small_polynomial(probe)
                          - baseline.derivative()(probe) / baseline(probe))
check("small-rate response matches susceptibility",
      abs(small_response / small_rate**2 / locked["response_second"](probe) - 1) < real_field("1e-12"))


def root_at(rate_squared, precision):
    field = RealField(precision)
    coupling = 288 * field.pi() * field("137.035999084")
    polynomial = baseline + rate_squared * locked["second"] + rate_squared**2 * locked["fourth"]
    derivative = polynomial.derivative()
    value = 144 / coupling
    for iteration in range(200):
        response = -value * derivative(value) / polynomial(value)
        updated = (144 + response) / coupling
        if abs(updated - value) < field(2)**(-precision + 30):
            value = updated
            break
        value = updated
    else:
        raise AssertionError("root iteration did not converge")
    assert abs(coupling * value - 144 + value * derivative(value) / polynomial(value)) < field(2)**(-precision + 50)
    return value


root_rows = []
baseline_root = root_at(QQ(0), 400)
for label, rate_squared in [("no drive", QQ(0))] + rates_squared:
    root = root_at(rate_squared, 400)
    check(f"{label}: 240/400 bit roots agree", abs(root - real_field(root_at(rate_squared, 240))) < real_field(2)**(-205))
    if rate_squared:
        check(f"{label}: root shifts upward", root > baseline_root)
    root_rows.append({"rate_label": label, "rate_squared": str(rate_squared),
                      "level_167_zero_source_root": str(root), "shift_from_no_drive": str(root - baseline_root)})

check("fixed-rate shift starts at Schwinger-variable order three",
      (drives["locked"]**2).trace() / QQ(144) == QQ(1)/36)
payload = {"author": "Tom Blackburn (scientific construction)",
           "scope": "Level-167 drive response; lepton roots used only as scale probes; no fitted rate",
           "dynamical_hamiltonian": "H = L - omega Q, L = 3I - B",
           "magnetic_kernel": "K = (1-3u)I + uH = I - u(B + omega Q)",
           "operator_correction": "Do not replace I-uB by I-uL at unchanged fugacity. The drive sign changes under the correct conversion but W conjugacy leaves the determinant response unchanged.",
           "baseline_polynomial": str(baseline),
           "locked_second_polynomial": str(locked["second"]),
           "locked_fourth_polynomial": str(locked["fourth"]),
           "locked_second_factorization": str(locked["second"].factor()),
           "locked_fourth_factorization": str(locked["fourth"].factor()),
           "quadratic_response": str(locked["response_second"]),
           "quadratic_response_series": str(series_of(locked["response_second"])),
           "quartic_response_series": str(series_of(locked["response_fourth"])),
           "mixed_quadratic_response_series": str(series_of(mixed_second)),
           "pair_first_quadratic_response_series": str(series_of(coefficients["pair_first"]["response_second"])),
           "pair_second_quadratic_response_series": str(series_of(coefficients["pair_second"]["response_second"])),
           "comparisons": comparison_rows, "zero_source_root_controls": root_rows,
           "checks": checks, "passed": len(checks), "lean_status": "New identities not ported"}
(output_directory / "184_driven_determinant_magnetic_response.json").write_text(json.dumps(payload, indent=2) + "\n")
report = [f"Passed {len(checks)} checks; no fitted drive rate.",
          "P2 = " + payload["locked_second_factorization"], "P4 = " + payload["locked_fourth_factorization"],
          "quadratic response = " + payload["quadratic_response_series"],
          "mixed response = " + payload["mixed_quadratic_response_series"]]
for row in comparison_rows:
    report.append(f"{row['probe_name']} probe, {row['rate_label']}: induced={RealField(70)(row['induced_response'])}, source={RealField(70)(QQ(row['source_delta']))}, fraction={row['ratio_to_source_magnitude']}")
for row in root_rows:
    report.append(f"level-167 root, {row['rate_label']}: {RealField(130)(row['level_167_zero_source_root'])}; shift={RealField(70)(row['shift_from_no_drive'])}")
(output_directory / "184_driven_determinant_magnetic_response.txt").write_text("\n".join(report) + "\n")
print("\n".join(report))
