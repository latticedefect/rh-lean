from sage.all import *
import json
from pathlib import Path

output_directory = Path(__file__).resolve().parent / "_out"
output_directory.mkdir(exist_ok=True)
checks = []
rows = []
digits_by_level = {
    197: [-53, 97, 60, 87, 52, 14, -45, 94],
    263: [134, -85, 19, 6, 59, 90, -70, 9],
    349: [0] * 8,
}
names = {197: "electron", 263: "muon", 349: "tau"}
targets = {197: ["0.00115965218128"],
           263: ["0.00116592059", "0.00116592061"], 349: []}
polynomial_ring = PolynomialRing(QQ, "u")
variable = polynomial_ring.gen()
source_ring = PolynomialRing(QQ, "source")
source = source_ring.gen()
formal_ring = PolynomialRing(source_ring, "u")
formal_variable = formal_ring.gen()


def check(name, condition):
    checks.append({"name": name, "passed": bool(condition)})
    assert condition, name


def digit_sum(digits):
    return sum(QQ(digit) / QQ(240)**(index + 1)
               for index, digit in enumerate(digits))


def solve(polynomial, delta, precision):
    real_field = RealField(precision)
    alpha_inverse = real_field("137.035999084")
    coupling = 288 * real_field.pi() * alpha_inverse
    schwinger = 144 / coupling
    derivative = polynomial.derivative()

    def occupation(value):
        return -value * derivative(value) / polynomial(value)

    def fixed_map(value):
        return (144 + real_field(delta) + occupation(value)) / coupling

    root = schwinger
    tolerance = real_field(2)**(-precision + 30)
    for iteration in range(200):
        next_root = fixed_map(root)
        if abs(next_root - root) < tolerance:
            root = next_root
            break
        root = next_root
    else:
        raise AssertionError("Fixed-point iteration did not converge")
    residual = root * derivative(root) + (coupling * root - 144 - delta) * polynomial(root)
    assert abs(residual) < real_field(2)**(-precision + 50)
    return real_field, coupling, schwinger, root, occupation, fixed_map, residual


vacuum = BrandtModule(167).hecke_matrix(2)
check("vacuum fourth trace minus cavity equals 134", (vacuum**4).trace() - 144 == 134)

for level, digits in digits_by_level.items():
    matrix = BrandtModule(level).hecke_matrix(2)
    dimension = matrix.nrows()
    characteristic = polynomial_ring(matrix.charpoly().list())
    polynomial = polynomial_ring(list(reversed(characteristic.list())))
    delta = digit_sum(digits)
    check(f"{level}: nonnegative matrix with row sum three",
          min(matrix.list()) >= 0 and all(sum(row) == 3 for row in matrix.rows()))
    check(f"{level}: determinant has full degree", polynomial.degree() == dimension)
    check(f"{level}: determinant constant is one", polynomial[0] == 1)
    check(f"{level}: Perron factor retained", polynomial(QQ(1)/3) == 0)
    formal_polynomial = (formal_variable * formal_ring(polynomial.derivative())
                         + (source * formal_variable - 144 - delta) * formal_ring(polynomial))
    check(f"{level}: closure degree is H plus one", formal_polynomial.degree() == dimension + 1)
    if level == 197:
        check("electron leading digit is minus its second trace", -(matrix**2).trace() == digits[0])
    low_precision = solve(polynomial, delta, 320)[3]
    real_field, coupling, schwinger, root, occupation, fixed_map, residual = solve(polynomial, delta, 900)
    check(f"{level}: 320 and 900 bit roots agree", abs(root - real_field(low_precision)) < real_field(2)**(-285))
    lower = schwinger * real_field("0.99")
    upper = schwinger * real_field("1.01")
    derivative_bound = (3 * dimension / (1 - 3 * upper)**2) / coupling
    check(f"{level}: interval lies below determinant poles", 0 < lower < upper < real_field(1)/3)
    check(f"{level}: map endpoints lie in interval", lower < fixed_map(lower) < fixed_map(upper) < upper)
    check(f"{level}: conservative contraction bound", 0 < derivative_bound < real_field("0.001"))
    check(f"{level}: Schwinger is not the root", abs(fixed_map(schwinger) - schwinger) > real_field("1e-10"))
    log_derivative_prime = ((polynomial.derivative(2)(root) * polynomial(root)
                            - polynomial.derivative()(root)**2) / polynomial(root)**2)
    action_curvature = log_derivative_prime + (144 + delta) / root**2
    check(f"{level}: action stationary", abs(residual / (root * polynomial(root))) < real_field(2)**(-830))
    check(f"{level}: action local minimum", action_curvature > 0)
    required_source_rows = []
    for target_text in targets[level]:
        target = real_field(target_text)
        required_delta = coupling * target - 144 - occupation(target)
        remainder = required_delta
        recovered_digits = []
        for index in range(8):
            scaled = remainder * 240
            digit = scaled.round()
            recovered_digits.append(int(digit))
            remainder = scaled - digit
        prefix = 0
        for supplied, recovered in zip(digits, recovered_digits):
            if supplied != recovered:
                break
            prefix += 1
        reconstructed = digit_sum(recovered_digits)
        check(f"{level}: reverse encoding tail bound at {target_text}",
              abs(required_delta - reconstructed) <= real_field(1) / (2 * real_field(240)**8))
        required_source_rows.append({"target": target_text,
                                    "root_minus_target": str(root - target),
                                    "required_delta": str(required_delta),
                                    "supplied_minus_required_delta": str(delta - required_delta),
                                    "rounded_digits": recovered_digits,
                                    "matching_prefix_length": prefix})
    chiral_count = (1 - kronecker(-4, level)) + (1 - kronecker(-3, level))
    rows.append({"name": names[level], "level": level, "dimension": int(dimension),
                 "degree": int(formal_polynomial.degree()), "digits": digits,
                 "delta": str(delta), "root": str(root), "residual": str(residual),
                 "schwinger": str(schwinger), "root_minus_schwinger": str(root - schwinger),
                 "occupation_at_root": str(occupation(root)),
                 "contraction_bound": str(derivative_bound),
                 "action_curvature": str(action_curvature),
                 "chiral_count": int(chiral_count),
                 "positive_class_number_symbol_at_167": int(kronecker(dimension, 167)),
                 "negative_class_number_symbol_at_167": int(kronecker(-dimension, 167)),
                 "imaginary_quadratic_discriminant": int(QuadraticField(-dimension).discriminant()),
                 "reference_comparisons": required_source_rows})

check("chiral counts are 2,4,0", [row["chiral_count"] for row in rows] == [2, 4, 0])
check("imaginary quadratic symbols are +1,+1,-1",
      [row["negative_class_number_symbol_at_167"] for row in rows] == [1, 1, -1])
check("positive class-number symbols have the opposite signs",
      [row["positive_class_number_symbol_at_167"] for row in rows] == [-1, -1, 1])
check("imaginary quadratic discriminants are -68,-23,-116",
      [row["imaginary_quadratic_discriminant"] for row in rows] == [-68, -23, -116])
check("tau has zero source but nonzero spectral correction",
      rows[2]["delta"] == "0" and RealField(100)(rows[2]["occupation_at_root"]) > 0)
receipt = {"author": "Tom Blackburn (scientific construction)",
           "scope": "Audit of existing inputs, not a microscopic derivation or current measurement update",
           "alpha_inverse": "137.035999084", "rows": rows, "checks": checks,
           "passed": len(checks), "lean_status": "New finite checks not ported to Lean"}
(output_directory / "183_magnetic_moment_input_audit.json").write_text(json.dumps(receipt, indent=2) + "\n")
report = [f"Passed {len(checks)} checks; historical alpha inverse 137.035999084."]
for row in rows:
    report.append(f"{row['name']} p={row['level']} root={RealField(160)(row['root'])}")
    report.append(f"  digits={row['digits']}; chiral={row['chiral_count']}; imaginary quadratic symbol={row['negative_class_number_symbol_at_167']}")
    for comparison in row["reference_comparisons"]:
        report.append(f"  target={comparison['target']}; difference={RealField(80)(comparison['root_minus_target'])}; reversed digits={comparison['rounded_digits']}; prefix={comparison['matching_prefix_length']}")
(output_directory / "183_magnetic_moment_input_audit.txt").write_text("\n".join(report) + "\n")
print("\n".join(report))
