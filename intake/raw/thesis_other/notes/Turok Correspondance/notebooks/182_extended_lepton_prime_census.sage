from sage.all import *
from pathlib import Path
import json

directory = Path(__file__).resolve().parent
output = directory / "_out"
output.mkdir(exist_ok=True)
real_field = RealField(220)
golden_ratio = (1 + real_field(5).sqrt()) / 2
electron_mass = real_field("0.51099895000")
cases = {
    "muon": dict(backbone=QQ(144) / 13, digits=[0, -1, -22, 35, 9, -85, -53, 116],
                 reference_mass=real_field("105.6583755"), reference_error=real_field("0.0000023")),
    "tau": dict(backbone=QQ(305) / 18, digits=[0, -21, -34, -49, 89, -103, -116, 86],
                reference_mass=real_field("1776.86"), reference_error=real_field("0.12")),
}
checks = {}
receipt = {"reference_scope": "Fixed historical comparison values from Chapter 7 receipt 94, not a current experimental-data update"}
lines = []


def check(name, condition):
    checks[name] = bool(condition)
    assert condition, name


def report(label, value):
    lines.append(f"{label}: {value}")
    print(lines[-1], flush=True)


def solve(polynomial, case, stiffness):
    response_polynomial = polynomial.change_ring(real_field)
    derivative = response_polynomial.derivative()
    dimension = polynomial.degree()
    correction = sum(QQ(digit) / QQ(240)**(index + 1) for index, digit in enumerate(case["digits"]))

    def fixed_map(depth):
        mass_ratio = golden_ratio**depth
        response = mass_ratio * derivative(mass_ratio) / response_polynomial(mass_ratio) - dimension
        return real_field(case["backbone"] + correction) + real_field(stiffness) * response

    depth = real_field(case["backbone"])
    for iteration in range(500):
        next_depth = fixed_map(depth)
        if abs(next_depth - depth) < real_field(2)**(-170):
            depth = next_depth
            break
        depth = next_depth
    else:
        raise ArithmeticError("Nonconvergent fixed point")
    assert abs(depth - fixed_map(depth)) < real_field(2)**(-160)
    mass = electron_mass * golden_ratio**depth
    distance = (mass - case["reference_mass"]) / case["reference_error"]
    return dict(depth=depth.str(digits=45), mass_MeV=mass.str(digits=45),
                reference_error_units=distance.str(digits=30), admissible=bool(abs(distance) <= 1),
                iterations=iteration + 1)


curve = EllipticCurve(QQ, [0, 0, 1, -5, 4])
check("curve_discriminant", curve.discriminant() == 197)
receipt["curve_targets"] = {}
for name, target in [("vacuum", 156), ("muon", 238), ("tau", 370)]:
    upper = target + 1 + 2 * AA(target).sqrt()
    candidates = [int(prime) for prime in prime_range(2, floor(upper) + 1)
                  if (prime + 1 - target)**2 <= 4 * prime and prime != 197]
    rows = [dict(prime=prime, count=int(curve.change_ring(GF(prime)).cardinality()))
            for prime in candidates]
    matches = [row["prime"] for row in rows if row["count"] == target]
    receipt["curve_targets"][name] = dict(target=target, all_hasse_candidates=candidates,
                                         rows=rows, matches=matches,
                                         scope="Exhaustive over all good-reduction primes for this prescribed target")
    report(name + " curve-target primes (exhaustive Hasse window)", matches)

primes = [263, 311, 349] + [int(prime) for prime in prime_range(400, 1000)]
receipt["mass_rows"] = []
with (output / "182_extended_lepton_prime_census.rows.jsonl").open("w") as stream:
    for prime in primes:
        brandt = matrix(ZZ, BrandtModule(prime).hecke_matrix(2))
        dimension = brandt.nrows()
        polynomial = brandt.charpoly()
        check(f"p{prime}_degree", polynomial.degree() == dimension)
        check(f"p{prime}_row_sum", all(sum(row) == 3 for row in brandt.rows()))
        generation_factor = QQ(dimension - 17) / 2
        for name, case in cases.items():
            stiffness = generation_factor * case["backbone"] / 144
            result = solve(polynomial, case, stiffness)
            row = dict(particle=name, prime=prime, dimension=int(dimension),
                       generation_factor=str(generation_factor), integer_factor=bool(generation_factor in ZZ),
                       stiffness=str(stiffness), new_range=prime >= 400, **result)
            receipt["mass_rows"].append(row)
            stream.write(json.dumps(row) + "\n")
            stream.flush()
            if result["admissible"] or prime < 400:
                report(name + " candidate/control", row)
        report("Completed prime", prime)

receipt["summary"] = {}
for name in cases:
    new_rows = [row for row in receipt["mass_rows"] if row["particle"] == name and row["new_range"]]
    admissible = [row for row in new_rows if row["admissible"]]
    nearest = sorted(new_rows, key=lambda row: abs(real_field(row["reference_error_units"])))[:5]
    old_summary = json.loads((directory.parents[2] /
                            "07_mass_spectrum/sage/_out/94_level_census_under_the_integer_stiffness_rule.json").read_text())
    controls = [row["prime"] for row in receipt["mass_rows"]
                if row["particle"] == name and not row["new_range"] and row["admissible"]]
    check(name + "_old_controls_reproduced", controls == [row[0] for row in old_summary[name]["admissible"]])
    combined = sorted([row[0] for row in old_summary[name]["admissible"]] + [row["prime"] for row in admissible])
    combined_integer = sorted([row[0] for row in old_summary[name]["admissible_int"]]
                              + [row["prime"] for row in admissible if row["integer_factor"]])
    joint_curve = sorted(set(combined_integer) & set(receipt["curve_targets"][name]["matches"]))
    receipt["summary"][name] = dict(new_admissible=admissible, combined_below_1000=combined,
                                    combined_integer_below_1000=combined_integer,
                                    mass_and_prescribed_curve_target=joint_curve, nearest_new=nearest)
    report(name + " combined admissible below 1000", combined)
    report(name + " combined integer-factor admissible below 1000", combined_integer)
    report(name + " integer mass rule AND prescribed curve target", joint_curve)
receipt["new_prime_count"] = len([prime for prime in primes if prime >= 400])
receipt["checks"] = checks
receipt["limits"] = "Backbones, mass digits, electron scale, stiffness rule and curve targets are retained inputs. This is discrimination among primes, not a joint derivation of those inputs."
report("New primes tested", receipt["new_prime_count"])
report("Checks passed", len(checks))
(output / "182_extended_lepton_prime_census.json").write_text(json.dumps(receipt, indent=2) + "\n")
(output / "182_extended_lepton_prime_census.txt").write_text("\n".join(lines) + "\n")
