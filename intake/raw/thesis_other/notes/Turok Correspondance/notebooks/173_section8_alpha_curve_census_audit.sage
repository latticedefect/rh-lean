"""Section 8: alpha-level controls, determinant provenance, and census audit.

Run with sage -python. Uses the saved Chapter 5 polynomial census, independently
rebuilds selected matrices, and writes only this notebook's receipt.
Historical comparison values are held fixed; no current-data claim is made.
"""
from sage.all import *
from pathlib import Path
from itertools import combinations
import json

BASE = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent / "_out"
OUT.mkdir(exist_ok=True)
REAL = RealField(300)
RING = PolynomialRing(QQ, "variable")
variable = RING.gen()
PHI = (1 + REAL(5).sqrt()) / 2
TOL = REAL(2) ** -220
lines = []
record = {}

def report(message):
    print(message, flush=True)
    lines.append(message)

def iterate(mapping, initial):
    current = REAL(initial)
    for iteration in range(500):
        following = mapping(current)
        if abs(following - current) < TOL:
            assert abs(mapping(following) - following) < TOL
            return following
        current = following
    raise ArithmeticError("Fixed point failed to converge")

with (BASE / "05_brandt_hamiltonian/sage/_out/30_level_selection_census.json").open() as source:
    saved = json.load(source)
polynomials = {
    row["p"]: RING(str(row["cp"]).replace("x", "variable"))
    for row in saved["census"]
}
assert len(polynomials) == 74
for level in [113, 137, 167, 227, 251, 263, 307, 311, 347, 349]:
    fresh = BrandtModule(level).hecke_matrix(2).charpoly()
    assert RING(fresh.list()) == polynomials[level]
report("PASS: 74 saved polynomials loaded; ten relevant matrices rebuilt independently.")

repeated = [
    level for level, polynomial in polynomials.items()
    if polynomial.gcd(polynomial.derivative()).degree() > 0
]
assert repeated == [113, 227, 251, 307, 347]
record["repeated_root_levels"] = repeated
report("Repeated-root levels: " + str(repeated))

def response(polynomial, argument):
    return argument * polynomial.derivative()(argument) / polynomial(argument) - polynomial.degree()

slots = range(1, 9)
gaussian = QuadraticField(-1, "imaginary").gen()
constraints = matrix(QQ, [
    [1 for slot in slots],
    [(-1) ** slot for slot in slots],
    [slot for slot in slots],
    [slot * (-1) ** (slot - 1) for slot in slots],
    [(gaussian ** slot)[0] for slot in slots],
    [(gaussian ** slot)[1] for slot in slots],
    [int(slot % 3 == 1) for slot in slots],
    [int(slot % 3 == 2) for slot in slots],
])
right_hand = vector(QQ, [32, 122, 243, -625, -145, -147, 28, -125])
digits = constraints.solve_right(right_hand)
assert list(digits) == [1, -2, 16, -8, -97, 113, 35, -26]
assert constraints.det() == -768
delta = sum(digits[slot - 1] / QQ(240) ** slot for slot in slots)
homogeneous_factor = (variable**2 - 1)**2 * (variable**2 + 1) * (variable**2 + variable + 1)
assert homogeneous_factor.degree() == 8 and homogeneous_factor(0) == 1
record["digit_system"] = {
    "matrix": [[str(entry) for entry in row] for row in constraints.rows()],
    "determinant": str(constraints.det()),
    "rhs": [str(entry) for entry in right_hand],
    "digits": [str(entry) for entry in digits],
    "delta": str(delta),
    "homogeneous_vanishing_polynomial": str(homogeneous_factor),
}
report("PASS: reconstructed all eight functional rows; determinant -768; digits " + str(list(digits)))

alpha_target = REAL("137.035999084")
alpha_uncertainty = REAL("0.000000021")
alpha_rows = []
for level, polynomial in polynomials.items():
    fixed = iterate(lambda value: 137 + REAL(delta) + response(polynomial, value), 137)
    alpha_rows.append({
        "level": level, "dimension": int(polynomial.degree()),
        "fixed_point": fixed.str(digits=32),
        "sigma_2018": float((fixed - alpha_target) / alpha_uncertainty),
        "golden_factor": bool(polynomial % (variable**2 + variable - 1) == 0),
    })
alpha_rows.sort(key=lambda row: abs(row["sigma_2018"]))
record["alpha_fixed_inputs_census"] = alpha_rows
record["alpha_within_recorded_bar"] = [row["level"] for row in alpha_rows if abs(row["sigma_2018"]) <= 1]
assert record["alpha_within_recorded_bar"] == [167]
report("Alpha fixed 137 and delta, closest levels: " + str(alpha_rows[:3]))
for level in [137, 167]:
    polynomial = polynomials[level]
    root = next(row["fixed_point"] for row in alpha_rows if row["level"] == level)
    bare = iterate(lambda value: 137 + response(polynomial, value), 137)
    report("Alpha level %s: dimension=%s, no-digits=%s, with-digits=%s, factors=%s"
           % (level, polynomial.degree(), bare.str(digits=24), root, polynomial.factor()))
    record["alpha_level_" + str(level)] = {
        "no_digits": bare.str(digits=32), "with_digits": root,
        "factorization": str(polynomial.factor()),
        "determinant_B": str((-1)**polynomial.degree() * polynomial(0)),
    }

polynomial = polynomials[167]
direct_matrix = BrandtModule(167).hecke_matrix(2).change_ring(QQ)
probe = QQ(137)
assert (direct_matrix * (probe * identity_matrix(QQ, 15) - direct_matrix).inverse()).trace() == response(polynomial, probe)
determinant_kernel = (identity_matrix(QQ, 15) - direct_matrix / probe).det()
assert determinant_kernel == polynomial(probe) / probe**15
report("PASS: matrix response equals logarithmic characteristic-polynomial derivative; kernel determinant identity.")

particle_inputs = {
    "muon": (QQ(144)/13, QQ(3)/13, [0,-1,-22,35,9,-85,-53,116], "105.6583755", "0.0000023"),
    "tau": (QQ(305)/18, QQ(33)/46, [0,-21,-34,-49,89,-103,-116,86], "1776.86", "0.12"),
}
mass_rows = []
for particle, (base_depth, old_stiffness, particle_digits, mass, uncertainty) in particle_inputs.items():
    correction = sum(REAL(digit)/REAL(240)**(index+1) for index, digit in enumerate(particle_digits))
    for level, polynomial in polynomials.items():
        for scheme, stiffness in [
            ("fixed", old_stiffness),
            ("level_dependent", QQ(polynomial.degree()-17)/2 * base_depth/144),
        ]:
            depth = iterate(lambda value: REAL(base_depth) + correction + REAL(stiffness)*response(polynomial, PHI**value), base_depth)
            for anchor in ["0.51099895069", "0.51099895000"]:
                prediction = REAL(anchor) * PHI**depth
                mass_rows.append({
                    "particle": particle, "level": level, "scheme": scheme, "electron_anchor": anchor,
                    "mass": prediction.str(digits=24),
                    "sigma": float((prediction-REAL(mass))/REAL(uncertainty)),
                })
record["mass_rows"] = mass_rows
for particle in particle_inputs:
    for scheme in ["fixed", "level_dependent"]:
        for anchor in ["0.51099895069", "0.51099895000"]:
            survivors = [
                (row["level"], round(row["sigma"], 6)) for row in mass_rows
                if row["particle"] == particle and row["scheme"] == scheme
                and row["electron_anchor"] == anchor and abs(row["sigma"]) <= 1
            ]
            expected_survivors = [263] if particle == "muon" else [311, 349]
            if scheme == "level_dependent" or particle == "muon":
                assert [level for level, deviation in survivors] == expected_survivors
            else:
                assert len(survivors) == 20
            report("Mass survivors %s / %s / anchor %s: %s" % (particle, scheme, anchor, survivors))

database = CremonaDatabase()
assert database.largest_conductor() >= 9999
small_targets = {2:5, 3:4, 5:6, 7:11}
pair_primes = [7,11,13,17,19,23,29]
pair_targets = [7,9,-12,16]
curve_rows = []
for conductor in range(1, 10000):
    if gcd(conductor, 210) != 1:
        continue
    for isogeny_class in database.isogeny_classes(conductor):
        coefficients = isogeny_class[0][0]
        curve = EllipticCurve(coefficients)
        counts = {prime: int(curve.Np(prime)) for prime in small_targets}
        good_pairs = all(conductor % prime != 0 for prime in pair_primes)
        products = None
        if good_pairs:
            products = [int(curve.ap(29)), int(curve.ap(7)*curve.ap(23)),
                        int(curve.ap(11)*curve.ap(19)), int(curve.ap(13)*curve.ap(17))]
        curve_rows.append({
            "conductor": int(conductor), "ainvs": [int(value) for value in coefficients],
            "counts": counts, "pair_products": products,
        })
assert len(curve_rows) == 1277

def curve_name(row):
    return {"conductor": row["conductor"], "ainvs": row["ainvs"]}

def matches_small(row, primes):
    return all(row["counts"][prime] == small_targets[prime] for prime in primes)

full_matches = [curve_name(row) for row in curve_rows if matches_small(row, small_targets)]
assert full_matches == [{"conductor":197, "ainvs":[0,0,1,-5,4]}]
ablation = {}
for omitted in small_targets:
    keep = [prime for prime in small_targets if prime != omitted]
    candidates = [row for row in curve_rows if matches_small(row, keep)]
    pair_eligible = [row for row in candidates if row["pair_products"] is not None]
    refined = [row for row in pair_eligible if row["pair_products"] == pair_targets]
    assert len(candidates) == {2:6, 3:4, 5:3, 7:7}[omitted]
    assert [curve_name(row) for row in refined] == full_matches
    ablation[str(omitted)] = {
        "small_count_candidates": [curve_name(row) for row in candidates],
        "pair_eligible": len(pair_eligible),
        "after_pair_conditions": [curve_name(row) for row in refined],
    }
    report("Omit count at %s: %s candidates; %s good at pair primes; %s after Coxeter products."
           % (omitted, len(candidates), len(pair_eligible), len(refined)))
record["curve_ablation"] = ablation
record["pair_only_candidates"] = [
    curve_name(row) for row in curve_rows if row["pair_products"] == pair_targets
]
assert record["pair_only_candidates"] == full_matches
record["curve_census"] = {"classes":1277, "conductor_bound_exclusive":10000, "full_matches":full_matches}
report("Coxeter products alone, within declared good-reduction census: " + str(record["pair_only_candidates"]))

curve = EllipticCurve([0,0,1,-5,4])
record["tau_candidates"] = {
    str(level): {"curve_count":int(curve.Np(level)), "mod4":int(level%4),
                 "dimension":int(polynomials[level].degree())}
    for level in [311,349]
}
report("Tau comparison using existing curve: " + str(record["tau_candidates"]))
for target, expected in [(156,167),(238,263),(370,349)]:
    allowed = [
        int(prime) for prime in prime_range(target+2*ceil(sqrt(ZZ(target)))+3)
        if (prime+1-target)**2 <= 4*prime and prime != 197 and curve.Np(prime) == target
    ]
    assert allowed == [expected]
report("PASS: full Hasse-interval inverse targets still select 167,263,349.")

(OUT / "173_section8_alpha_curve_census_audit.json").write_text(json.dumps(record, indent=2)+"\n")
(OUT / "173_section8_alpha_curve_census_audit.txt").write_text("\n".join(lines)+"\n")
report("Audit complete.")
