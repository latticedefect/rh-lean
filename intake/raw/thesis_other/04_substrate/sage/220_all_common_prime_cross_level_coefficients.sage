"""All common good-prime coefficient comparisons for the eleven P,Q levels.

This uses every unramified prime q below the smaller level of each pair,
not a selected set of low teeth.  Simple golden packets are compared in
Q(sqrt(5)); pairs involving P=251 are compared in its quartic coefficient
field using the canonical T2 subfield embedding.  Ideal norms give only
finite congruence candidates, not all-prime modular-form congruences.
"""

from sage.all import QQ, NumberField, PolynomialRing, prime_range
from pathlib import Path
from itertools import combinations
import hashlib
import json


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out_dir = source.parent / "_out"
sweep_path = out_dir / "216_golden_PQ_shell_sweep.json"
quartic_path = out_dir / "218_p251_quartic_shell_all_teeth.json"
sweep = json.loads(sweep_path.read_text())
quartic = json.loads(quartic_path.read_text())
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    if not passed:
        raise AssertionError(name)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


check("input_receipts_pass", sweep["all_pass"] and quartic["all_pass"])
check("sweep_source_hash_matches",
      digest(source.parent / "216_golden_PQ_shell_sweep.sage") == sweep["source_sha256"])
check("quartic_source_hash_matches",
      digest(source.parent / "218_p251_quartic_shell_all_teeth.sage") == quartic["source_sha256"])

Rx = PolynomialRing(QQ, "x")
x = Rx.gen()
F = NumberField(x**2 + x - 1, "g")
K4 = NumberField(x**4 + 2*x**3 - 2*x**2 - 3*x + 1, "a")
g = F.gen()
a = K4.gen()
g4 = 1 - a - a*a
check("quartic_T2_subfield", g4*g4 + g4 == 1)

levels = sweep["levels"]
waves = {}
for row in sweep["rows"]:
    p = row["P"]
    check("one_orbit_%d" % p, len(row["golden_newform_orbits"]) == 1)
    waves[p] = {item["q"]: item for item in row["golden_newform_orbits"][0]["wave"]}
quartic_teeth = {item["n"]: item for item in quartic["tooth_rows"]}


def coefficient(p, q, use_quartic):
    if p == 251:
        coeffs = quartic_teeth[q]["quartic_coefficients_low_to_high"]
        return sum((QQ(c) * a**j for j, c in enumerate(coeffs)), K4(0))
    affine = waves[p][q]["affine_shell_over_Q"]
    check("affine_%d_%d" % (p, q), affine is not None)
    c0, c1 = QQ(affine["cI"]), QQ(affine["cGolden"])
    return c0 + c1 * (g4 if use_quartic else g)


pairs = []
for p, pp in combinations(levels, 2):
    # Both levels are unramified at these primes.  q = p is excluded because
    # it is a Fricke endpoint at p but a good tooth at pp.
    qs = [int(q) for q in prime_range(2, p)]
    use_quartic = p == 251 or pp == 251
    field = K4 if use_quartic else F
    differences = [coefficient(p, q, use_quartic) -
                   coefficient(pp, q, use_quartic) for q in qs]
    check("common_prime_rows_%d_%d" % (p, pp),
          all(q in waves[p] and q in waves[pp] for q in qs))
    check("T2_matches_%d_%d" % (p, pp), differences[0] == 0)
    check("some_good_prime_separates_%d_%d" % (p, pp),
          any(delta != 0 for delta in differences))
    ideal = field.ideal(differences)
    norm = int(ideal.norm())
    check("positive_ideal_norm_%d_%d" % (p, pp), norm >= 1)
    matching = [q for q, delta in zip(qs, differences) if delta == 0]
    pairs.append({"source_level": p, "target_level": pp,
                  "coefficient_field_degree": int(field.degree()),
                  "common_good_prime_count": len(qs),
                  "matching_good_primes": matching,
                  "difference_ideal_norm": norm,
                  "first_separating_good_prime": next(q for q, delta in zip(qs, differences) if delta != 0)})

check("all_fifty_five_pairs", len(pairs) == 55)
check("all_common_good_primes_used",
      sum(v["common_good_prime_count"] for v in pairs) ==
      sum(len(prime_range(2, p)) * (len(levels) - i - 1)
          for i, p in enumerate(levels)))

result = {
    "levels": levels,
    "comparison": "all common good primes q < min(P,Pprime), including q=2",
    "pair_count": len(pairs),
    "coefficient_comparisons": sum(v["common_good_prime_count"] for v in pairs),
    "nonunit_difference_ideals": [v for v in pairs if v["difference_ideal_norm"] > 1],
    "pairs": pairs,
    "checks": checks,
    "check_count": len(checks),
    "all_pass": all(v["passed"] for v in checks),
    "source_sha256": digest(source),
    "input_sha256": {sweep_path.name: digest(sweep_path),
                     quartic_path.name: digest(quartic_path)},
    "scope": "Finite common-prime coefficient and ideal test. No all-prime congruence theorem or cofinal-level claim.",
}
output = out_dir / "220_all_common_prime_cross_level_coefficients.json"
output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print("PASS", result["coefficient_comparisons"], "good-prime comparisons over", len(pairs), "level pairs")
print("nonunit ideals", [(v["source_level"], v["target_level"], v["difference_ideal_norm"])
                         for v in result["nonunit_difference_ideals"]])
print("checks", len(checks), "receipt", output)
