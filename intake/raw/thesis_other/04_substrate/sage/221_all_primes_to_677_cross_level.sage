"""All prime Hecke coefficients through 677 at all eleven golden levels.

The moving P,Q wave stops at q=P.  This independent level-aspect check also
computes good primes q>P, up to the common finite cutoff 677.  It compares
every pair away from their two bad level primes, using all remaining primes.
Ideal norms are finite congruence screens, not modular congruence theorems.
"""

from sage.all import QQ, NumberField, PolynomialRing, gp, prime_range, sage_eval
from pathlib import Path
from itertools import combinations
import hashlib
import json
import time


start = time.monotonic()
source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out_dir = source.parent / "_out"
sweep_path = out_dir / "216_golden_PQ_shell_sweep.json"
sweep = json.loads(sweep_path.read_text())
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    if not passed:
        raise AssertionError(name)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse(expr, ring):
    return ring(sage_eval(expr.replace("^", "**"), locals={"y": ring.gen()}))


check("sweep_receipt_passes", sweep["all_pass"])
check("sweep_source_hash_matches",
      digest(source.parent / "216_golden_PQ_shell_sweep.sage") == sweep["source_sha256"])

R = PolynomialRing(QQ, "y")
y = R.gen()
F = NumberField(y*y-y-1, "phi")
P251 = next(row for row in sweep["rows"] if row["P"] == 251)
p251_orbit = P251["golden_newform_orbits"][0]
K4 = NumberField(parse(p251_orbit["field_polynomial"], R), "a")
quartic_wave = {item["q"]: item for item in p251_orbit["wave"]}
g4 = parse(quartic_wave[2]["coefficient_in_y"], R)(K4.gen())
y4 = 1+g4
check("quartic_T2_is_golden", g4*g4+g4 == 1)

levels = sweep["levels"]
cutoff = max(levels)
primes = [int(q) for q in prime_range(2, cutoff+1)]
waves = {}
coefficients = {}

for row in sweep["rows"]:
    p = row["P"]
    orbit = row["golden_newform_orbits"][0]
    saved = {item["q"]: item for item in orbit["wave"]}
    gp.eval("mf=mfinit([%d,2],0); E=mfeigenbasis(mf); co=mfcoefs(E[%d],%d);"
            % (p, orbit["pari_orbit"], cutoff))
    coeffs = {}
    rows = {}
    field_poly = parse(orbit["field_polynomial"], R)
    for q in primes:
        expr = gp.eval("lift(co[%d])" % (q+1)).strip()
        poly = parse(expr, R) % field_poly
        if q <= p:
            check("saved_prime_coefficient_%d_%d" % (p, q),
                  poly == parse(saved[q]["coefficient_in_y"], R) % field_poly)
        coeffs[q] = poly
        rows[q] = str(poly)
    waves[p] = rows
    coefficients[p] = coeffs
    check("all_prime_rows_%d" % p, len(rows) == len(primes))
    print("LEVEL", p, "all", len(primes), "prime coefficients ready", flush=True)


def in_common_field(p, q, quartic):
    poly = coefficients[p][q]
    if quartic:
        return poly(K4.gen() if p == 251 else y4)
    return poly(F.gen())


pairs = []
for p, pp in combinations(levels, 2):
    common = [q for q in primes if q != p and q != pp]
    quartic = p == 251 or pp == 251
    field = K4 if quartic else F
    differences = [in_common_field(p,q,quartic)-in_common_field(pp,q,quartic)
                   for q in common]
    check("T2_matches_%d_%d" % (p,pp), differences[0] == 0)
    check("some_prime_separates_%d_%d" % (p,pp),
          any(delta != 0 for delta in differences))
    ideal = field.ideal(differences)
    matching = [q for q,delta in zip(common,differences) if delta == 0]
    pairs.append({"source_level":p,"target_level":pp,
                  "field_degree":int(field.degree()),
                  "common_good_prime_count":len(common),
                  "matching_good_primes":matching,
                  "first_separating_good_prime":next(q for q,delta in zip(common,differences)
                                                      if delta != 0),
                  "difference_ideal_norm":int(ideal.norm())})

check("all_55_level_pairs",len(pairs)==55)
check("all_good_primes_compared",
      sum(v["common_good_prime_count"] for v in pairs)==
      sum(len(primes)-(1 if p in primes else 0)-(1 if pp in primes else 0)
          for p,pp in combinations(levels,2)))

result={
    "levels":levels,
    "prime_cutoff":cutoff,
    "all_prime_indices":primes,
    "coefficients_in_pari_field_generator":waves,
    "pair_count":len(pairs),
    "coefficient_comparisons":sum(v["common_good_prime_count"] for v in pairs),
    "nonunit_difference_ideals":[v for v in pairs if v["difference_ideal_norm"]>1],
    "pairs":pairs,
    "checks":checks,
    "check_count":len(checks),
    "all_pass":all(v["passed"] for v in checks),
    "source_sha256":digest(source),
    "input_sha256":{sweep_path.name:digest(sweep_path)},
    "seconds":time.monotonic()-start,
    "scope":"All prime Hecke coefficients q<=677 at the eleven documented levels. Excludes each pair's ramified level primes. Finite congruence screen only.",
}
output=out_dir/"221_all_primes_to_677_cross_level.json"
output.write_text(json.dumps(result,indent=2,sort_keys=True)+"\n")
print("PASS",result["coefficient_comparisons"],"good-prime comparisons over",len(pairs),"pairs")
print("nonunit ideals",[(v["source_level"],v["target_level"],v["difference_ideal_norm"])
                        for v in result["nonunit_difference_ideals"]])
print("checks",len(checks),"seconds",round(result["seconds"],2),"receipt",output)
