"""Exact finite obstruction to direct golden-packet maps across levels.

Uses the checked P,Q shell and P=251 quartic receipts.  For every pair of
strict golden-factor levels below 1000, solve the rational linear equations
T_q(P') X = X T_q(P) for q=2,3,5,7 on their intrinsic golden spaces.
This tests direct Hecke-equivariant packet maps, not weak limit transport.
"""

from sage.all import QQ, identity_matrix, matrix, zero_matrix
from pathlib import Path
from itertools import combinations
import hashlib
import json


source = Path(__file__).resolve()
if source.name.endswith(".sage.py"):
    source = source.with_suffix("")
out_dir = source.parent / "_out"
out_dir.mkdir(exist_ok=True)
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


check("source_receipts_pass", sweep["all_pass"] and quartic["all_pass"])
check("sweep_source_hash_matches",
      digest(source.parent / "216_golden_PQ_shell_sweep.sage") == sweep["source_sha256"])
check("quartic_source_hash_matches",
      digest(source.parent / "218_p251_quartic_shell_all_teeth.sage") == quartic["source_sha256"])

primes = sweep["levels"]
check("eleven_strict_golden_levels", len(primes) == 11 and primes == sorted(primes))
G = matrix(QQ, [[0, 1], [1, -1]])
check("golden_generator_polynomial", G * G + G == identity_matrix(QQ, 2))
teeth = (2, 3, 5, 7)
actions = {}

for row in sweep["rows"]:
    p = row["P"]
    check("one_orbit_row_%d" % p, len(row["golden_newform_orbits"]) == 1)
    wave = {item["q"]: item for item in row["golden_newform_orbits"][0]["wave"]}
    if p != 251:
        check("quadratic_field_%d" % p,
              row["golden_newform_orbits"][0]["field_polynomial"] == "y^2 - y - 1")
        I = identity_matrix(QQ, 2)
        actions[p] = {}
        for q in teeth:
            coeff = wave[q]["affine_shell_over_Q"]
            check("affine_tooth_%d_%d" % (p, q), coeff is not None)
            actions[p][q] = QQ(coeff["cI"]) * I + QQ(coeff["cGolden"]) * G
        check("T2_is_golden_generator_%d" % p, actions[p][2] == G)
    else:
        by_index = {item["n"]: item for item in quartic["tooth_rows"]}
        actions[p] = {q: matrix(QQ, by_index[q]["restricted_matrix"]) for q in teeth}
        check("quartic_restriction_matches_receipt",
              actions[p][2] == matrix(QQ, quartic["T2_restricted"]) and
              actions[p][3] == matrix(QQ, quartic["T3_restricted"]))
        check("quartic_T3_has_degree_four", actions[p][3].charpoly().is_irreducible())

for p in primes:
    check("intrinsic_tooth_matrices_symmetric_%d" % p,
          all(actions[p][q] == actions[p][q].transpose() for q in teeth))


def intertwiner_dimension(p, pp, support):
    """Dimension of {X : E_p -> E_pp | T_q(pp) X = X T_q(p)}."""
    nr = actions[pp][2].nrows()
    nc = actions[p][2].nrows()
    units = []
    for i in range(nr):
        for j in range(nc):
            unit = zero_matrix(QQ, nr, nc)
            unit[i, j] = 1
            units.append(unit)
    columns = []
    for unit in units:
        columns.append([entry for q in support
                        for entry in (actions[pp][q] * unit - unit * actions[p][q]).list()])
    return nr * nc - matrix(QQ, columns).rank()


pairs = []
first_counts = {str(q): 0 for q in teeth}
for p, pp in combinations(primes, 2):
    dims = {}
    for count, q in enumerate(teeth, 1):
        dims[str(q)] = intertwiner_dimension(p, pp, teeth[:count])
    first = next(q for q in teeth if dims[str(q)] == 0)
    first_counts[str(first)] += 1
    check("no_common_Hecke_intertwiner_%d_%d" % (p, pp), dims["7"] == 0)
    pairs.append({"source_level": p, "target_level": pp,
                  "nullity_after_q2_q3_q5_q7": dims,
                  "first_separating_tooth": first})

check("all_fifty_five_pairs", len(pairs) == 55)
check("minimal_separation_count", first_counts == {"2": 0, "3": 52, "5": 2, "7": 1})
check("23_to_67_T2_only_then_T3_zero",
      next(item for item in pairs if item["source_level"] == 23 and
           item["target_level"] == 67)["nullity_after_q2_q3_q5_q7"]["2"] == 2)

result = {
    "levels": primes,
    "shared_good_prime_teeth": list(teeth),
    "pair_count": len(pairs),
    "first_separating_tooth_counts": first_counts,
    "pairs": pairs,
    "checks": checks,
    "check_count": len(checks),
    "all_pass": all(item["passed"] for item in checks),
    "source_sha256": digest(source),
    "input_sha256": {sweep_path.name: digest(sweep_path),
                     quartic_path.name: digest(quartic_path)},
    "scope": "Exact rational simultaneous intertwiners on intrinsic golden packets only; no claim about approximate cross-level maps or continuum convergence.",
}
output = out_dir / "219_golden_cross_level_intertwiners.json"
output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
print("PASS", len(pairs), "pairwise intertwiner spaces vanish after q<=7;")
print("first separating tooth counts", first_counts)
print("checks", len(checks), "receipt", output)
