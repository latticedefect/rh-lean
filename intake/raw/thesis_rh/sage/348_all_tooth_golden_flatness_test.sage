#!/usr/bin/env sage
"""Certified P=167 test of whether the complete golden shell is scalar.

Receipt 347 proves that every actual prime-power restriction has the form
``a_n I + b_n M_g``.  With the Pólya/Hecke weight
``beta_n = Lambda(n)/sqrt(n)``, the full restriction is scalar exactly when
``sum_n beta_n b_n = 0``.  This receipt evaluates that one coefficient with
directed interval arithmetic.
"""

import hashlib
import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent
INPUT = ROOT / "_out" / "347_metric_covariant_octant_golden_167.json"
OUTPUT = ROOT / "_out" / "348_all_tooth_golden_flatness_test.json"

data = json.loads(INPUT.read_text())
coefficients = data["golden_QQ_Mg_coefficients"]
support = [ZZ(n) for n in data["support"]]
RBF = RealBallField(256)

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name)
    if not passed:
        raise AssertionError(name)


def base_prime(n):
    return ZZ(n).factor()[0][0]


weighted_a = RBF(0)
weighted_b = RBF(0)
for n in support:
    q = base_prime(n)
    beta = RBF(q).log() / RBF(n).sqrt()
    entry = coefficients[str(n)]
    weighted_a += beta * RBF(QQ(entry["a_identity"]))
    weighted_b += beta * RBF(QQ(entry["b_Mg"]))

# M_g has eigenvalue difference sqrt(5), so the aggregate eigenvalue split is
# |weighted_b| sqrt(5).  Its off-diagonal entry is -weighted_b.
eigenvalue_split = abs(weighted_b) * RBF(5).sqrt()

check("input_receipt_passed", data["all_pass"])
check("input_has_all_52_prime_power_teeth", len(support) == 52)
check("every_tooth_has_affine_golden_coefficients",
      set(coefficients) == set(str(n) for n in support))
check("weighted_golden_generator_coefficient_is_positive", weighted_b > 0)
check("weighted_golden_generator_coefficient_exceeds_twelve", weighted_b > 12)
check("aggregate_off_diagonal_excludes_zero", not (-weighted_b).contains_zero())
check("complete_golden_shell_is_not_scalar", not weighted_b.contains_zero())
check("golden_eigenvalue_split_exceeds_twenty_eight", eigenvalue_split > 28)

payload = {
    "receipt": "348_all_tooth_golden_flatness_test",
    "level_P": int(167),
    "weight": "Lambda(n)/sqrt(n)",
    "support_size": len(support),
    "aggregate_affine_coefficients": {
        "identity_interval": str(weighted_a),
        "golden_generator_interval": str(weighted_b),
    },
    "golden_eigenvalue_split_interval": str(eigenvalue_split),
    "conclusion": (
        "The complete 52-tooth golden restriction is not scalar.  Summing all "
        "prime powers does not enforce flatness on the selected golden plane."
    ),
    "boundary": (
        "This is a certified finite P=167 obstruction.  It neither rules out "
        "a profile-weighted or tooth-resolved growing carrier nor proves a "
        "cofinal statement."
    ),
    "checks": checks,
    "check_count": len(checks),
    "all_pass": all(item["passed"] for item in checks),
    "input_sha256": hashlib.sha256(INPUT.read_bytes()).hexdigest(),
    "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
OUTPUT.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n")
print(json.dumps({
    "checks": len(checks),
    "all_pass": payload["all_pass"],
    "weighted_b": str(weighted_b),
    "eigenvalue_split": str(eigenvalue_split),
    "output": str(OUTPUT),
}, indent=2))
