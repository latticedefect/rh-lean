"""Independent exact validation of the exported shell certificate data.

This uses only Python integers/Fraction and does not import Sage. Kernel
verification of the same data is performed separately in Lean.
"""
from pathlib import Path
from fractions import Fraction
from itertools import product
import ast
import hashlib
import json
import re

here = Path(__file__).resolve().parent
source = here / "September06HomShellExport.json"
data = json.loads(source.read_text())

def frac(x):
    assert x["den"] > 0
    return Fraction(x["num"], x["den"])

def integer(x):
    y = frac(x)
    assert y.denominator == 1
    return y.numerator

def matmul(A, B):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*B)] for row in A]

def transpose(A):
    return list(map(list, zip(*A)))

export_lean_path = Path(data["provenance"]["lean_b167_path"])
assert hashlib.sha256(export_lean_path.read_bytes()).hexdigest() == data["provenance"]["lean_b167_sha256"]
export_weights_path = Path(data["provenance"]["lean_weights_path"])
assert hashlib.sha256(export_weights_path.read_bytes()).hexdigest() == data["provenance"]["lean_weights_sha256"]
# Independently bind the parent-corpus export to the active Lean project's data.
lean_path = here.parents[1] / "ClassicalRH/BrandtData.lean"
lean = lean_path.read_text()

def literal(name):
    match = re.search(r"def " + name + r" .*?:=\s*(.*?)(?=\n\n)", lean, re.S)
    assert match
    return ast.literal_eval(match.group(1).replace("![", "["))

B = literal("B167")
weights = literal("eichlerWeights")
assert B == data["parsed_lean_inputs"]["B167"]
assert weights == data["parsed_lean_inputs"]["brandtWeights"]
assert [integer(x) for x in data["quaternion_algebra"]["invariants"]] == [-1, -167]
rows = data["hom_lattices"]
assert len(rows) == 225 and {(r["i"], r["j"]) for r in rows} == set(product(range(15), repeat=2))
counts = [[0] * 15 for _ in range(15)]
box_points = 0
maximum_box = 0
norm_weights = [1, 1, 167, 167]

for row in rows:
    i, j = row["i"], row["j"]
    H = row["normalized_hessian"]
    R = [[integer({"num": 167 * x["num"], "den": x["den"]}) for x in a]
         for a in row["inverse_hessian"]]
    P = [[integer(x) for x in a] for a in row["hom_ideal_basis_in_quaternion_1_i_j_k"]]
    N = integer(row["hom_ideal_norm"])
    ideal_N = integer(data["ideal_classes"][i]["norm"]) * integer(data["ideal_classes"][j]["norm"])
    assert N == ideal_N and N > 0
    assert H == transpose(H)
    assert matmul(H, R) == [[167 * (a == b) for b in range(4)] for a in range(4)]
    factor = matmul([[x * norm_weights[k] for k, x in enumerate(a)] for a in P], transpose(P))
    assert [[N * x for x in a] for a in H] == [[2 * x for x in a] for a in factor]
    bounds = row["coordinate_absolute_bounds"]
    assert all(R[k][k] > 0 and bounds[k] >= 0 for k in range(4))
    assert all(167 * bounds[k] ** 2 <= 4 * R[k][k] < 167 * (bounds[k] + 1) ** 2 for k in range(4))

    # Use the diagonal/off-diagonal polynomial, independently of the exporter.
    found = []
    size = 0
    for z in product(*(range(-b, b + 1) for b in bounds)):
        size += 1
        value = sum(H[k][k] * z[k] ** 2 for k in range(4))
        value += 2 * sum(H[k][l] * z[k] * z[l] for k in range(4) for l in range(k + 1, 4))
        if value == 4:
            y = [sum(P[k][l] * z[k] for k in range(4)) for l in range(4)]
            assert sum(norm_weights[k] * y[k] ** 2 for k in range(4)) == 2 * N
            found.append(list(z))
    assert found == row["degree_two_vectors"]
    assert len(found) == row["degree_two_count"] == 2 * weights[j] * B[i][j]
    assert size == row["enumeration_box_points"]
    counts[i][j] = len(found)
    box_points += size
    maximum_box = max(maximum_box, size)

assert counts == transpose(counts) == data["derived_degree_two_count_matrix"]
assert box_points == 32591
assert sum(map(sum, counts)) == 98
receipt = {
    "status": "all independent exact Python checks passed; Lean verification is separate",
    "export_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "lean_B167_sha256": hashlib.sha256(lean_path.read_bytes()).hexdigest(),
    "lean_B167_path": str(lean_path),
    "export_parent_B167_path": str(export_lean_path),
    "forms": len(rows),
    "box_points": box_points,
    "maximum_box_points": maximum_box,
    "shell_vectors_with_pair_multiplicity": sum(map(sum, counts)),
    "checks": ["class-order literal data", "integer quaternion norm factorization",
               "scaled inverse identity", "strict coordinate bounds", "full bounded enumeration",
               "exported vectors", "norm-two quaternion coordinates", "all 225 Brandt counts"],
    "not_certified_here": ["ideal-class classification", "arithmetic-to-Weil comparison", "RH"],
}
output = Path(__file__).with_suffix(".json")
output.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps(receipt))
