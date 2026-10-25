"""Exploratory Rankin estimate of receipt 110's scalar Kohnen Petersson norms.

For weight 3/2 and level 668, Eisenstein unfolding gives
Res_{s=3/2} sum |c(n)|^2/n^s = 48/[SL2:Gamma0(668)] * ||g||^2.
The index is 1008.  Finite partial sums therefore estimate the UNNORMALIZED
scalar norm by 31.5 * sum_{n<=X}|c(n)|^2/X^(3/2).  This is asymptotic,
not a certified norm, and it is not the vector-valued norm in Du's AIPF.
"""

import ast
import json
import math
from pathlib import Path


SOURCE = Path(__file__).resolve()
RAW = SOURCE.parents[2] / "11_qm_brandt_arithmetic/sage/_out/110g_gp_raw.txt"
lines = RAW.read_text().splitlines()
A = ast.literal_eval(next(line.split("COEFFS_A ", 1)[1]
                          for line in lines if line.startswith("COEFFS_A ")))
B = ast.literal_eval(next(line.split("COEFFS_B ", 1)[1]
                          for line in lines if line.startswith("COEFFS_B ")))
assert len(A) == len(B) == 5001

N = 668
index = N * 3 * 168 // (2 * 167)
assert index == 1008
weight = 1.5
sample_points = [1000, 2000, 3000, 4000, 5000]
places = [(1 + math.sqrt(5)) / 2, (1 - math.sqrt(5)) / 2]
rows = []
for y in places:
    squares = [(A[n] + y * B[n]) ** 2 for n in range(1, 5001)]
    partial = 0.0
    estimates = []
    sample = set(sample_points)
    for n, value in enumerate(squares, start=1):
        partial += value
        if n in sample:
            estimate = (index / 48) * weight * partial / n ** weight
            estimates.append({"X": n, "partial_sum": partial,
                              "scalar_petersson_norm_estimate": estimate})
    rows.append({"y_embedding": y, "estimates": estimates})

result = {
    "level": N,
    "index": index,
    "weight": weight,
    "rows": rows,
    "status": "finite asymptotic estimate from 5000 coefficients; not a direct Petersson integral, certified limit, or vector-valued norm",
}
out = SOURCE.parent / "_out/361_kohnen_scalar_rankin_estimate.json"
out.write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, indent=2))
