"""Exact rational probe; a recorded calculation, not a Lean certificate."""
from pathlib import Path
from fractions import Fraction as F
import ast
import hashlib
import json
import re

root = Path(__file__).resolve().parents[2]
source = root / "ClassicalRH/BrandtData.lean"
text = source.read_text()

def literal(name):
    found = re.search(r"def " + name + r" .*?:=\s*(.*?)(?=\n\n)", text, re.S)
    assert found is not None
    return ast.literal_eval(found.group(1).replace("![", "["))

B = literal("B167")
w = literal("eichlerWeights")
n = len(B)
assert n == 15 and len(w) == n and all(len(row) == n for row in B)
pi = [F(6, 83 * wi) for wi in w]
assert sum(pi) == 1 and all(x > 0 for x in pi)
assert all(sum(row) == 3 for row in B)
assert all(pi[i] * B[i][j] == pi[j] * B[j][i] for i in range(n) for j in range(n))
L = [[3 * (i == j) - B[i][j] for j in range(n)] for i in range(n)]
K = [[-sum(L[i][a] * L[a][j] for a in range(n)) for j in range(n)] for i in range(n)]
assert K[0][2] == -2
assert all(sum(row) == 0 for row in K)
assert all(sum(pi[i] * K[i][j] for i in range(n)) == 0 for j in range(n))

f = [F(1) for _ in range(n)]
f[0], f[2] = F(1, 100), F(10)
mass = sum(pi[i] * f[i] for i in range(n))
g = [fi / mass for fi in f]
velocity = [sum(K[i][j] * g[j] for j in range(n)) for i in range(n)]
assert all(gi > 0 for gi in g)
assert sum(pi[i] * g[i] for i in range(n)) == 1
assert sum(pi[i] * velocity[i] for i in range(n)) == 0
entropy_derivative = -sum(pi[i] * velocity[i] / g[i] for i in range(n))
assert mass == F(13403, 8300)
assert entropy_derivative == F(1453383, 41500) > 0

# Entrywise amplitude squares give a different, genuine Markov generator.
# If S = D^(-1/2) B D^(1/2), then S_ij^2 = B_ij B_ji by Eichler.
A = [[B[i][j] * B[j][i] if i != j else 0 for j in range(n)] for i in range(n)]
for i in range(n):
    A[i][i] = -sum(A[i])
assert all(sum(row) == 0 for row in A)
assert all(A[i][j] == A[j][i] for i in range(n) for j in range(n))
assert all(A[i][j] >= 0 for i in range(n) for j in range(n) if i != j)

# The isolated-vertex test for a shrinking 0--1 bridge in raw-rate time.
h = [F(i == 0) - pi[0] for i in range(n)]
assert sum(pi[i] * h[i] for i in range(n)) == 0
variance = sum(pi[i] * h[i] ** 2 for i in range(n))
energy = F(1, 2) * sum(pi[i] * B[i][j] * (h[i] - h[j]) ** 2
                       for i in range(n) for j in range(n))
assert variance == F(240, 6889) and energy == F(6, 83)
assert energy / variance == F(83, 40)

receipt = {
    "status": "exact rational calculation; Lean certificate is separate",
    "source": str(source),
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "squared_generator": "K=-(3I-B)^2; indices are zero-based",
    "K_0_2": K[0][2],
    "K_row_0": K[0],
    "raw_density_mass": str(mass),
    "normalized_density": list(map(str, g)),
    "reverse_entropy_directional_derivative": str(entropy_derivative),
    "weighted_mass_velocity": "0",
    "entrywise_square_generator_A": A,
    "A_interpretation": "candidate from amplitude squares; no physical dynamics or RH transfer derived",
    "shrinking_bridge_test": {
        "variance": str(variance),
        "energy_at_multiplier_one": str(energy),
        "rayleigh_quotient": "(83/40)*a_01 for symmetric evolving raw rates",
        "implication": "full-graph coercivity cannot stay uniformly positive if a_01 tends to zero",
    },
}
output = Path(__file__).with_suffix(".json")
output.write_text(json.dumps(receipt, indent=2) + "\n")
print(json.dumps({"receipt": str(output), "K_0_2": -2, "entropy_derivative": str(entropy_derivative)}))
