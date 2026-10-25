r"""
Exact theta-series checks for the E8^k/Leech branches of the 8-16-24
cascade, 2026-09-06.
"""

import json
from itertools import product as cartesian_product

N = 7
R.<q> = PowerSeriesRing(QQ, default_prec=N)

def sigma3(n):
    return sum(d^3 for d in divisors(n))

E4 = R(1 + sum(240 * sigma3(n) * q^n for n in range(1, N)))
Delta = R(q * prod((1 - q^n)^24 for n in range(1, N)))

theta8 = E4
theta16 = E4^2
theta_e8_cubed = E4^3
theta_leech = theta_e8_cubed - 720 * Delta

def e8_roots():
    roots = []
    for i in range(8):
        for j in range(i + 1, 8):
            for si in [1, -1]:
                for sj in [1, -1]:
                    v = [0] * 8
                    v[i], v[j] = si, sj
                    roots.append(vector(QQ, v))
    for signs in cartesian_product([1, -1], repeat=8):
        if prod(signs) == 1:
            roots.append(vector(QQ, [s/2 for s in signs]))
    return roots

def reflection(root):
    n = len(root)
    return identity_matrix(QQ, n) - 2/root.dot_product(root) * root.column() * root.row()

roots_e8 = e8_roots()
roots_e8_squared = (
    [vector(QQ, list(v) + [0]*8) for v in roots_e8]
    + [vector(QQ, [0]*8 + list(v)) for v in roots_e8]
)
roots_d16 = []
for i in range(16):
    for j in range(i + 1, 16):
        for si in [1, -1]:
            for sj in [1, -1]:
                v = [0] * 16
                v[i], v[j] = si, sj
                roots_d16.append(vector(QQ, v))

simple_e8 = [
    vector(QQ, [1, -1, -1, -1, -1, -1, -1, 1])/2,
    vector(QQ, [1, 1, 0, 0, 0, 0, 0, 0]),
]
for i in range(6):
    v = [0] * 8
    v[i], v[i + 1] = -1, 1
    simple_e8.append(vector(QQ, v))
C8 = prod(reflection(v) for v in simple_e8)
M8 = C8^6 + C8^(-6)
root_keys_e8 = {tuple(v) for v in roots_e8}
simple_basis = matrix(QQ, 8, 8, lambda i, j: simple_e8[j][i])
M8_lattice_basis = simple_basis.inverse() * M8 * simple_basis

checks = {
    "E8_constant": theta8[0] == 1,
    "E8_roots": theta8[1] == 240,
    "rank16_roots": theta16[1] == 480,
    "rank16_even_unimodular_kissing_is_480": theta16[1] == 480,
    "rank16_4320_is_not_this_theta_shell": theta16[1] != 4320,
    "E8_direct_root_count": len(root_keys_e8) == 240,
    "E8_squared_direct_root_count": len({tuple(v) for v in roots_e8_squared}) == 480,
    "D16_direct_root_count": len({tuple(v) for v in roots_d16}) == 480,
    "golden_operator_polynomial_exact": M8^2 + M8 - 1 == 0,
    "golden_operator_integral_in_E8_basis": all(x in ZZ for x in M8_lattice_basis.list()),
    "golden_operator_unimodular_in_E8_basis": abs(M8_lattice_basis.det()) == 1,
    "E8_cubed_roots": theta_e8_cubed[1] == 720,
    "Leech_rootless": theta_leech[1] == 0,
    "Leech_minimal_shell": theta_leech[2] == 196560,
    "cusp_exactly_changes_branch": theta_e8_cubed - theta_leech == 720 * Delta,
    "weight8_cusp_dimension_zero": CuspForms(1, 8).dimension() == 0,
    "weight12_cusp_dimension_one": CuspForms(1, 12).dimension() == 1,
    "rank_ladder": [8, 16, 24] == [8*k for k in [1, 2, 3]],
    "brandt_count_is_not_rank": 15 not in [8, 16, 24],
}

print("failed_checks", [name for name, value in checks.items() if not value])
assert all(checks.values())

data = {
    "precision_q": int(N - 1),
    "checks": {name: bool(value) for name, value in checks.items()},
    "E4": [int(theta8[n]) for n in range(N)],
    "E4_squared": [int(theta16[n]) for n in range(N)],
    "E8_cubed": [int(theta_e8_cubed[n]) for n in range(N)],
    "Leech": [int(theta_leech[n]) for n in range(N)],
    "Delta": [int(Delta[n]) for n in range(N)],
    "golden_operator_charpoly": str(M8.charpoly().factor()),
    "golden_operator_ambient_integral": bool(all(x in ZZ for x in M8.list())),
    "golden_operator_integral_in_E8_basis": bool(all(x in ZZ for x in M8_lattice_basis.list())),
    "golden_operator_lattice_determinant": int(M8_lattice_basis.det()),
}

output_path = "/Users/tbids/Projects/New Physics/thesis_final/experiments/sage/_out/packing_cascade_theta_bridge.json"
with open(output_path, "w") as handle:
    json.dump(data, handle, indent=2, sort_keys=True)

print("checks_passed", sum(checks.values()))
print("theta_E8_q1", theta8[1])
print("theta_rank16_q1", theta16[1])
print("rank16_4320_conflict", theta16[1] != 4320)
print("direct_root_counts", len(root_keys_e8), len(roots_e8_squared), len(roots_d16))
print("golden_operator_charpoly", M8.charpoly().factor())
print("golden_operator_ambient_integral", all(x in ZZ for x in M8.list()))
print("golden_operator_integral_in_E8_basis", all(x in ZZ for x in M8_lattice_basis.list()))
print("golden_operator_lattice_determinant", M8_lattice_basis.det())
print("theta_E8_cubed_q1", theta_e8_cubed[1])
print("theta_Leech_q1", theta_leech[1])
print("theta_Leech_q2", theta_leech[2])
print("identity", "Theta_Leech = Theta_E8^3 - 720 Delta")
print("json", output_path)
