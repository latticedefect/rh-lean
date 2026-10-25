"""Exact E8 fold-reflection, clock-node, and golden-plane audit.

The matrix identities are formalized in RHClose/E8ElserSloaneFold.lean.
This script tests the additional, logically separate question whether that
orthogonal involution permutes the 240 roots of the standard E8 lattice,
and compares it with the existing integral E8 clock's golden planes.
"""

from itertools import combinations, product
import json
import re
from pathlib import Path

K = QuadraticField(5, 's')
s = K.gen()
phi = (1 + s) / 2
psi = (1 - s) / 2


def fold(g):
    return matrix(K, [
        [1, g, 0, -1, g, 0, 0, 0],
        [g, 0, 1, g, 0, -1, 0, 0],
        [0, 1, g, 0, -1, g, 0, 0],
        [0, 0, 0, 0, 0, 0, g * g, g - 1],
    ])


R, Rbar = fold(phi), fold(psi)
I4, I8 = identity_matrix(K, 4), identity_matrix(K, 8)
P = R.transpose() * R / (4 + 2 * phi)
J = 2 * P - I8
assert R * R.transpose() == (5 + s) * I4
assert Rbar * Rbar.transpose() == (5 - s) * I4
assert R * Rbar.transpose() == 0
assert J * J == I8
assert R * J == R
assert Rbar * J == -Rbar

roots = []
for i, j in combinations(range(8), 2):
    for si, sj in product([-1, 1], repeat=2):
        v = [K(0)] * 8
        v[i], v[j] = K(si), K(sj)
        roots.append(vector(K, v))
for signs in product([-1, 1], repeat=8):
    if sum(x == -1 for x in signs) % 2 == 0:
        roots.append(vector(K, [K(x) / 2 for x in signs]))
assert len(roots) == 240
root_set = {tuple(v) for v in roots}
assert len(root_set) == 240

preserved = sum(tuple(J * v) in root_set for v in roots)
sample = vector(K, [-1, -1, 0, 0, 0, 0, 0, 0])
assert tuple(sample) in root_set
assert (J * sample)[0] == -s / 5
print("matrix identities: exact")
print("E8 roots:", len(root_set))
print("roots mapped to E8 roots by J:", preserved)
print("sample first coordinate:", (J * sample)[0])

# Compare this ambient fold reflection to the separately certified order-5
# golden clock on the corpus's own E8 basis (receipt 163).
receipt = Path(__file__).parent / "_out" / "163_golden_termini_corpus_bases.json"
data = json.loads(receipt.read_text())["data"]


def lean_matrix(key):
    entries = [ZZ(x) for x in re.findall(r"-?\d+", data[key])]
    assert len(entries) == 64
    return matrix(K, 8, 8, entries)


E8basis = matrix(K, [
    [2, 0, 0, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0],
    [0, -1, 1, 0, 0, 0, 0, 0],
    [0, 0, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, -1, 1, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, 0, 0],
    [0, 0, 0, 0, 0, -1, 1, 0],
    [K(1) / 2] * 8,
])
A_basis = lean_matrix("lean_A_E8")
theta_basis = lean_matrix("lean_theta_E8")
A_std = (E8basis.inverse() * A_basis * E8basis).transpose()
theta_std = (E8basis.inverse() * theta_basis * E8basis).transpose()
J_theta = (2 * theta_std + I8) / s
assert A_std**5 == I8
assert J_theta**2 == I8
print("fold J equals E8 clock spectral sign:", J == J_theta)
print("fold J equals negative clock spectral sign:", J == -J_theta)
print("fold J commutes with E8 clock:", J * A_std == A_std * J)
print("fold J commutes with E8 theta:", J * theta_std == theta_std * J)

# One cyclic golden plane on the genuine E8 clock, before choosing a metric
# scaling for a possible comparison with the level-167 Brandt golden plane.
G_basis = lean_matrix("lean_G_E8")
T_basis = theta_basis.transpose()
v0 = vector(K, [1, 0, 0, 0, 0, 0, 0, 0])
v1 = -T_basis * v0
cyclic = matrix(K, 8, 2, lambda i, j: (v0 if j == 0 else v1)[i])
golden_operator = matrix(K, [[0, -1], [-1, -1]])
assert T_basis * cyclic == cyclic * golden_operator
print("E8 cyclic golden plane Gram (four-times lattice metric):",
      cyclic.transpose() * G_basis * cyclic)

orthogonal_roots = []
for r in roots:
    coord = E8basis.transpose().inverse() * r
    assert all(x in ZZ for x in coord)
    overlap = (coord * G_basis * (T_basis * coord))
    if overlap == 0:
        orthogonal_roots.append((r, coord))
print("E8 roots with orthogonal golden cyclic mate:", len(orthogonal_roots))
if orthogonal_roots:
    root, coeff = orthogonal_roots[0]
    pair = matrix(K, 8, 2, lambda i, j:
                  (coeff if j == 0 else -T_basis * coeff)[i])
    print("first orthogonal root:", root)
    print("first orthogonal root basis coordinates:", coeff)
    print("first cyclic Gram:", pair.transpose() * G_basis * pair)

from collections import Counter
orthogonal_root_set = {tuple(r) for r, _ in orthogonal_roots}
cross_tab = Counter()
for r in roots:
    fold_norm = (R * r).dot_product(R * r)
    cross_tab[(str(fold_norm), tuple(r) in orthogonal_root_set)] += 1
print("fold-shell by orthogonal-cyclic status:", dict(cross_tab))

planes = [A_basis.transpose()**j * pair for j in range(5)] if orthogonal_roots else []
if planes:
    print("clock image of selected E8 golden plane equals itself:",
          planes[0].column_space() == planes[1].column_space())
    print("rank of first two golden planes:",
          planes[0].augment(planes[1]).rank())
    print("rank of all five clock-orbit planes:",
          planes[0].augment(planes[1]).augment(planes[2]).augment(planes[3]).augment(planes[4]).rank())
    print("first/clock-image golden plane cross Gram:",
          planes[0].transpose() * G_basis * planes[1])
    print("clock-image golden plane Gram:",
          planes[1].transpose() * G_basis * planes[1])

    orthogonal_second = []
    first_plane = pair
    for root, coord in orthogonal_roots:
        candidate = matrix(K, 8, 2, lambda i, j:
                           (coord if j == 0 else -T_basis * coord)[i])
        if first_plane.transpose() * G_basis * candidate == 0:
            orthogonal_second.append((root, coord, candidate))
    print("orthogonal cyclic root pairs also orthogonal to first plane:",
          len(orthogonal_second))
    if orthogonal_second:
        root2, coord2, plane2 = orthogonal_second[0]
        print("second orthogonal root:", root2)
        print("second orthogonal root basis coordinates:", coord2)
        print("second golden mate basis coordinates:", -T_basis * coord2)
        print("second plane Gram:", plane2.transpose() * G_basis * plane2)
