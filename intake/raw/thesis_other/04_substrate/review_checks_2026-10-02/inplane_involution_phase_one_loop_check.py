"""Exact finite one-loop phase Hessian of the in-plane involution model.

Run with sage -python inplane_involution_phase_one_loop_check.py.
The model's link transporters and phase action are those of receipt 203;
this is a static finite Gaussian calculation, not QED or gravity.
"""

import json
from itertools import product
from pathlib import Path

import sympy as sp
from sage.all import QQ, identity_matrix, matrix, vector


HERE = Path(__file__).resolve().parent
sites = list(product(range(6), repeat=2))
orientation = {}
for a, b in sites:
    up = tuple(sorted([
        (a, b), ((a + 1) % 6, b), ((a + 1) % 6, (b + 1) % 6)
    ]))
    down = tuple(sorted([
        (a, b), (a, (b + 1) % 6), ((a + 1) % 6, (b + 1) % 6)
    ]))
    orientation[up] = 1
    orientation[down] = -1
faces = sorted(orientation)
edges = [
    (i, j) for i in range(len(faces)) for j in range(i + 1, len(faces))
    if len(set(faces[i]).intersection(faces[j])) == 2
]
n = len(faces)
assert n == 72 and len(edges) == 108
adj = matrix(QQ, n, n)
for i, j in edges:
    adj[i, j] = adj[j, i] = 1
L = 3 * identity_matrix(QQ, n) - adj
ones = vector(QQ, [1] * n)
assert L.rank() == 71 and L * ones == 0 * ones
assert len(edges) - n + 1 == 37

inc = matrix(QQ, len(edges), n)
for index, (i, j) in enumerate(edges):
    inc[index, i] = 1
    inc[index, j] = -1
assert inc.transpose() * inc == L

# Exact Gaussian covariance at kappa=1 on the mean-zero subspace.
J = matrix(QQ, n, n, lambda i, j: QQ(1) / n)
Lplus = (L + J).inverse() - J
assert L * Lplus == identity_matrix(QQ, n) - J
edge_resistances = [
    Lplus[i, i] + Lplus[j, j] - 2 * Lplus[i, j]
    for i, j in edges
]
assert set(edge_resistances) == {QQ(71) / 108}
assert sum(edge_resistances) == 71
edge_variance_kappa1 = edge_resistances[0] / 4
assert edge_variance_kappa1 == QQ(71) / 432

# E_bond=kappa(1-cos(2 Delta)).  Its quartic term is
# -(2kappa/3) Delta^4.  The one-loop tadpole/second variation of
# (1/2) log det' Hess E is -8kappa sum Var(Delta_e) d_e d_e^T.
sigma = -8 * edge_variance_kappa1 * inc.transpose() * inc
assert sigma == -QQ(71) / 54 * L
assert sigma * ones == 0 * ones

# The action generates an even-valence vertex for every n.  The tensor
# is this coefficient times sum_e d_e^(tensor 2n).
x = sp.symbols("x")
vertices = {}
for order in range(1, 13):
    derivative = sp.diff(1 - sp.cos(2 * x), x, 2 * order).subs(x, 0)
    expected = (-1) ** (order + 1) * 2 ** (2 * order)
    assert derivative == expected
    vertices[str(2 * order)] = int(derivative)
for order in range(12):
    assert sp.diff(1 - sp.cos(2 * x), x, 2 * order + 1).subs(x, 0) == 0

report = {
    "scope": "finite static in-plane involution phase sector",
    "vertices": n,
    "edges": len(edges),
    "cycle_rank": 37,
    "gaussian_zero_mode_removed": True,
    "edge_effective_resistance": "71/108",
    "edge_phase_variance_at_kappa1": "71/432",
    "one_loop_hessian_correction": "-71/54 times L",
    "even_vertex_coefficients_per_kappa": vertices,
    "all_checks_pass": True,
}
(HERE / "inplane_involution_phase_one_loop.json").write_text(
    json.dumps(report, indent=2) + "\n"
)
print("PASS: 72-cell honeycomb and incidence Laplacian")
print("PASS: all 108 edge resistances equal 71/108")
print("PASS: one-loop phase Hessian correction is -71/54 L")
print("PASS: even vertex derivatives through 24 legs")
