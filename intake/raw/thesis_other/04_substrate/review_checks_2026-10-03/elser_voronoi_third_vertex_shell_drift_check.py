"""Exact third-site Voronoi certificates and reciprocal two-shell drift test.

At u=(2,1,1,0,0,0,0,0), discover active Voronoi facet supports with
floating LP, then prove every one of the 241 center/neighbor decisions
over Q(sqrt(5)) using matching exact primal and nonnegative dual witnesses.
The LP only finds supports; no classification relies on its tolerance.
The actual projected Voronoi window differs from the earlier ball control
here. Its two physical root shells have equal nonzero drift vectors, so
no strictly positive shell-constant reciprocal conductances cancel drift.
Run with sage -python this file.
"""

import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.optimize import linprog
from sage.all import AA, QQ, QuadraticField, RootSystem, matrix, vector


HERE = Path(__file__).resolve().parent
K = QuadraticField(5, "s5")
s5 = K.gen()
phi, phi_bar = (1+s5)/2, (1-s5)/2
R = matrix(K, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi**2, 1/phi],
])
P = matrix(K, [
    [1, phi_bar, 0, -1, phi_bar, 0, 0, 0],
    [phi_bar, 0, 1, phi_bar, 0, -1, 0, 0],
    [0, 1, phi_bar, 0, -1, phi_bar, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_bar**2, 1/phi_bar],
])
roots = [vector(K, r) for r in RootSystem(["E", 8]).ambient_space().roots()]
root_text = json.dumps([[str(x) for x in r] for r in roots],
                       separators=(",", ":"))
root_hash = hashlib.sha256(root_text.encode()).hexdigest()
prior = json.loads((HERE.parent / "review_checks_2026-10-02"
                    / "elser_voronoi_window_supports.json").read_text())
assert prior["root_order_sha256"] == root_hash
u = vector(K, [2, 1, 1, 0, 0, 0, 0, 0])
r0 = vector(K, [1, 1, 0, 0, 0, 0, 0, 0])
assert tuple(r0) in {tuple(r) for r in roots}
assert tuple(u-r0) in {tuple(r) for r in roots}

root_float = np.array([[float(x) for x in r] for r in roots])
P_float = np.array([[float(AA(x)) for x in P.row(i)] for i in range(4)])
A_ub = np.hstack((root_float, np.ones((240, 1))))
A_eq = np.hstack((P_float, np.zeros((4, 1))))
objective = np.array([0.0]*8+[-1.0])
P_rows = [list(P.row(i))+[K(0)] for i in range(4)]


def exact_margin(v):
    """Primal/dual equality certifies the max Voronoi margin exactly."""
    target = np.array([float(AA(x)) for x in P*v])
    lp = linprog(objective, A_ub=A_ub, b_ub=np.ones(240),
                 A_eq=A_eq, b_eq=target, bounds=[(None, None)]*9,
                 method="highs")
    assert lp.success
    support = [j for j, multiplier in enumerate(lp.ineqlin.marginals)
               if abs(multiplier) > 1e-8]
    active = [j for j, slack in enumerate(A_ub@lp.x-np.ones(240))
              if abs(slack) < 1e-7]
    assert support and set(support) <= set(active)

    # Build an exact full-rank primal support, starting with the numerical
    # nonzero dual support. Degenerate solutions may have only 2 or 3
    # nonzero multipliers, while the primal still needs five root rows.
    chosen = list(support)
    primal_rows = P_rows+[list(roots[j])+[K(1)] for j in chosen]
    rank = matrix(K, primal_rows).rank()
    for j in active:
        if len(chosen) == 5:
            break
        if j in chosen:
            continue
        candidate = primal_rows+[list(roots[j])+[K(1)]]
        next_rank = matrix(K, candidate).rank()
        if next_rank > rank:
            chosen.append(j)
            primal_rows = candidate
            rank = next_rank
    assert len(chosen) == 5 and rank == 9
    primal = matrix(K, primal_rows).solve_right(
        vector(K, list(P*v)+[K(1)]*5))
    x, margin = vector(K, primal[:8]), primal[8]
    assert P*x == P*v
    assert all(AA(r*x+margin) <= 1 for r in roots)

    # A dual upper bound with exact nonnegative root multipliers proves
    # this feasible margin is optimal, including when it is negative.
    dual_matrix = matrix(K, 9, len(support)+4)
    for col, j in enumerate(support):
        for row in range(8):
            dual_matrix[row, col] = roots[j][row]
        dual_matrix[8, col] = 1
    for col in range(4):
        for row in range(8):
            dual_matrix[row, len(support)+col] = P[col, row]
    dual = dual_matrix.solve_right(vector(K, [0]*8+[1]))
    assert all(AA(c) >= 0 for c in dual[:len(support)])
    upper = 1+sum(dual[len(support)+i]*(P*v)[i] for i in range(4))
    assert upper == margin
    assert abs(AA(margin)) > QQ(1)/20
    return AA(margin) > 0, margin, support


center_inside, center_margin, _ = exact_margin(u)
assert center_inside and center_margin == 9-4*s5
accepted_voronoi = []
accepted_ball = []
margins = []
support_sizes = {}
for j, r in enumerate(roots):
    inside, margin, support = exact_margin(u+r)
    margins.append(margin)
    support_sizes[len(support)] = support_sizes.get(len(support), 0)+1
    if inside:
        accepted_voronoi.append(j)
    if AA((P*(u+r))*(P*(u+r))) < 3:
        accepted_ball.append(j)
assert len(accepted_voronoi) == 51
assert len(accepted_ball) == 63
assert len(set(accepted_voronoi)^set(accepted_ball)) == 12

y = [R*r for r in roots]
inner = [j for j in accepted_voronoi if y[j]*y[j] == 4]
outer = [j for j in accepted_voronoi if y[j]*y[j] == 6+2*s5]
assert len(inner) == 17 and len(outer) == 34
assert len(inner)+len(outer) == len(accepted_voronoi)
zero = vector(K, [0]*4)
drift_inner = sum((y[j] for j in inner), zero)
drift_outer = sum((y[j] for j in outer), zero)
assert drift_inner == drift_outer != zero
assert drift_inner == vector(K, [(11*s5-25)/2, 2-s5,
                                  (3*s5-7)/2, 0])
shell_ratio = (1+37*s5)/58
assert AA(shell_ratio) > 0
weighted_drift = shell_ratio*drift_inner+drift_outer
assert weighted_drift != zero

report = {
    "scope": "third accepted E8 vertex under source-defined projected Voronoi window",
    "vertex": [str(x) for x in u],
    "root_order_sha256": root_hash,
    "exact_primal_dual_certificates": 241,
    "center_exact_max_margin": str(center_margin),
    "all_certified_margin_absolute_values_exceed": "1/20",
    "voronoi_neighbors": len(accepted_voronoi),
    "ball_control_neighbors": len(accepted_ball),
    "window_membership_mismatches": len(set(accepted_voronoi)^set(accepted_ball)),
    "inner_outer_counts": [len(inner), len(outer)],
    "inner_outer_drift_equal_nonzero": True,
    "each_shell_drift": [str(x) for x in drift_inner],
    "prior_two_shell_ratio": str(shell_ratio),
    "prior_ratio_residual": [str(x) for x in weighted_drift],
    "any_strictly_positive_shell_constant_weights_cancel_here": False,
    "LP_only_discovers_supports_exact_checks_decide_membership": True,
    "all_checks_pass": True,
}
(HERE / "elser_voronoi_third_vertex_shell_drift.json").write_text(
    json.dumps(report, indent=2)+"\n")
print("PASS: 241 exact Voronoi primal/dual margin certificates")
print("PASS: third site has 51 Voronoi neighbors versus 63 ball neighbors")
print("PASS: equal nonzero shell drifts exclude positive shell-only repair")
