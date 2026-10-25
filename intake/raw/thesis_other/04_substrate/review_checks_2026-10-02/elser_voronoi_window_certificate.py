"""Exact replay of 480 E8 Voronoi-projection window certificates.

The adjacent JSON stores active root indices discovered numerically once.
Every membership decision below is proved with exact primal or dual
inequalities over Q(sqrt(5)); no numerical LP solver is used here.
"""

import hashlib
import json
from pathlib import Path
from sage.all import AA, QQ, QuadraticField, RootSystem, matrix, vector

K = QuadraticField(5, "s5")
s5 = K.gen()
phi = (1+s5)/2
phi_bar = (1-s5)/2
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
certificate_path = Path(__file__).with_name("elser_voronoi_window_supports.json")
saved = json.loads(certificate_path.read_text())
assert saved["schema"] == "elser-voronoi-window-support-v1"
assert saved["root_order_sha256"] == root_hash

def certified_margin(v, record):
    indices = record["support"]
    assert indices and len(indices) == len(set(indices))
    assert all(isinstance(i, int) and 0 <= i < 240 for i in indices)

    if record["inside"]:
        # A positive exact primal margin proves membership in the
        # projected Voronoi window's interior.
        assert len(indices) == 5
        rows = [list(P.row(i))+[K(0)] for i in range(4)]
        rows += [list(roots[i])+[K(1)] for i in indices]
        primal = matrix(K, rows).solve_right(vector(K, list(P*v)+[1]*5))
        x = vector(K, primal[:8])
        margin = primal[8]
        assert AA(margin) > QQ(1)/20
        assert P*x == P*v
        assert all(AA(r*x+margin) <= 1 for r in roots)
        return True, margin

    # Nonnegative exact dual multipliers with a negative objective
    # prove that no feasible Voronoi preimage has zero margin.
    dual_matrix = matrix(K, 9, len(indices)+4)
    for i, root_index in enumerate(indices):
        for j in range(8):
            dual_matrix[j, i] = roots[root_index][j]
        dual_matrix[8, i] = 1
    for i in range(4):
        for j in range(8):
            dual_matrix[j, len(indices)+i] = P[i, j]
    dual = dual_matrix.solve_right(vector(K, [0]*8+[1]))
    assert all(AA(x) >= 0 for x in dual[:len(indices)])
    upper_bound = 1+sum(dual[len(indices)+i]*(P*v)[i] for i in range(4))
    assert AA(upper_bound) < -QQ(1)/20
    return False, upper_bound

origin = vector(K, [0]*8)
r0 = vector(K, [1,1,0,0,0,0,0,0])

for name, vertex, expected_count in (
    ("origin", origin, 120), ("offcenter", r0, 58)
):
    records = saved["vertices"][name]
    assert len(records["neighbors"]) == 240
    assert certified_margin(vertex, records["self"])[0]
    accepted = []
    for root, record in zip(roots, records["neighbors"]):
        inside, _ = certified_margin(vertex+root, record)
        if inside:
            accepted.append(root)
        # The earlier centered-ball control agrees at these vertices only.
        ball_inside = AA((P*(vertex+root))*(P*(vertex+root))) < 3
        assert inside == ball_inside
    assert len(accepted) == expected_count
    y = [R*r for r in accepted]
    m1 = sum(y, vector(K,[0]*4))
    if name == "origin":
        assert m1 == vector(K,[0]*4)
    else:
        assert m1[0] == 4*s5-7 and m1 != vector(K,[0]*4)
        m2 = sum((v.column()*v.row() for v in y),matrix(K,4,4))
        assert m2[0,1] == (13+11*s5)/2
        defect4 = sum(v[0]**4-3*v[0]**2*v[1]**2 for v in y)
        assert defect4 == (139+69*s5)/2
    print(name, "exactly certified neighbors", len(accepted))

print("all 480 decisions replay from exact saved primal/dual certificates: PASS")
print("Voronoi window matches ball control at the two tested vertices: PASS")
