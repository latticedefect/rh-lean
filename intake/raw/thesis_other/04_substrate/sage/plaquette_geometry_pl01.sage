"""PL-01: exact E8 tetrahedral plaquette geometry and counts, 2026-09-09."""

from sage.all import *
from itertools import combinations, product
from pathlib import Path
import hashlib
import json

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name)
    assert passed, name


roots = []
for i, j in combinations(range(8), 2):
    for si, sj in product((-1, 1), repeat=2):
        row = [0] * 8
        row[i], row[j] = si, sj
        roots.append(vector(QQ, row))
for signs in product((-1, 1), repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append(vector(QQ, [QQ(s) / 2 for s in signs]))
root_set = {tuple(r) for r in roots}
check("240_distinct_norm_two_roots",
      len(root_set) == 240 and all(r*r == 2 for r in roots))
X = matrix(QQ, roots)
inner = X * X.transpose()
adj = [{j for j in range(240) if inner[i, j] == 1} for i in range(240)]
edges = [(i, j) for i in range(240) for j in adj[i] if i < j]
check("all_root_degrees_56", all(len(n) == 56 for n in adj))
check("6720_unordered_edges", len(edges) == 6720)
common = [len(adj[i] & adj[j]) for i, j in edges]
check("27_common_neighbors_on_every_edge", set(common) == {27})
triangles = [(i, j, k) for i, j in edges for k in sorted(adj[i] & adj[j]) if j < k]
check("60480_unordered_root_triples", len(triangles) == 60480)
check("362880_ordered_root_triples", 6 * len(triangles) == 240 * 56 * 27 == 362880)
through = [0] * 240
for tri in triangles:
    for i in tri:
        through[i] += 1
check("756_triples_through_each_root", set(through) == {756})
check("all_triple_sum_norms_12",
      all(sum(inner[i, j] for i in tri for j in tri) == 12 for tri in triangles))
check("factorization_12_times_7_factorial", len(triangles) == 12 * factorial(7))

r1 = vector(QQ, [1, 1, 0, 0, 0, 0, 0, 0])
r2 = vector(QQ, [1, 0, 1, 0, 0, 0, 0, 0])
r3 = vector(QQ, [0, 1, 1, 0, 0, 0, 0, 0])
frame = matrix(QQ, [r1, r2, r3])
gram = frame * frame.transpose()
check("frame_Gram_identity_plus_all_ones", gram == identity_matrix(QQ, 3) + ones_matrix(QQ, 3))
check("frame_rank_three_and_Gram_determinant_four", frame.rank() == 3 and gram.det() == 4)
check("tetrahedral_volume_squared_one_ninth", gram.det() / factorial(3)^2 == QQ(1)/9)
simple = matrix(QQ, [r1, r2-r1, r3-r2])
check("A3_simple_root_Gram", simple*simple.transpose() == matrix(QQ, [[2,-1,0],[-1,2,-1],[0,-1,2]]))
face = [r1-r2, r2-r3, r3-r1]
check("face_rank_two_and_sum_zero", matrix(QQ, face).rank() == 2 and sum(face) == 0)
check("six_face_difference_roots", len({tuple(s*v) for s in (-1,1) for v in face}) == 6
      and all(tuple(s*v) in root_set for s in (-1,1) for v in face))
check("face_pair_inner_products_minus_one", all(face[i]*face[j] == -1 for i,j in combinations(range(3),2)))
sites = [vector(QQ, [0]*8), r1, r2, r3]
edge_roots = {tuple(a-b) for a in sites for b in sites if a != b}
check("twelve_oriented_tetrahedral_edges_are_roots", len(edge_roots) == 12 and edge_roots <= root_set)
check("frame_field_sum_matches_root_sum", all(sum(frame.column(j)) == (r1+r2+r3)[j] for j in range(8)))

P = PolynomialRing(QQ, 't')
t = P.gen()
moving = matrix(P, [[1,t,0],[t,0,1],[0,1,t]])
moving_gram = moving * moving.transpose()
check("moving_Gram", moving_gram == (1+t^2-t)*identity_matrix(P,3) + t*ones_matrix(P,3))
check("moving_Gram_determinant", moving_gram.det() == (1+t^3)^2)
check("signed_endpoint_rank_two", moving(t=-1).rank() == 2)
check("octahedral_endpoint_rank_three", moving(t=0).rank() == 3)

source = Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source = source.with_suffix('')
payload = {
    "experiment": "PL-01",
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "counts": {"roots": int(240), "degree": int(56), "edge_common_neighbors": int(27),
               "unordered_triples": len(triangles), "ordered_triples": int(6*len(triangles)),
               "triples_through_each_root": int(756)},
    "frame_gram": [[str(x) for x in row] for row in gram.rows()],
    "gram_determinant": str(gram.det()),
    "sum_norm_squared": int(12),
    "moving_gram_determinant": str(moving_gram.det()),
    "checks": checks,
    "all_pass": all(c['passed'] for c in checks),
}
out = source.parent / '_out' / 'plaquette_geometry_pl01.json'
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(payload, indent=2) + '\n')
print(json.dumps({"checks": len(checks), "all_pass": payload['all_pass'], "output": str(out)}))
