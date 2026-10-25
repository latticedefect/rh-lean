"""MC-01: exact sheet-centroid, Miller-normal and channel-map checks, 2026-09-09."""

from sage.all import *
from pathlib import Path
import hashlib
import json

source = Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source = source.with_suffix('')
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({'name': name, 'passed': passed})
    print(('PASS ' if passed else 'FAIL ') + name)
    assert passed, name


n = vector(QQ, [1, 1, 1])
I = identity_matrix(QQ, 3)
Q = I - n.column() * n.row() / 3
C = matrix(QQ, [[1, 1, 0], [1, 0, 1], [0, 1, 1]])
vertices = C.columns()
centroid = sum(vertices, zero_vector(QQ, 3)) / 3
P = Q * C
p = P.columns()
roots = [vector(QQ, r) for r in [(1, -1, 0), (0, 1, -1), (-1, 0, 1)]]
N = matrix(QQ, roots).transpose()
normal_set = {tuple(sign * r) for r in roots for sign in [-1, 1]}
differences = {tuple(p[i] - p[j]) for i in range(3) for j in range(3) if i != j}
cross_n = matrix(QQ, [[0, -1, 1], [1, 0, -1], [-1, 1, 0]])

check('transverse_projector_symmetric_idempotent_rank_two',
      Q.transpose() == Q and Q*Q == Q and Q.rank() == 2)
check('face_centroid_is_two_thirds_axis', centroid == 2*n/3)
check('projection_equals_centered_sheet_coordinates',
      all(p[i] == vertices[i] - centroid for i in range(3)))
check('displayed_projected_matrix',
      P == matrix(QQ, [[1, 1, -2], [1, -2, 1], [-2, 1, 1]])/3)
check('projected_vertex_gram', P.transpose()*P == Q)
check('face_differences_are_exact_A2_roots', differences == normal_set)
check('vertices_not_roots_negative_control',
      {tuple(v) for v in p}.isdisjoint(normal_set))
check('cross_product_duality_with_order_and_sign',
      [n.cross_product(v) for v in p] == [-roots[0], -roots[2], -roots[1]])
check('cross_operator_squared_on_transverse_plane', cross_n*cross_n == -3*Q)
check('projected_vertex_tight_frame', P*P.transpose() == Q)
check('normal_root_tight_frame', N*N.transpose() == 3*Q)
check('zone_planes_contain_axis', N.transpose()*n == zero_vector(QQ, 3))
check('zone_normal_gram', N.transpose()*N == 3*Q)
check('offset_plane_does_not_contain_origin_negative_control',
      roots[0]*zero_vector(QQ, 3) != 1)
check('balanced_channel_maps_to_twice_axis', C*n == 2*n)
check('channel_gram_is_identity_plus_all_ones', C.transpose()*C == I+n.column()*n.row())
check('channel_projection_commutes', Q*C == C*Q)
check('restricted_channel_metric_is_transverse_identity', Q*C.transpose()*C*Q == Q)

R = PolynomialRing(QQ, names=('a', 'b', 'mean'))
a, b, mean = R.gens()
u, v = vector(R, roots[0]), vector(R, roots[1])
transverse = a*u+b*v
Cr = matrix(R, C)
nr = vector(R, n)
check('symbolic_balanced_transverse_decomposition',
      Cr*(mean*nr+transverse) == 2*mean*nr+Cr*transverse)
check('symbolic_transverse_isometry',
      (Cr*transverse).dot_product(Cr*transverse) == transverse.dot_product(transverse))
check('selected_pair_coefficient_gram',
      transverse.dot_product(transverse) == 2*a*a-2*a*b+2*b*b)
check('selected_pair_orientation', roots[0].cross_product(roots[1]) == n)

payload = {
    'experiment': 'MC-01',
    'checks': checks,
    'check_count': len(checks),
    'all_pass': all(item['passed'] for item in checks),
    'projected_vertices': [[str(x) for x in row] for row in P.rows()],
    'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
}
output = source.parent / '_out' / 'miller_channel_mc01.json'
output.parent.mkdir(exist_ok=True)
output.write_text(json.dumps(payload, indent=2) + '\n')
print(json.dumps({'checks': len(checks), 'all_pass': payload['all_pass'], 'output': str(output)}))
