"""FS-01: exact Fano incidence and projection controls, 2026-09-09.

Complements receipts 195, 197 and 198; no orbital metric is tested.
Fano incidence: nonzero vectors and two-planes of F_2^3 (Baez, Octonions 2.1).
Corpus context: ClassicalRH/Confluence/CrystalFanoFlow.lean uses this same
binary labeling; SpherePacking/Dim8/E8/Basic.lean supplies the lattice frame.
"""

from sage.all import *
from itertools import combinations
from pathlib import Path
import hashlib
import json

checks = []
def check(name, condition):
    ok = bool(condition)
    checks.append({"name": name, "passed": ok})
    assert ok, name

V = VectorSpace(GF(2), 3)
points = [v for v in V if v != 0]
lines = {frozenset((tuple(a), tuple(b), tuple(a+b)))
         for a, b in combinations(points, 2)}
check("Fano_has_seven_points_and_seven_lines", len(points) == 7 and len(lines) == 7)
check("Fano_each_pair_has_one_line",
      all(sum(tuple(a) in line and tuple(b) in line for line in lines) == 1
          for a, b in combinations(points, 2)))
check("Fano_each_point_has_three_lines",
      all(sum(tuple(p) in line for line in lines) == 3 for p in points))
group = list(GL(3, GF(2)))
check("GL3_F2_has_order_168", len(group) == 168)
check("GL3_F2_preserves_Fano_incidence",
      all(frozenset(tuple(g*V(p)) for p in line) in lines
          for g in group for line in lines))

n = vector(QQ, [1, 1, 1])
Q = identity_matrix(QQ, 3)-n.column()*n.row()/3
d = [vector(QQ, v) for v in [(1,1,0), (1,0,1), (0,1,1)]]
p = [Q*v for v in d]
mid = [(p[i]+p[j])/2 for i,j in combinations(range(3), 2)]
check("projected_vertices_make_centered_equilateral_triangle",
      sum(p) == 0 and len({(a-b).norm()^2 for a,b in combinations(p, 2)}) == 1)
check("triangle_midpoint_radius_squared_is_one_quarter_vertex_radius_squared",
      all(4*m.dot_product(m) == p[0].dot_product(p[0]) for m in mid))
check("triangle_radius_ratio_is_not_nine",
      p[0].dot_product(p[0])/mid[0].dot_product(mid[0]) == 4 and 4 != 81)
check("midpoints_are_not_collinear_over_reals",
      matrix(QQ, [mid[1]-mid[0], mid[2]-mid[0]]).rank() == 2)
check("transverse_length_squared_fraction_is_one_third",
      all((Q*v).dot_product(Q*v)/v.dot_product(v) == QQ(1)/3 for v in d))
check("longitudinal_length_squared_fraction_is_two_thirds",
      all((n.dot_product(v))^2/(n.dot_product(n)*v.dot_product(v)) == QQ(2)/3
          for v in d))

U = matrix(QQ, [(1,-1,0), (0,1,-1)]).transpose()
G = U.transpose()*U
check("A2_Gram_and_inverse",
      G == matrix(QQ, [[2,-1],[-1,2]]) and
      G.inverse() == matrix(QQ, [[2,1],[1,2]])/3)
check("A2_metric_reconstructs_transverse_projector",
      U*G.inverse()*U.transpose() == Q)
check("projected_triangle_Gram_is_transverse_projector",
      matrix(QQ, p)*matrix(QQ, p).transpose() == Q)

from itertools import product
face_points = list(product([-1,1], repeat=3))
g1 = vector(QQ, [x-y for x,y,z in face_points])
g2 = vector(QQ, [y-z for x,y,z in face_points])
longitudinal = vector(QQ, [x+y+z for x,y,z in face_points])
odd_cubic = vector(QQ, [x*y*z for x,y,z in face_points])
Fg = matrix(QQ, [g1,g2]).transpose()
check("selected_face_Gram_is_eight_times_A2_Gram", Fg.transpose()*Fg == 8*G)
check("selected_face_modes_orthogonal_to_removed_odd_modes",
      Fg.transpose()*longitudinal == 0 and Fg.transpose()*odd_cubic == 0)
Sg = zero_matrix(QQ, 15, 2)
Sg[4,0], Sg[6,0], Sg[7,1], Sg[8,1] = 1, -1, 1, -1
check("specified_Brandt_pair_Euclidean_Gram_is_two_identity",
      Sg.transpose()*Sg == 2*identity_matrix(QQ, 2))
check("specified_selected_map_is_not_counting_metric_isometry",
      Sg.transpose()*Sg != Fg.transpose()*Fg)

S = PolynomialRing(QQ, names=("kappa_perp", "J1", "J2", "J3"))
kappa_perp, J1, J2, J3 = S.gens()
Jvec = vector(S, [J1,J2,J3])
shear = kappa_perp*((J1-J2)^2+(J2-J3)^2+(J3-J1)^2)/6
check("spin_shear_projector_identity",
      shear == kappa_perp*Jvec.dot_product(matrix(S,Q)*Jvec)/2)
grad = vector(S, [shear.derivative(j) for j in [J1,J2,J3]])
check("spin_shear_gradient_and_hessian",
      grad == kappa_perp*matrix(S,Q)*Jvec and
      matrix(S, 3, 3, lambda i,j: grad[i].derivative([J1,J2,J3][j]))
      == kappa_perp*matrix(S,Q))

generators = []
for i,j in [(1,2), (3,4), (5,6)]:
    J = zero_matrix(QQ, 8)
    J[i,j], J[j,i] = -1, 1
    generators.append(J)
check("independent_rotation_plane_generators_commute",
      all(A*B == B*A for A,B in combinations(generators, 2)))
A = matrix(QQ, [[0,-1,0],[1,0,0],[0,0,1]])
B = matrix(QQ, [[1,0,0],[0,0,-1],[0,1,0]])
C = A.transpose()
check("noncommuting_rotations_are_still_associative",
      A*B != B*A and (A*B)*C == A*(B*C))

roots = [vector(QQ, r.to_vector()) for r in RootSystem(['E',8]).ambient_space().roots()]
check("E8_root_normalisation", len(roots) == 240 and all(r*r == 2 for r in roots))
moments = {sum((a*b)^4 for b in roots) for a in roots}
check("E8_fourth_moment_at_every_root_is_144", moments == {144})

source = Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source = source.with_suffix('')
payload = {
    "experiment": "FS-01", "date": "2026-09-09",
    "arithmetic": "exact QQ and GF(2)",
    "checks": checks, "all_pass": all(c["passed"] for c in checks),
    "outcomes": {
        "Fano_incidence_and_order_168": "PASS",
        "literal_triangle_vertex_to_midpoint_radius_ratio_9": "FAIL; exact ratio is 2",
        "sqrt_two_thirds_as_transverse_face_diagonal_factor": "FAIL; exact factor is 1/sqrt(3)",
        "nonassociativity_from_rotation_composition": "FAIL; matrix composition is associative",
        "E8_uniform_fourth_root_moment_144": "PASS",
    },
    "not_tested": ["Kerr projection or orbital stability", "Horizon vibration spectrum",
                   "Physical gauge action", "Equivalence principle for composite matter"],
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
}
out = source.parent/'_out'
out.mkdir(exist_ok=True)
text = json.dumps(payload, indent=int(2), sort_keys=True)+'\n'
for suffix in ['json','txt']:
    (out/(source.stem+'.'+suffix)).write_text(text)
print(text)
