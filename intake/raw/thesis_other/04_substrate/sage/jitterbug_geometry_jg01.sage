"""JG-01: exact FCC incidence, jitterbug contacts and face angles, 2026-09-09."""

from sage.all import *
from itertools import product, combinations
from pathlib import Path
import hashlib
import json

checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({"name": name, "passed": passed})
    print(("PASS " if passed else "FAIL ") + name)
    assert passed, name


K = QuadraticField(5, 'sqrt5')
sqrt5 = K.gen()
phi = (1+sqrt5)/2
P = PolynomialRing(QQ, 't')
t = P.gen()


def vertices(parameter, ring):
    return [vector(ring, row) for a,b in product((-1,1), repeat=2)
            for row in [(a,b*parameter,0), (0,a,b*parameter), (b*parameter,0,a)]]


def distance_squared(left, right):
    delta = left-right
    return delta*delta


cubo = vertices(QQ(1), QQ)
edges = [(i,j) for i,j in combinations(range(12),2) if distance_squared(cubo[i],cubo[j]) == 2]
check('FCC_12_distinct_norm_two_vertices', len(set(map(tuple,cubo))) == 12 and all(v*v == 2 for v in cubo))
check('FCC_24_edges_degree_four', len(edges) == 24 and all(sum(i in e for e in edges) == 4 for i in range(12)))
triangles = [{i for i,v in enumerate(cubo) if vector(QQ,s)*v == 2} for s in product((-1,1), repeat=3)]
squares = [{i for i,v in enumerate(cubo) if v[axis] == sign} for axis in range(3) for sign in (-1,1)]
faces = triangles + squares
check('FCC_eight_triangles_six_squares', all(len(f) == 3 for f in triangles) and all(len(f) == 4 for f in squares))
check('FCC_faces_match_exact_convex_hull', sorted(len(f.vertices()) for f in Polyhedron(vertices=cubo).faces(2)) == [3]*8+[4]*6)
check('each_edge_separates_triangle_and_square', all(sum(set(e)<=f for f in triangles) == 1 and sum(set(e)<=f for f in squares) == 1 for e in edges))
face_adj = matrix(ZZ,14,14,lambda i,j: int(i != j and len(faces[i]&faces[j]) == 2))
check('face_adjacency_bipartite_blocks', face_adj[:8,:8] == 0 and face_adj[8:,8:] == 0)
check('face_degrees_three_and_four', list(sum(row) for row in face_adj.rows()) == [3]*8+[4]*6)
check('face_triangle_trace_zero', (face_adj**3).trace() == 0)
check('Euler_characteristic_two', 12-24+14 == 2)
dual = Polyhedron(ieqs=[[1]+list(-v) for v in cubo])
expected_dual = {tuple(sign*vector(QQ,[int(j==i) for j in range(3)])) for i in range(3) for sign in (-1,1)}
expected_dual |= {tuple(QQ(s)/2 for s in signs) for signs in product((-1,1),repeat=3)}
check('Voronoi_fourteen_vertices', {tuple(v) for v in dual.vertices_list()} == expected_dual)
check('Voronoi_twenty_four_edges_twelve_faces', len(dual.faces(1)) == 24 and len(dual.faces(2)) == 12)
check('Voronoi_faces_are_quadrilaterals', all(len(f.vertices()) == 4 for f in dual.faces(2)))

moving = vertices(t,P)
moment = sum((v.column()*v.row() for v in moving),zero_matrix(P,3))
check('full_second_moment', moment == 4*(1+t**2)*identity_matrix(P,3))
distances = {distance_squared(moving[i],moving[j]) for i,j in combinations(range(12),2)}
check('five_distance_polynomials', distances == {P(4),4*t**2,4*(1+t**2),2*(1+t**2-t),2*(1+t**2+t)})
contact_rows = []
for parameter, population, degree in [(K(0),6,4),(K(1)/2,12,1),(1/phi,12,5),(K(3)/4,12,4),(K(1),12,4),(phi,12,5)]:
    points = list(dict.fromkeys(map(tuple,vertices(parameter,K))))
    points = [vector(K,p) for p in points]
    ds = {(i,j):distance_squared(points[i],points[j]) for i,j in combinations(range(len(points)),2)}
    minimum = min(ds.values())
    es = [e for e,d in ds.items() if d == minimum]
    check('contact_degree_at_'+str(parameter), len(points) == population and all(sum(i in e for e in es) == degree for i in range(population)))
    contact_rows.append({'t':str(parameter),'distinct_vertices':len(points),'degree':int(degree),'edges':len(es)})

normal = vector(P,[1,1,1])
v = vector(P,[1,t,0])
u = v - (1+t)/3*normal
u1 = vector(P,[QQ(1)/3,QQ(1)/3,-QQ(2)/3])
u0 = vector(P,[QQ(2)/3,-QQ(1)/3,-QQ(1)/3])
check('centred_face_norm', u*u == QQ(2)/3*(t**2-t+1))
check('centred_face_dot_at_one', u*u1 == (1+t)/3)
check('centred_face_dot_at_zero', u*u0 == (2-t)/3)
cos2_one = (u*u1)**2/((u*u)*(u1*u1))
cos2_zero = (u*u0)**2/((u*u)*(u0*u0))
target = (7+3*sqrt5)/16
check('golden_face_twist_exact', cos2_one(t=phi) == target and cos2_one(t=1/phi) == target)
check('six_sevenths_is_not_exact_face_twist', target != K(6)/7)
check('octahedral_reference_twist_five_eighths', cos2_zero(t=1/phi) == K(5)/8)
face_edge = 2*(t**2-t+1)
check('fixed_edge_rescaling', face_edge/(t**2-t+1) == 2)
check('raw_face_edge_not_rigid', face_edge.derivative() != 0)
check('signed_bulk_sets_agree', set(map(tuple,vertices(K(-1),K))) == set(map(tuple,vertices(K(1),K))))

source = Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source = source.with_suffix('')
payload = {'experiment':'JG-01','source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
           'contacts':contact_rows,'face_twist_cos_squared':str(target),
           'six_sevenths_residual':str(target-K(6)/7),'checks':checks,
           'all_pass':all(c['passed'] for c in checks)}
out = source.parent/'_out'/'jitterbug_geometry_jg01.json'
out.parent.mkdir(exist_ok=True)
out.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'checks':len(checks),'all_pass':payload['all_pass'],'output':str(out)}))
