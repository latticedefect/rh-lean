"""SP-04: FCC normal compression, triangular quotient and collective springs, 2026-09-09."""

from sage.all import *
from pathlib import Path
import hashlib
import itertools
import json

source = Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source = source.with_suffix('')
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({'name': name, 'passed': passed})
    print(('PASS ' if passed else 'FAIL ') + name, flush=True)
    assert passed, name


n = vector(QQ, [1, 1, 1])
I = identity_matrix(QQ, 3)
Pn = n.column()*n.row()/3
Q = I-Pn
C = matrix(QQ, [[1, 1, 0], [1, 0, 1], [0, 1, 1]])
p = (Q*C).columns()
U = matrix(QQ, [p[0], p[1]]).transpose()
R = PolynomialRing(QQ, names=('s',))
s = R.gen()
F = matrix(R, Q)+s*matrix(R, Pn)

check('FCC_primitive_basis_determinant_two', abs(C.det()) == 2)
check('FCC_generators_have_even_coordinate_sum', all(sum(v)%2 == 0 for v in C.columns()))
check('affine_compression_determinant_s', F.det() == s)
check('affine_compression_preserves_transverse_plane', F*matrix(R,Q) == Q)
check('affine_compression_scales_only_normal', F*vector(R,n) == s*vector(R,n))
compressed_gram = (F*C).transpose()*(F*C)
check('global_compression_recovers_old_tetrahedral_Gram',
      compressed_gram == I+(4*s*s-1)*n.column()*n.row()/3)
centroid = 2*vector(R,n)/3
check('translated_global_compression_equals_fixed_face_height_path',
      all(F*vector(R,a)+(1-s)*centroid == vector(R,a) for a in C.columns()))
check('projection_kernel_in_primitive_coefficients', (Q*C).right_kernel().basis() == [vector(QQ,[1,1,1])])
check('primitive_normal_period_is_two_111', C*n == 2*n)
check('projected_primitive_vectors_sum_zero', sum(p,zero_vector(QQ,3)) == 0)
check('projected_lattice_Gram', U.transpose()*U == matrix(QQ,[[2,-1],[-1,2]])/3)

q = PolynomialRing(QQ, names=('m','j'))
m,j = q.gens()
v = m*vector(q,p[0])+j*vector(q,p[1])
check('projected_norm_form', v*v == 2*(m*m-m*j+j*j)/3)
check('integer_norm_lower_bound_decomposition',
      4*(m*m-m*j+j*j) == (2*m-j)**2+3*j*j)
nearest_coords = [(1,0),(0,1),(1,1),(-1,0),(0,-1),(-1,-1)]
near = [a*p[0]+b*p[1] for a,b in nearest_coords]
check('six_shortest_projected_vectors',
      {tuple(v) for v in near} == {tuple(sign*a) for a in p for sign in [-1,1]})
check('nearest_shell_exhaustive_reduced_box',
      {(a,b) for a in range(-2,3) for b in range(-2,3) if a*a-a*b+b*b == 1} == set(nearest_coords))
cycle = [(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
hexagon = [a*p[0]+b*p[1] for a,b in cycle]
check('six_equilateral_triangles_meet_at_each_site',
      all(hexagon[i]*hexagon[i] == QQ(2)/3 and
          (hexagon[i]-hexagon[(i+1)%6])*(hexagon[i]-hexagon[(i+1)%6]) == QQ(2)/3
          for i in range(6)))
layer_coords = matrix(ZZ, [[1,1],[-1,2]])
check('single_layer_is_index_three_sublattice', abs(layer_coords.det()) == 3)
check('single_layer_generators_are_face_differences',
      U*layer_coords == matrix(QQ,[p[0]-p[1],p[1]-p[2]]).transpose())
check('ABC_coloring_of_nearest_edges', all((a+b)%3 != 0 for a,b in nearest_coords))
far_coords = [(1,-1),(1,2),(2,1)]
far = [a*p[0]+b*p[1] for a,b in far_coords]
check('intralayer_edges_preserve_ABC_color', all((a+b)%3 == 0 for a,b in far_coords))
check('intralayer_edge_length_squared_two', all(v*v == 2 for v in far))

fcc_roots = set()
for i,jj in itertools.combinations(range(3),2):
    for si,sj in itertools.product([-1,1],repeat=2):
        r=[0]*3; r[i]=si; r[jj]=sj
        fcc_roots.add(tuple(r))
projected_roots = {tuple(Q*vector(QQ,r)) for r in fcc_roots}
expected_roots = {tuple(v) for v in near} | {tuple(sign*v) for v in far for sign in [-1,1]}
check('twelve_FCC_bonds_project_to_six_near_and_six_far', projected_roots == expected_roots)
check('slanted_FCC_bond_length_under_compression',
      (F*vector(R,C.column(0)))*(F*vector(R,C.column(0))) == (2+4*s*s)/3)
bulk_moment=sum(((F*vector(R,r)).column()*(F*vector(R,r)).row() for r in fcc_roots),zero_matrix(R,3))
check('full_compressed_FCC_second_moment_is_rank_collapsing',
      bulk_moment == 8*(matrix(R,Q)+s*s*matrix(R,Pn)))
check('compressed_spatial_metric_rank_two_only_at_zero',
      (F.transpose()*F).det()==s*s and Q.rank()==2 and F.subs({s:1}).rank()==3)
check('signed_compression_has_mirror_parity',
      F.subs({s:-s})==matrix(R,Q-Pn)*F)
check('fixed_physical_normal_transport_coefficient_is_s_squared_over_three',
      (vector(R,n)*bulk_moment*vector(R,n))/(24*3)==s*s/3)
check('normal_material_phase_survives_rescaling',
      [sum(vector(QQ,r))/2 for r in fcc_roots].count(0)==6
      and sum(abs(sum(vector(QQ,r))/2)==1 for r in fcc_roots)==6)

# Pair Hessian for V(length): axial coefficient k=V'', transverse coefficient t=V'/length.
K = QuadraticField(3, 'sqrt3', embedding=AA(3).sqrt())
sqrt3 = K.gen()


def pair_block(direction,k,t):
    v=vector(K,direction)
    projector=v.column()*v.row()/(v*v)
    return k*projector+t*(identity_matrix(K,3)-projector)


def symbol(cosines,k,t,kfar=0,tfar=0,far_cosines=None):
    D=zero_matrix(K,3)
    for d,c in zip([p[0],p[1],p[0]+p[1]],cosines):
        D += 2*(1-c)*pair_block(d,k,t)
    if far_cosines is not None:
        for d,c in zip(far,far_cosines):
            D += 2*(1-c)*pair_block(d,kfar,tfar)
    return D


check('opposite_bonds_balance_force_even_with_prestress', sum(near,zero_vector(QQ,3)) == 0)
check('nearest_direction_second_moment',
      sum((v.column()*v.row() for v in near),zero_matrix(QQ,3)) == 2*Q)
check('single_layer_unstrained_normal_Hessian_zero',
      all(pair_block(v,1,0)*vector(K,n) == 0 for v in far))

Tcompressed=1-sqrt3
Kphase=[-QQ(1)/2]*3
Kfar=[QQ(1)]*3
DK=symbol(Kphase,1,Tcompressed,1,0,Kfar)
check('ABC_normal_mode_negative_with_inherited_FCC_springs',
      DK*vector(K,n) == 9*(1-sqrt3)*vector(K,n) and 9*(1-sqrt3)<0)
check('same_layer_bonds_cannot_restore_ABC_mode',
      all(c==1 for c in Kfar))
check('ABC_inplane_eigenvalues_positive',
      DK*matrix(K,Q) == (9*(2-sqrt3)/2)*matrix(K,Q) and 2-sqrt3>0)

# Exact six-by-six periodic Bloch grid; all cosines are rational.
cos6=[QQ(1),QQ(1)/2,-QQ(1)/2,QQ(-1),-QQ(1)/2,QQ(1)/2]
scenarios={'unstressed_nearest':(1,0,0,0),'tensile_nearest':(1,QQ(1)/4,0,0),
           'inherited_FCC':(1,Tcompressed,1,0)}
inertias={}
for name,params in scenarios.items():
    counts=[0,0,0]
    for a,b in itertools.product(range(6),repeat=2):
        cs=[cos6[a],cos6[b],cos6[(a+b)%6]]
        fs=[cos6[(a-b)%6],cos6[(a+2*b)%6],cos6[(2*a+b)%6]]
        D=symbol(cs,*params,far_cosines=fs)
        for ev in matrix(AA,D).eigenvalues():
            counts[0 if ev>0 else 1 if ev<0 else 2] += 1
    inertias[name]=counts
check('periodic_unstressed_layer_70_positive_38_zero', inertias['unstressed_nearest']==[70,0,38])
check('periodic_tensile_layer_105_positive_three_translations', inertias['tensile_nearest']==[105,0,3])
check('periodic_inherited_FCC_has_negative_normal_modes', inertias['inherited_FCC'][1]>=35)

# Reduced quadratic energy: prestress contributes a q^2 normal term; bending gives q^4.
T=PolynomialRing(QQ,names=('t','k','a','qx','qy','ex','ey'))
t,k,a,qx,qy,ex,ey=T.gens()
q2=qx*qx+qy*qy
e2=ex*ex+ey*ey
dot=qx*ex+qy*ey
continuum=a*a*((3*k+9*t)*q2*e2+6*(k-t)*dot*dot)/8
check('continuum_transverse_coefficient',continuum.subs({qy:0,ex:0,ey:1}) == 3*a*a*(k+3*t)*qx*qx/8)
check('continuum_longitudinal_coefficient',continuum.subs({qy:0,ex:1,ey:0}) == 3*a*a*(3*k+t)*qx*qx/8)

Ac = PolynomialRing(QQ,names=('q1','q2','u1','u2','k','t'))
q1,q2,u1,u2,k,t=Ac.gens()
v1=vector(Ac,[1,-1,0]); v2=vector(Ac,[0,1,-1])
wave=q1*v1+q2*v2; pol=u1*v1+u2*v2
acoustic=Ac(0)
for direction in p:
    d=vector(Ac,direction)
    acoustic += (wave*d)**2*(t*(pol*pol)+(k-t)*(pol*d)**2/(d*d))
expected=((k+3*t)*(wave*wave)*(pol*pol)+2*(k-t)*(wave*pol)**2)/4
check('continuum_tensor_derived_from_exact_bond_sum', acoustic==expected)

torus_vertices=list(itertools.product(range(6),repeat=2))
edges=set()
triangles=set()
for x,y in torus_vertices:
    center=(x,y)
    ring=[((x+a)%6,(y+b)%6) for a,b in cycle]
    for i,neighbor in enumerate(ring):
        edges.add(tuple(sorted([center,neighbor])))
        triangles.add(tuple(sorted([center,neighbor,ring[(i+1)%6]])))
check('periodic_triangle_mesh_has_36_vertices_108_edges_72_faces',
      (len(torus_vertices),len(edges),len(triangles))==(36,108,72))
check('each_periodic_edge_shared_by_two_triangles',
      all(sum(set(edge).issubset(face) for face in triangles)==2 for edge in edges))
check('each_periodic_vertex_has_six_triangles',
      all(sum(vertex in face for face in triangles)==6 for vertex in torus_vertices))

# A positive discrete height-Laplacian square is an explicitly added control.
check('positive_bending_square_lifts_all_nonuniform_height_modes',
      all(2*(3-cos6[a]-cos6[b]-cos6[(a+b)%6])>0
          for a,b in torus_vertices if (a,b)!=(0,0)))

E=PolynomialRing(QQ,names=('z','L','k'))
z,L,k=E.gens()
# Taylor coefficient of k/2*(sqrt(L^2+z^2)-L)^2 at zero height difference.
series=PowerSeriesRing(QQ,'z',default_prec=8)
zz=series.gen()
quartic=((1+zz*zz).sqrt()-1)**2/2
check('unstressed_out_of_plane_energy_begins_quartically',quartic[2]==0 and quartic[4]==QQ(1)/8)

# Uniform internal-clock compatibility with the nontrivial transverse C3 action.
Ub=matrix(QQ,[[1,0],[-1,1],[0,-1]])
cycle3=matrix(QQ,[[0,1,0],[0,0,1],[1,0,0]])
R3=Ub.solve_right(cycle3*Ub)
B_g=matrix(QQ,[[0,-1],[-1,-1]])
check('transverse_threefold_action_has_no_real_eigenline',
      R3.trace()==-1 and R3.det()==1 and R3**3==identity_matrix(QQ,2))
check('golden_operator_does_not_commute_with_transverse_threefold_action',B_g*R3 != R3*B_g)
Pc=PolynomialRing(QQ,names=('a','b','c','d'))
aa,bb,cc,dd=Pc.gens()
Ag=matrix(Pc,[[aa,bb],[cc,dd]])
comm=Ag*R3-R3*Ag
constraints=matrix(QQ,[[f.monomial_coefficient(v) for v in Pc.gens()] for f in comm.list()])
check('threefold_commutant_is_two_dimensional',constraints.rank()==2)
check('identity_and_threefold_matrix_span_commutant',
      constraints*vector(QQ,identity_matrix(QQ,2).list())==0
      and constraints*vector(QQ,R3.list())==0
      and matrix(QQ,[identity_matrix(QQ,2).list(),R3.list()]).rank()==2)
clock=aa*identity_matrix(Pc,2)+bb*matrix(Pc,R3)
check('threefold_commutant_discriminant_nonpositive',clock.trace()**2-4*clock.det()==-3*bb**2)
check('golden_discriminant_positive',B_g.trace()**2-4*B_g.det()==5)
G2=Ub.transpose()*Ub
check('selfadjoint_threefold_commutant_forces_scalar',
      matrix(Pc,G2)*clock-clock.transpose()*matrix(Pc,G2)
      == bb*(G2*R3-R3.transpose()*G2) and G2*R3-R3.transpose()*G2 != 0)
check('sixfold_turn_generates_same_threefold_constraint',(-R3)**6==identity_matrix(QQ,2))

payload={'experiment':'SP-04','checks':checks,'check_count':len(checks),
         'all_pass':all(c['passed'] for c in checks),
         'geometry':{'FCC':'integer triples with even sum','compression':'F_s=Q+s P_n',
                     'projected_lattice':'Z p1+Z p2, p1=(1,1,-2)/3, p2=(1,-2,1)/3',
                     'projected_spacing_squared':'2/3','single_layer_spacing_squared':'2',
                     'single_layer_index':3,'projection_kernel':'2 Z (1,1,1)'},
         'periodic_grid':[6,6],'inertia_order':['positive','negative','zero'],
         'inertias':inertias,'ABC_normal_eigenvalue':str(9*(1-sqrt3)),
         'boundary_assumption':'fixed periodic cell; rigid rotations change the periodic cell',
         'scope':'Specified central-force networks; no derived horizon or compression dynamics.',
         'dimensional_limit':{'spatial_metric':'Q+s^2 P_n','volume_ratio':'abs(s)',
             'scalar_long_wave_symbol':'(abs(k_perp)^2+s^2*k_normal^2)/3',
             'normal_scalar_symbol':'(1-cos(2*s*k_normal/sqrt(3)))/2',
             'qualification':'fixed physical wave number; material modes with k_normal proportional to 1/s need a separate projection'},
         'clock_test':{'assumption':'same real two-component transverse field, uniform internal generator commuting with C3',
                       'commutant':'a I+b R3','discriminant':'-3 b^2',
                       'golden_discriminant':5,
                       'result':'incompatible under the stated symmetry hypothesis; spatial rank collapse alone does not impose it'},
         'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest()}
output=source.parent/'_out'/'201_collective_triangular_sheet.json'
output.parent.mkdir(exist_ok=True)
output.write_text(json.dumps(payload,indent=2,default=lambda value:int(value))+'\n')
print(json.dumps({'checks':len(checks),'all_pass':payload['all_pass'],'inertias':inertias,'output':str(output)},default=lambda value:int(value)))
