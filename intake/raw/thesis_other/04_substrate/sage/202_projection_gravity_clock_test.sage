"""PG-01: visible-map deformation, curvature and golden-clock controls, 2026-09-09."""

from sage.all import *
from pathlib import Path
import hashlib
import json
import itertools
import sympy as sp

source = Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source = source.with_suffix('')
checks = []


def check(name, condition):
    passed = bool(condition)
    checks.append({'name': name, 'passed': passed})
    print(('PASS ' if passed else 'FAIL ') + name, flush=True)
    assert passed, name


K = QuadraticField(5, 'sqrt5', embedding=AA(5).sqrt())
sqrt5 = K.gen()
phi = (1+sqrt5)/2
phibar = (1-sqrt5)/2
R = matrix(K, [[1,phi,0,-1,phi,0,0,0],
               [phi,0,1,phi,0,-1,0,0],
               [0,1,phi,0,-1,phi,0,0],
               [0,0,0,0,0,0,phi**2,1/phi]])
Rm = matrix(K, [[1,phibar,0,-1,phibar,0,0,0],
                [phibar,0,1,phibar,0,-1,0,0],
                [0,1,phibar,0,-1,phibar,0,0],
                [0,0,0,0,0,0,phibar**2,1/phibar]])
c = 5+sqrt5
P = R.transpose()*R/c
Pm = Rm.transpose()*Rm/(5-sqrt5)
check('actual_ES_rows_conformal', R*R.transpose()==c*identity_matrix(K,4))
check('actual_ES_complement', P+Pm==identity_matrix(K,8) and R*Rm.transpose()==0)

Pol = PolynomialRing(K,names=('s','lapse','lam','u'))
s,lapse,lam,u = Pol.gens()
FF = Pol.fraction_field()
n = vector(K,[1,1,1])
Pn = n.column()*n.row()/3
Q = identity_matrix(K,3)-Pn
F = matrix(Pol,Q)+s*matrix(Pol,Pn)
A = block_diagonal_matrix(F,matrix(Pol,[[lapse]]))
Rs = A*matrix(Pol,R)
check('deformed_projection_Gram', Rs*Rs.transpose()==c*A*A.transpose())
check('projection_Gram_determinant', (Rs*Rs.transpose()).det()==c**4*s**2*lapse**2)
check('space_only_sheet_keeps_time_row', Rs.row(3).subs({lapse:1})==R.row(3))
check('space_only_sheet_has_rank_three', Rs.subs({s:0,lapse:1}).rank()==3)
check('shared_zero_lapse_sheet_has_rank_two', Rs.subs({s:0,lapse:0}).rank()==2)
RF = matrix(FF,Rs)
check('nonsingular_output_distortion_preserves_parent_row_projector',
      RF.transpose()*(RF*RF.transpose()).inverse()*RF==matrix(FF,P))
U = matrix(K,[[1,0],[-1,1],[0,-1]])
check('normal_compression_fixes_actual_transverse_clock_carrier', F*matrix(Pol,U)==U)

module = BrandtModule(167)
B = matrix(QQ,module.hecke_matrix(2))
W = matrix(QQ,module.hecke_matrix(167))
pairs=[]
for j in range(15):
    hits=[i for i in range(15) if W[i,j]!=0]
    if len(hits)==1 and j<hits[0]:
        pairs.append((j,hits[0]))
V=matrix(QQ,15,len(pairs),lambda i,j: (1 if i==pairs[j][0] else -1 if i==pairs[j][1] else 0))
Bg=V.solve_right(B*V)
G=diagonal_matrix(QQ,[1/QQ(w) for w in module.monodromy_weights()])
check('actual_Brandt_golden_block', Bg==matrix(QQ,[[0,-1],[-1,-1]]))
check('golden_pullback_norm_is_scalar', V.transpose()*G*V==(V.transpose()*G*V)[0,0]*identity_matrix(QQ,2))
check('golden_polynomial', Bg**2+Bg==identity_matrix(QQ,2))
M=diagonal_matrix(FF,[1,s])
BgF=matrix(FF,Bg)
check('basis_distortion_is_isospectral', (M*BgF*M.inverse()).charpoly()==BgF.charpoly())
norm=M.transpose()*M
energy=M.transpose()*BgF*M
check('congruence_with_correct_norm_is_isospectral',
      (matrix(FF,lam*identity_matrix(Pol,2))-norm.inverse()*energy).det()==lam**2+lam-1)
check('unnormalized_congruence_is_not_a_spectral_change',
      (lam*identity_matrix(FF,2)-energy).det()!=lam**2+lam-1)
check('common_lapse_only_scales_golden_spectrum',
      (lam*identity_matrix(Pol,2)-lapse*matrix(Pol,Bg)).det()==lam**2+lapse*lam-lapse**2)
check('common_lapse_preserves_nonzero_spectral_ratio', (-lapse*phi)/(lapse/phi)==-phi**2)

# Conductance control on the compression-labelled odd pair from letter section 6.
check('actual_compression_pair_is_7_8',pairs[1]==(7,8))
left,right=pairs[1]
bvec=V.column(1)
conductance=(G*B)[left,right]
check('compression_pair_has_positive_conductance',conductance>0)
H=3*identity_matrix(QQ,15)-B
edge_laplacian=conductance*G.inverse()*bvec.column()*bvec.row()
Hs=matrix(Pol,H)-(1-s)*matrix(Pol,edge_laplacian)
ones=vector(Pol,[1]*15)
check('edge_deformation_preserves_Ward_photon',Hs*ones==0)
check('edge_deformation_preserves_selfadjointness',matrix(Pol,G)*Hs==Hs.transpose()*matrix(Pol,G))
check('edge_deformation_preserves_mirror_parity',Hs*matrix(Pol,W)==matrix(Pol,W)*Hs)
H0=Hs.subs({s:0})
check('edge_removed_endpoint_has_nonnegative_conductances',
      all(H0[i,j]<=0 for i in range(15) for j in range(15) if i!=j))
Hg=matrix(FF,V).solve_right(matrix(FF,Hs)*matrix(FF,V))
B_eff=3*identity_matrix(FF,2)-Hg
edge_poly=(lam*identity_matrix(FF,2)-B_eff).det()
print('Compression-edge effective golden polynomial:',edge_poly,flush=True)
check('compression_edge_clock_polynomial',edge_poly==lam**2+(2*s-1)*lam-1)
check('compression_edge_half_weight_is_nongolden',edge_poly.subs({s:QQ(1)/2})==lam**2-1)
check('compression_edge_zero_weight_reverses_golden_polynomial',edge_poly.subs({s:0})==lam**2-lam-1)
check('compression_edge_full_weight_recovers_golden_polynomial',edge_poly.subs({s:1})==lam**2+lam-1)
Z=diagonal_matrix(FF,[1,-1])
check('compression_edge_family_has_exact_reflection_identity',
      B_eff.subs({s:1-s})==-Z*B_eff*Z)
check('compression_edge_reciprocal_pair_survives',B_eff.det()==-1)

# Exact one-component observation of the unchanged two-eigenvalue parent.
D=diagonal_matrix(K,[1/phi,-phi])
E=matrix(K,[[1,1],[-1/phi,phi]])
check('diagonal_clock_is_actual_golden_block_in_eigenbasis', matrix(K,Bg)*E==E*D)
rot=matrix(FF,[[(1-u**2)/(1+u**2),2*u/(1+u**2)],
               [-2*u/(1+u**2),(1-u**2)/(1+u**2)]])
check('moving_clock_frame_is_orthogonal',rot*rot.transpose()==identity_matrix(FF,2))
rotated=rot*matrix(FF,D)*rot.transpose()
aa,bb,dd=rotated[0,0],rotated[0,1],rotated[1,1]
check('projected_clock_leakage', bb**2==20*u**2*(1-u**2)**2/(1+u**2)**4)
check('non_golden_observation_has_nonzero_hidden_coupling',
      bb.subs({u:QQ(1)/3})!=0 and aa.subs({u:QQ(1)/3}) not in [1/phi,-phi])
schur=(lam-aa)*(lam-dd)-bb**2
check('exact_observed_resolvent_retains_parent_poles',schur==lam**2+lam-1)
J=matrix(K,[[1,1],[-1,1]])
mid=J*D*J.transpose()/2
check('equal_mixture_apparent_rate_is_minus_half',mid[0,0]==-QQ(1)/2)
check('equal_mixture_memory_coupling_squared_is_five_fourths',mid[0,1]**2==QQ(5)/4)
check('equal_mixture_is_not_autonomous',mid[0,1]!=0)

# Metric controls: coordinates (time, x, y, z), signature (-,+,+,+).
tt,xx,yy,zz,kk = sp.symbols('t x y z k', real=True)
coords=(tt,xx,yy,zz)
sf=sp.Function('s')(xx)
nf=sp.Function('N')(xx)


def geometry(metric):
    size=metric.rows
    inv=sp.simplify(metric.inv())
    Gamma={}
    for a in range(size):
        for b in range(size):
            for cc in range(size):
                Gamma[a,b,cc]=sp.simplify(sum(inv[a,d]*(
                    sp.diff(metric[d,cc],coords[b])+sp.diff(metric[d,b],coords[cc])
                    -sp.diff(metric[b,cc],coords[d])) for d in range(size))/2)
    riemann={}
    for a in range(size):
        for b in range(size):
            for cc in range(size):
                for d in range(size):
                    riemann[a,b,cc,d]=sp.simplify(
                        sp.diff(Gamma[a,d,b],coords[cc])-sp.diff(Gamma[a,cc,b],coords[d])
                        +sum(Gamma[a,cc,e]*Gamma[e,d,b]-Gamma[a,d,e]*Gamma[e,cc,b]
                             for e in range(size)))
    ricci=sp.Matrix(size,size,lambda b,d:sum(riemann[a,b,a,d] for a in range(size)))
    scalar=sp.simplify(sum(inv[a,b]*ricci[a,b] for a in range(size) for b in range(size)))
    mixed=sp.simplify(inv*ricci-scalar*sp.eye(size)/2)
    return {'Riemann':riemann,'Ricci':ricci,'scalar':scalar,'Einstein_mixed':mixed,'Gamma':Gamma}


g=sp.diag(-nf**2,1,1,sf**2)
geom=geometry(g)
expected=-2r*(sp.diff(nf,xx,2)/nf+sp.diff(sf,xx,2)/sf+sp.diff(nf,xx)*sp.diff(sf,xx)/(nf*sf))
check('coframe_Ricci_scalar',sp.simplify(geom['scalar']-expected)==0)
check('coframe_determinant',g.det()==-nf**2*sf**2)
check('coframe_not_inverse_jump_tensor',g.inv()[3,3]==1r/sf**2 and g[3,3]==sf**2)

Y=sp.Matrix([tt,xx,yy,sf*zz])
jac=Y.jacobian(coords)
gcoord=sp.simplify(jac.T*sp.diag(-1,1,1,1)*jac)
coordgeom=geometry(gcoord)
check('coordinate_projection_has_required_cross_term',gcoord[1,3]==zz*sf*sp.diff(sf,xx))
check('integrable_coordinate_distortion_is_flat',all(v==0 for v in coordgeom['Riemann'].values()))

shared=sp.simplify(geom['scalar'].subs(nf,sf).doit())
check('shared_coframe_scalar',sp.simplify(shared+4r*sp.diff(sf,xx,2)/sf+2r*(sp.diff(sf,xx)/sf)**2)==0)
exponential=sp.exp(-kk*xx)
expR=sp.simplify(shared.subs(sf,exponential).doit())
expG=sp.simplify(geom['Einstein_mixed'].subs({nf:exponential,sf:exponential}).doit())
check('exponential_shared_coframe_finite_curvature',expR==-6r*kk**2)
check('exponential_shared_coframe_Einstein_tensor',expG==sp.diag(kk**2,kk**2,3r*kk**2,kk**2))
gexp=g.subs({nf:exponential,sf:exponential})
expRiemann={key:sp.simplify(value.subs({nf:exponential,sf:exponential}).doit())
            for key,value in geom['Riemann'].items()}
kretschmann=sp.simplify(sum(gexp[a,a]*value**2/(gexp[b,b]*gexp[cc,cc]*gexp[d,d])
                           for (a,b,cc,d),value in expRiemann.items()))
check('exponential_shared_coframe_Kretschmann',kretschmann==12r*kk**4)
check('exponential_shared_coframe_not_pure_cosmological_vacuum',sp.simplify(expG[2,2]-expG[0,0])==2r*kk**2)
linearR=sp.simplify(shared.subs(sf,xx).doit())
check('finite_linear_shared_collapse_has_divergent_curvature',linearR==-2r/xx**2)

# Canonical scalar control, units 8*pi*G=1; not the thesis perfect-square action.
gradient=sp.Matrix([0,0,sp.sqrt(2)*kk,0])
gradnorm=(gradient.T*gexp.inv()*gradient)[0]
Tcov=gradient*gradient.T-gexp*gradnorm/2
Tmixed=sp.simplify(gexp.inv()*Tcov)
check('canonical_scalar_plus_negative_Lambda_supports_control_metric',
      sp.simplify(expG-2r*kk**2*sp.eye(4)-Tmixed)==sp.zeros(4))
check('control_scalar_wave_equation',
      sum(sp.diff(exponential**2*(gexp.inv()*gradient)[i],coords[i]) for i in range(4))==0)
check('static_clock_proper_time_factor',gexp[0,0]==-exponential**2)

# Binary orientation variables on the SP-04 triangular network.
flip=matrix(QQ,[[0,1],[1,0]])
check('binary_pixel_swap_is_an_involution',flip**2==identity_matrix(QQ,2))
check('binary_pixel_parity_eigenvalues',flip.charpoly()==polygen(QQ)**2-1)
triples=list(itertools.product([-1,1],repeat=3))
triangle_energies=[a*b+b*cc+cc*a for a,b,cc in triples]
check('binary_triangle_bond_product_is_positive',all((a*b)*(b*cc)*(cc*a)==1 for a,b,cc in triples))
check('binary_triangle_antialignment_frustration',min(triangle_energies)==-1 and triangle_energies.count(-1)==6)
hexagons=list(itertools.product([-1,1],repeat=6))
check('binary_hexagon_ring_can_alternate',sum(all(h[i]*h[(i+1)%6]==-1 for i in range(6)) for h in hexagons)==2)
sites=list(itertools.product(range(6),repeat=2))
tri_edges=set()
tri_faces=set()
face_orientation={}
for a,b in sites:
    for da,db in [(1,0),(0,1),(1,1)]:
        tri_edges.add(tuple(sorted([(a,b),((a+da)%6,(b+db)%6)])))
    face_up=tuple(sorted([(a,b),((a+1)%6,b),((a+1)%6,(b+1)%6)]))
    face_down=tuple(sorted([(a,b),(a,(b+1)%6),((a+1)%6,(b+1)%6)]))
    tri_faces.update([face_up,face_down])
    face_orientation[face_up]=1
    face_orientation[face_down]=-1
signs={site:(-1)**site[0] for site in sites}
check('binary_test_uses_SP04_triangular_mesh_counts',(len(sites),len(tri_edges),len(tri_faces))==(36,108,72))
check('binary_stripe_state_has_one_frustrated_bond_per_triangle',
      all(sum(signs[face[i]]*signs[face[(i+1)%3]]==1 for i in range(3))==1 for face in tri_faces))
check('binary_stripe_state_saturates_one_third_frustration_bound',
      sum(signs[a]*signs[b]==1 for a,b in tri_edges)==36)
check('global_binary_flip_preserves_all_bond_products',
      all((-signs[a])*(-signs[b])==signs[a]*signs[b] for a,b in tri_edges))

# Local internal half-turn in the selected plane; site centres do not move.
Turn=PolynomialRing(QQ,names=('a','b','adot','bdot'))
pa,pb,padot,pbdot=Turn.gens()
qvec=matrix(Turn,U)*vector(Turn,[pa,pb])
qdot=matrix(Turn,U)*vector(Turn,[padot,pbdot])
inplane_halfturn=-matrix(QQ,Q)+matrix(QQ,Pn)
check('inplane_halfturn_is_involution',inplane_halfturn**2==identity_matrix(QQ,3))
check('inplane_halfturn_keeps_normal_and_flips_internal_vector',
      inplane_halfturn*n==n and matrix(Turn,inplane_halfturn)*qvec==-qvec)
check('internal_orbit_stays_in_sheet',vector(Turn,n)*qvec==0 and vector(Turn,n)*qdot==0)
check('half_cycle_preserves_circulation_not_time_reversal',
      (-qvec).cross_product(-qdot)==qvec.cross_product(qdot)
      and qvec.cross_product(-qdot)==-qvec.cross_product(qdot))

# Black-hole cells on triangular faces, not vertices (Tom's clarification).
faces=sorted(tri_faces)
dual_edges=[(i,j) for i in range(len(faces)) for j in range(i+1,len(faces))
            if len(set(faces[i]).intersection(faces[j]))==2]
check('triangle_cell_dual_has_72_cells_108_links',(len(faces),len(dual_edges))==(72,108))
check('triangle_cell_dual_has_three_neighbours_each',
      all(sum(i in edge for edge in dual_edges)==3 for i in range(len(faces))))
check('triangle_cell_signs_can_antialign_on_every_link',
      all(face_orientation[faces[i]]*face_orientation[faces[j]]==-1 for i,j in dual_edges))
check('six_triangle_cells_surround_each_lattice_vertex',
      all(sum(vertex in face for face in faces)==6 for vertex in sites))
Cfcc=matrix(QQ,[[1,1,0],[1,0,1],[0,1,1]])
triad=Q*Cfcc
mirror=matrix(QQ,[[0,1,0],[1,0,0],[0,0,1]])
mirror2=U.solve_right(mirror*U)
check('three_projected_axes_are_rank_two_and_sum_zero',triad.rank()==2 and sum(triad.columns())==0)
check('projected_axes_have_120_degree_pairwise_angles',
      all(triad.column(i)*triad.column(j)==-QQ(1)/3 for i,j in itertools.combinations(range(3),2)))
check('inplane_reflection_preserves_triangle_and_swaps_two_axes',
      mirror*triad.column(0)==triad.column(0)
      and mirror*triad.column(1)==triad.column(2)
      and mirror*triad.column(2)==triad.column(1))
check('inplane_reflection_is_orientation_reversing_involution',
      mirror2**2==identity_matrix(QQ,2) and mirror2.det()==-1 and mirror*n==n)
check('inplane_reflection_reverses_circulation',
      (matrix(Turn,mirror)*qvec).cross_product(matrix(Turn,mirror)*qdot)==-qvec.cross_product(qdot))
check('halfturn_does_not_preserve_the_same_triangle_support',
      {tuple(-v) for v in triad.columns()}!={tuple(v) for v in triad.columns()})

input_paths=[source.parent/'196_elser_sloane_projected_moment_bridge.sage',
             source.parent/'198_golden_chiral_111_bulk_alignment.sage',
             source.parent/'201_collective_triangular_sheet.sage',
             source.parents[2]/'11_qm_brandt_arithmetic/sage/181_gravity_q7_projection_audit.sage',
             source.parents[2]/'11_qm_brandt_arithmetic/sage/182_e8_bridge_and_field_equation_obstruction.sage']
payload={'experiment':'PG-01','check_count':len(checks),'all_pass':all(item['passed'] for item in checks),
         'checks':checks,'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'input_sha256':{str(p.relative_to(source.parents[2])):hashlib.sha256(p.read_bytes()).hexdigest() for p in input_paths},
         'finite_projection':{'rank_at_s_zero_lapse_one':3,'rank_at_s_zero_lapse_zero':2,
             'clock_transverse_carrier':'unchanged by Q+s*P111',
             'parent_row_space':'unchanged for nonzero s and lapse'},
         'clock':{'common_lapse_polynomial':'lambda^2+N*lambda-N^2',
             'compression_edge_polynomial':str(edge_poly),
             'compression_edge_conductance':str(conductance),
             'compression_edge_assumption':'weight factor s is specified, not derived from the projected geometry',
             'equal_mixture_compressed_value':'-1/2','equal_mixture_hidden_coupling_squared':'5/4',
             'exact_observed_resolvent_denominator':'lambda^2+lambda-1'},
         'coframe':{'metric':'diag(-N(x)^2,1,1,s(x)^2)',
             'Ricci_scalar':str(geom['scalar']),'shared_Ricci_scalar':str(shared),
             'exponential_shared_Ricci_scalar':str(expR),'exponential_shared_Einstein_mixed':str(expG),
             'linear_shared_Ricci_scalar':str(linearR),'exponential_Kretschmann':str(kretschmann),
             'supporting_control':'8*pi*G=1; canonical scalar sqrt(2)*k*y; Lambda=-2*k^2'},
         'binary_sheet':{'variables':'site orientation signs, not derived black-hole degrees of freedom',
             'user_clarification':'each triangular face is one parent black-hole cell; three axes projected in plane',
             'face_cell_dual':'72 cells, 108 links, degree 3, bipartite honeycomb',
             'face_cell_antialignment':'possible on every shared-edge link; vertex-frustration control does not apply',
             'triangle_preserving_involution':'reflection fixes one projected axis, swaps two, reverses planar circulation',
             'minimal_inplane_control':'q -> -q, qdot -> -qdot; preserves axial circulation',
             'triangular_mesh_counts':[36,108,72],
             'antialigning_model':'sum over nearest bonds J*sigma_i*sigma_j with J>0',
             'minimum_frustrated_bond_fraction':'1/3 on the periodic triangular mesh',
             'global_flip':'all bond products invariant; no update timescale derived'},
         'scope':['exploratory controls, not a derived projection dynamics',
                  'no 8D Myers-Perry metric or horizon reduction established',
                  'shared lapse N=s and exponential profile are specified assumptions',
                  'coframe metric is not identified with inverse of the fixed-weight jump second moment',
                  'canonical control scalar is not identified with the thesis perfect-square field',
                  'no chapter or correspondence edits in this experiment']}
output=source.parent/'_out'/'202_projection_gravity_clock_test.json'
output.write_text(json.dumps(payload,indent=2,default=lambda value:int(value))+'\n')
print(json.dumps({'checks':len(checks),'all_pass':payload['all_pass'],'output':str(output)}))
