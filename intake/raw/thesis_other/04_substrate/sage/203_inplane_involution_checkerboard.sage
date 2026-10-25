"""IC-01: phase-dressed internal involutions on triangular cells, 2026-09-09."""

from sage.all import *
from pathlib import Path
import hashlib
import itertools
import json

source=Path(__file__).resolve()
if source.name.endswith('.sage.py'):
    source=source.with_suffix('')
checks=[]


def check(name,condition):
    passed=bool(condition)
    checks.append({'name':name,'passed':passed})
    print(('PASS ' if passed else 'FAIL ')+name,flush=True)
    assert passed,name


K=QuadraticField(5,'sqrt5',embedding=AA(5).sqrt())
sqrt5=K.gen()
I=identity_matrix(K,2)
Bg=matrix(K,[[0,-1],[-1,-1]])
Z=(2*Bg+I)/sqrt5
J=matrix(K,[[0,-1],[1,0]])
X=J*Z
check('source_golden_polynomial',Bg**2+Bg==I)
check('source_channel_involutions',Z**2==I and X**2==I and Z.transpose()==Z and X.transpose()==X)
check('source_channels_anticommute',Z*X+X*Z==0)
check('quarterturn_is_not_the_involution',J**2==-I)
P=PolynomialRing(K,names=('u','v','lambda'))
u,v,lam=P.gens()
F=P.fraction_field()
IF=matrix(F,I)
JF=matrix(F,J)


def rot(t):
    return matrix(F,[[(1-t*t)/(1+t*t),-2*t/(1+t*t)],
                     [2*t/(1+t*t),(1-t*t)/(1+t*t)]])


def frame(t):
    r=rot(t)
    return [r*matrix(F,O)*r.transpose() for O in [Z,X]]


def frob2(A):
    return (A.transpose()*A).trace()


def bond_energy(left,right,T):
    return sum(frob2(Or*T-T*Ol) for Ol,Or in zip(left,right))/8


Ru=rot(u)
Mu=frame(u)[0]
check('phase_frame_is_orthogonal',Ru*Ru.transpose()==IF)
check('phase_dressed_mirror_is_involution',Mu**2==IF)
check('mirror_is_circle_preserving',Mu.transpose()*Mu==IF)
check('noncentral_mirror_has_opposite_parity_lines',Mu.trace()==0 and Mu.det()==-1)
check('fixed_sheet_parity_has_no_phase_dressing',Ru*(-IF)*Ru.transpose()==-IF)
check('noncentral_mirror_really_changes',Mu.subs({u:QQ(1)/3})!=matrix(F,Z))
check('opposite_mirror_is_also_involution',(-Mu)**2==IF)
check('opposite_mirrors_are_quarterturn_related',JF*Mu*JF.transpose()==-Mu)
check('opposite_companion_channels_are_quarterturn_related',
      JF*frame(u)[1]*JF.transpose()==-frame(u)[1])
dMu=JF*Mu-Mu*JF
check('phase_derivative_has_fixed_norm',frob2(dMu)==8)
check('involution_constraint_derivative',dMu*Mu+Mu*dMu==0)

left=frame(u)
right=[-O for O in frame(v)]
sin_difference=2*(v-u)*(1+u*v)/((1+u*u)*(1+v*v))
E=bond_energy(left,right,JF)
check('opposite_frame_link_energy_is_two_sin_squared',E==2*sin_difference**2)
check('checkerboard_equal_phase_has_zero_link_cost',E.subs({v:u})==0)
check('same_frames_identity_link_has_same_phase_energy',bond_energy(left,frame(v),IF)==E)
check('identity_link_penalizes_opposite_channels',bond_energy(left,[-O for O in left],IF)==2)
check('quarterturn_link_penalizes_same_channels',bond_energy(left,left,JF)==2)
check('transport_sign_is_invisible_to_bond_energy',bond_energy(left,right,-JF)==E)
adaptive=rot(v)*JF*rot(u).transpose()
check('freely_adapting_links_remove_phase_mismatch_cost',bond_energy(left,right,adaptive)==0)
check('pure_amplitude_sign_link_also_has_zero_cost',bond_energy(left,left,-IF)==0)

# Positive normalized pair action S=kappa/2 <vec(T)/sqrt(2),H vec(T)/sqrt(2)>.
def vec(A):
    return vector(F,[A[i,j] for j in range(2) for i in range(2)])

def residual(Ol,Or):
    return Ol.tensor_product(IF)-IF.tensor_product(Or.transpose())

Hpair=sum(D.transpose()*D for D in [residual(Ol,Or) for Ol,Or in zip(left,right)])/2
check('bond_energy_matches_existing_normalized_pair_action',(vec(JF)*Hpair*vec(JF))/4==E)
series=PowerSeriesRing(QQ,'z',default_prec=6)
z=series.gen()
check('phase_energy_has_positive_relative_Hessian',(2*z.sin()**2)[2]==2)
delta=SR.var('delta_ic01')
check('phase_force_is_two_sin_double_difference',
      (diff(2*sin(delta)**2,delta)-2*sin(2*delta)).simplify_trig()==0)
check('uniform_phase_motion_has_no_bond_force',sin(2*delta).subs({delta:0})==0)

# Honeycomb dual of the triangular tiling, with one cell per triangular face.
sites=list(itertools.product(range(6),repeat=2))
orientation={}
for a,b in sites:
    up=tuple(sorted([(a,b),((a+1)%6,b),((a+1)%6,(b+1)%6)]))
    down=tuple(sorted([(a,b),(a,(b+1)%6),((a+1)%6,(b+1)%6)]))
    orientation[up]=1
    orientation[down]=-1
faces=sorted(orientation)
edges=[(i,j) for i in range(len(faces)) for j in range(i+1,len(faces))
       if len(set(faces[i]).intersection(faces[j]))==2]
eps=vector(QQ,[orientation[f] for f in faces])
Adj=matrix(QQ,len(faces))
for i,j in edges:
    Adj[i,j]=Adj[j,i]=1
L=3*identity_matrix(QQ,len(faces))-Adj
S=diagonal_matrix(QQ,eps)
one=vector(QQ,[1]*len(faces))
check('triangular_face_cells_form_72_cell_108_link_graph',(len(faces),len(edges))==(72,108))
check('each_triangle_has_three_edge_neighbours',Adj*one==3*one)
check('checkerboard_opposite_on_every_shared_edge',all(eps[i]*eps[j]==-1 for i,j in edges))
check('cell_graph_is_connected',L.rank()==71)
check('constant_phase_zero_mode',L*one==0)
check('relative_sublattice_mode_has_eigenvalue_six',L*eps==6*eps)
check('bipartite_Laplacian_symmetry',S*L*S==6*identity_matrix(QQ,72)-L)
inc=matrix(QQ,len(edges),72)
for k,(i,j) in enumerate(edges):
    inc[k,i]=1
    inc[k,j]=-1
check('collective_phase_Hessian_has_Gram_factor',inc.transpose()*inc==L)
frames=[I if e==1 else J for e in eps]
transport=lambda j,i:frames[j]*frames[i].transpose()
check('reverse_links_are_inverses',all(transport(i,j)*transport(j,i)==I for i,j in edges))
check('all_checkerboard_links_intertwine_both_channels',
      all(eps[j]*O*transport(j,i)==transport(j,i)*eps[i]*O for i,j in edges for O in [Z,X]))
hex_holonomies=[]
for vertex in sites:
    ring=[i for i,f in enumerate(faces) if vertex in f]
    path=[ring[0]]
    while len(path)<6:
        choices=[j for j in ring if Adj[path[-1],j]==1 and j not in path]
        assert choices
        path.append(choices[0])
    assert Adj[path[-1],path[0]]==1
    hol=I
    for a,b in zip(path,path[1:]+path[:1]):
        hol=transport(b,a)*hol
    hex_holonomies.append(hol)
check('all_36_hexagons_have_trivial_transport_holonomy',all(h==I for h in hex_holonomies))
flipped=list(eps)
flipped[0]*=-1
bad_links=sum(flipped[i]*flipped[j]==1 for i,j in edges)
check('one_wrong_binary_cell_costs_six_kappa',2*bad_links==6)
check('global_binary_reversal_preserves_checkerboard',all((-eps[i])*(-eps[j])==-1 for i,j in edges))

# Mirror compatibility with the old static or covariantly dressed golden block.
Blocal=Ru*matrix(F,Bg)*Ru.transpose()
check('dressed_golden_block_remains_golden',
      (lam*IF-Blocal).det()==lam**2+lam-1)
check('moving_mirror_commutes_with_dressed_golden_block',Mu*Blocal==Blocal*Mu)
check('moving_mirror_does_not_generically_commute_with_fixed_block',
      (Mu*matrix(F,Bg)-matrix(F,Bg)*Mu).subs({u:QQ(1)/3})!=0)
check('fixed_golden_commutator_norm',
      frob2(Mu*matrix(F,Bg)-matrix(F,Bg)*Mu)==10*(4*u*(1-u*u)/(1+u*u)**2)**2)

inputs=[source.parents[2]/'11_qm_brandt_arithmetic/sage/190_prism_cell_color_transport.sage',
        source.parent/'202_projection_gravity_clock_test.sage']
payload={'experiment':'IC-01','checks':checks,'check_count':len(checks),
         'all_pass':all(item['passed'] for item in checks),
         'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
         'input_sha256':{str(p.relative_to(source.parents[2])):hashlib.sha256(p.read_bytes()).hexdigest() for p in inputs},
         'geometry':'fixed triangular cells; internal circle and mirror, no rigid tile rotation',
         'mirror':'M_i=epsilon_i R(theta_i) M0 R(theta_i)^T; noncentral M0 required',
         'fixed_parity_control':'R(theta)(-I)R(theta)^T=-I',
         'link_energy':'2*kappa*sin(theta_j-theta_i)^2 for specified opposite-frame links',
         'phase_Hessian':'4*kappa*L_honeycomb; rank 71 on 72 cells',
         'wrong_cell_energy':'6*kappa with neighbouring phases and links held fixed',
         'kinetic_extension':'rho/2 sum theta_dot^2 is an additional assumption; rho>0',
         'scope':['no identification of M0 with the fixed metric-sign or sheet-parity operator',
                  'triangle-to-internal-positive-metric map is a model choice',
                  'links or constraints must be fixed physically to obtain a locking energy',
                  'freely adapting frame links make all phase configurations gauge equivalent',
                  'no physical Kerr involution, collapse dynamics or clock normalization derived',
                  'golden local spectrum persists under covariant dressing']}
out=source.parent/'_out'/'203_inplane_involution_checkerboard.json'
out.write_text(json.dumps(payload,indent=2,default=lambda value:int(value))+'\n')
print(json.dumps({'checks':len(checks),'all_pass':payload['all_pass'],'output':str(out)}))
