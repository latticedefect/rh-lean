"""Existing involutions and a conditional parity completion, 2026-09-12."""
from sage.all import *
from pathlib import Path
import json
import hashlib

checks=[]
def check(name,condition):
    ok=bool(condition); checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

K=QuadraticField(5,'q',embedding=AA(5).sqrt());q=K.gen();phi=(1+q)/2
I=identity_matrix(K,2);Bg=matrix(K,[[0,-1],[-1,-1]])
Z=(2*Bg+I)/q;J=matrix(K,[[0,-1],[1,0]]);X=J*Z;Hg=3*I-Bg
check('source_parity_involution',Z**2==I)
check('source_exchange_involution',X**2==I)
check('exchange_reverses_parity',X*Z*X==-Z)
check('parity_preserves_fixed_golden_operator',Z*Bg==Bg*Z)
check('exchange_reflects_fixed_golden_operator',X*Bg*X==-I-Bg)
check('exchange_reflects_positive_Hamiltonian',X*Hg*X==7*I-Hg)
check('exchange_is_not_fixed_Hamiltonian_symmetry',X*Hg!=Hg*X)
Phase=PolynomialRing(K,names=('x','y','px','py','w'))
x,y,px,py,w=Phase.gens();pos=vector(Phase,[x,y]);mom=vector(Phase,[px,py])
mirror=matrix(Phase,Z);pos2=mirror*pos;mom2=mirror*mom
cross=lambda u,v:u[0]*v[1]-u[1]*v[0]
check('mirror_reverses_internal_angular_momentum',cross(pos2,mom2)==-cross(pos,mom))
check('mirror_preserves_isotropic_phase_energy',pos2.dot_product(pos2)+mom2.dot_product(mom2)==pos.dot_product(pos)+mom.dot_product(mom))
I2=identity_matrix(K,2);O2=zero_matrix(K,2)
symplectic=block_matrix([[O2,I2],[-I2,O2]])
mirror_phase=block_diagonal_matrix(Z,Z);time_phase=block_diagonal_matrix(I2,-I2)
check('internal_mirror_is_canonical',mirror_phase.transpose()*symplectic*mirror_phase==symplectic)
check('ordinary_time_reversal_is_anti_canonical',time_phase.transpose()*symplectic*time_phase==-symplectic)
velocity2=mom2+2*w*matrix(Phase,J)*pos2
check('moving_mirror_circulation_correction',cross(pos2,velocity2)==-cross(pos,mom)+2*w*pos.dot_product(pos))
Hdouble=block_diagonal_matrix(Hg,X*Hg*X)
T=block_matrix([[zero_matrix(K,2),X],[X,zero_matrix(K,2)]])
check('paired_orientation_involution',T*T==identity_matrix(K,4))
check('paired_orientation_Hamiltonian_symmetry',T*Hdouble==Hdouble*T)
check('paired_Hamiltonian_retains_positive_spectrum',Hdouble.charpoly()==Hg.charpoly()**2 and (7-q)/2>0)

module=BrandtModule(167)
B=matrix(K,module.hecke_matrix(2));W=matrix(K,module.hecke_matrix(167))
G=diagonal_matrix(K,[1/K(w) for w in module.monodromy_weights()]);H=3*identity_matrix(K,15)-B
pairs=[]
for j in range(15):
    hit=[i for i in range(15) if W[i,j]!=0]
    if len(hit)==1 and j<hit[0]:pairs.append((j,hit[0]))
V=matrix(K,15,len(pairs),lambda i,j:1 if i==pairs[j][0] else (-1 if i==pairs[j][1] else 0))
p=V*vector(K,[1,-1/phi]);m=V*vector(K,[1,phi])
check('Atkin_Lehner_same_parity_on_both_golden_modes',W*p==-p and W*m==-m)
P=PolynomialRing(K,names=('eps','xi','lam'));eps,xi,lam=P.gens()
s=eps*vector(P,p)+xi*vector(P,m)
gamma=vector(P,[sum(B[i,j]*(s[i]-s[j])**2 for j in range(15))/2 for i in range(15)])
Q=matrix(P,H)*s-lam*gamma
action=Q.dot_product(matrix(P,G)*Q)/2
check('original_action_allows_odd_negative_mode_coupling',action.derivative(xi).subs({xi:0})==(25*q-53)*lam**2*eps**3/2)
check('Atkin_Lehner_reversal_does_not_forbid_coupling',action.subs({eps:-eps,xi:-xi})==action)
even=(action+action.subs({xi:-xi}))/2
check('parity_completed_action_is_even',even.subs({xi:-xi})==even)
check('parity_completion_removes_negative_direction_force',even.derivative(xi).subs({xi:0})==0)
check('parity_completion_really_changes_interacting_action',even!=action)
check('free_golden_action_preserved',even.subs({lam:0})==action.subs({lam:0}))
check('parity_completion_is_idempotent',(even+even.subs({xi:-xi}))/2==even)
pair_coefficient=even.monomial_coefficient(eps**2*xi**2*lam**2)
check('even_mixed_pair_interaction_remains',pair_coefficient!=0)

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
out=src.parent/'_out'/'involution_interaction_completion_2026_09_12.json'
payload={'checks':checks,'exact_checks':len(checks),'all_pass':all(x['passed'] for x in checks),
         'removed_odd_part':str(action-even),
         'remaining_mixed_pair_coefficient':str(pair_coefficient),
         'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'scope':'Existing Z and X algebra, a paired linear Hamiltonian, and an explicitly modified parity-even interaction. No derivation of that modification from the bulk or continuum constraints.'}
out.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'output':str(out)}))
