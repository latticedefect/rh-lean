"""Cell-scale ansatz, perfect-square action, Ricci tangent and metric transport; 2026-09-06."""
from sage.all import *
from pathlib import Path
import json, hashlib
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
out=src.parent/'_out'; checks=[]; data={}
def check(name,ok):
    checks.append({'name':name,'passed':bool(ok)})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name
BM=BrandtModule(167); B=matrix(QQ,BM.hecke_matrix(2)); n=15
I=identity_matrix(QQ,n); one=vector(QQ,[1]*n)
D=diagonal_matrix(QQ,BM.monodromy_weights()); M=D.inverse()
L=I-B/3
f=B.charpoly(); t=f.parent().gen(); gold=t*t+t-1; r=f//gold
Pg=(r*r.inverse_mod(gold))(B); U=I-2*Pg
def field_model(x):
    X=diagonal_matrix(x); W=X*B*X; d=W*one
    P=diagonal_matrix([1/v for v in d])*W
    pi=vector(QQ,[d[i]/D[i,i] for i in range(n)]); pi/=sum(pi)
    g=diagonal_matrix(pi); residual=vector(QQ,[((I-P)*x)[i]/x[i] for i in range(n)])
    action=residual*g*residual/2
    return W,d,P,pi,g,residual,action
x=vector(QQ,[1+QQ((i+1)**2)/101 for i in range(n)])
for label,z in [('uniform',one),('generic',x),('sheet_even',(x+U*x)/2)]:
    W,d,P,pi,g,R,F=field_model(z)
    check('ward_'+label,P*one==one and (I-P)*one==0)
    check('born_pairing_'+label,g*P==P.transpose()*g and all(v>0 for v in pi))
    X=diagonal_matrix(z)
    check('energy_form_congruence_'+label, g*(3*P)==3*X*M*B*X/sum(d[i]/D[i,i] for i in range(n)))
    check('scalar_scale_invariance_'+label,field_model(7*z)[2]==P and field_model(7*z)[-1]==F)
    check('perfect_square_positive_'+label,F>=0 and ((F==0)==(label=='uniform')))
    if label=='sheet_even': check('sheet_parity_preserved',P*U==U*P)
    if label=='generic': check('generic_scale_does_not_preserve_sheet',P*U!=U*P)
    data[label]={'action':str(F),'residual':list(map(str,R))}
check('connected_scalar_kernel_only_constant',L.rank()==14 and L*one==0)
Hess=L.transpose()*M*L
check('scale_action_hessian_rank14',Hess.rank()==14 and Hess*one==0)
check('golden_squared_kinetic_trace27',((3*I-B)**2*Pg).trace()==27)
evs=sorted(B.charpoly().roots(AA,multiplicities=False))
check('base_Krein_inertia_8_7',sum(v>0 for v in evs)==8 and sum(v<0 for v in evs)==7)
check('odd_sheet_selects_golden_pair',Pg.rank()==2 and (I-U)/2==Pg and gold(B)*Pg==0 and Pg*one==0)
cusp=[v for v in evs if v!=3]; best=max(cusp)
check('lowest_scalar_excitation_is_not_golden',gold(best)!=0 and best>AA((sqrt(5)-1)/2))
data['lowest_scalar_mode']={'lambda':str(best),'kinetic':str((1-best/3)**2),'golden':False}
v=vector(QQ,[((i*i+2*i)%7)-3 for i in range(n)])
Gamma=vector(QQ,[sum((B[i,j]/3)*(v[j]-v[i])**2 for j in range(n))/2 for i in range(n)])
check('discrete_exponential_second_order',L*vector([a*a for a in v])/2-vector([v[i]*(L*v)[i] for i in range(n)])==-Gamma)
old=json.loads((out/'chemical_ricci_relationship.json').read_text())
support=[(i,j) for i in range(n) for j in range(i,n) if B[i,j]!=0]
E=matrix(QQ,len(support),n)
Wd=matrix(QQ,old['initial']['Wdot'])
vel=vector(QQ,[Wd[i,j]/B[i,j] for i,j in support])
for row,(i,j) in enumerate(support): E[row,i]+=1; E[row,j]+=1
rank=E.rank(); arank=E.augment(vel.column()).rank()
check('Ricci_not_pure_cell_scale',arank>rank)
scale_velocity=(E.transpose()*E).inverse()*E.transpose()*vel
shape_velocity=vel-E*scale_velocity
check('exact_scale_shape_decomposition',E.transpose()*shape_velocity==0 and shape_velocity!=0 and E*scale_velocity+shape_velocity==vel)
data['scale_shape']={'scalar_rank':int(rank),'shape_dimension':int(len(support)-rank),
 'scale_velocity':list(map(str,scale_velocity)),'shape_velocity':list(map(str,shape_velocity))}
witness=next(y for y in E.left_kernel().basis() if y*vel!=0)
data['ricci_scale_obstruction']={'support':support,'scale_rank':int(rank),'augmented_rank':int(arank),
 'witness':list(map(str,witness)),'witness_value':str(witness*vel)}
g=diagonal_matrix(QQ,[QQ(1)/D[i,i] for i in range(n)]); g/=g.trace()
gd=diagonal_matrix(QQ,old['initial']['pidot'])
Tdot=matrix(QQ,old['initial']['Tdot'])
connection=g.inverse()*gd/2; H=3*I-B
check('Born_time_dependent_metric_connection',gd-connection.transpose()*g-g*connection==0 and H.transpose()*g==g*H)
K=g*B; Kd=gd*B+g*Tdot
moving_krein=Kd-connection.transpose()*K-K*connection
check('frozen_Krein_norm_not_automatically_conserved',moving_krein!=0)
data['moving_krein_residual_rank']=int(moving_krein.rank())
u=QQ(1)/10
weight=lambda lam:1/(1-u*lam+2*u*u)
check('chemical_local_factor_not_golden_selector',weight(best)>weight(AA((sqrt(5)-1)/2)) and weight(3)>weight(best))
F=QuadraticField(5,'r5'); phi=(1+F.gen())/2
eta=matrix(F,[[0,1],[1,0]]); golden_boost=diagonal_matrix(F,[phi**2,phi**(-2)])
check('squared_golden_unit_preserves_O11_form',golden_boost.transpose()*eta*golden_boost==eta and golden_boost.det()==1)
Gswap=matrix(F,[[0,1],[1,0]])
check('field_exchange_inverts_golden_boost',Gswap*golden_boost*Gswap==golden_boost.inverse())
data['checks']=checks; data['all_pass']=all(c['passed'] for c in checks)
data['source_sha256']=hashlib.sha256(src.read_bytes()).hexdigest()
(out/'cell_scale_ward_krein_model.json').write_text(json.dumps(data,indent=2,default=str))
print(json.dumps({'checks':len(checks),'all_pass':data['all_pass'],
 'ricci_obstruction':data['ricci_scale_obstruction'],'lowest_mode':data['lowest_scalar_mode']},indent=2,default=str))
