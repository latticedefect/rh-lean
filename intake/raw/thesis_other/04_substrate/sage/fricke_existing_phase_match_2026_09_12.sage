"""Match receipts 173 and 180 to the chiral lift without changing carriers silently."""
from sage.all import *
from pathlib import Path
import hashlib,json
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
base=src.parent; old=base.parent.parent/'11_qm_brandt_arithmetic/sage'; checks=[]
def check(name,condition):
    assert bool(condition),name
    checks.append(name)
K=CyclotomicField(8);z=K.gen();ii=z**2;rt2=z-z**3
I2=matrix(K,[[1,0],[0,1]]);X=matrix(K,[[0,1],[1,0]]);Z=matrix(K,[[1,0],[0,-1]])
I4=identity_matrix(K,4); g0=X.tensor_product(I2); chi=Z.tensor_product(I2); S=g0*chi
mod=BrandtModule(167);B=matrix(K,mod.hecke_matrix(2));W=matrix(K,mod.hecke_matrix(167));I15=identity_matrix(K,15)
G=diagonal_matrix(K,[1/w for w in mod.monodromy_weights()])
Q=diagonal_matrix(K,[0,0,0,0,1,0,-1,1,-1,0,0,0,0,0,0]);P=Q*Q
order=[4,7,6,8];E=matrix(K,15,4,lambda r,c:1 if r==order[c] else 0)
check('active embedding is a weighted isometry',E.conjugate_transpose()*G*E==I4 and E*E.conjugate_transpose()==P)
check('actual Fricke restricts to gamma zero',W*E==E*g0)
check('existing phase charge restricts to chirality',Q*E==E*chi)
check('composite WQ restricts to the original spinor lift',W*Q*E==E*S and (W*Q)**2==-P)
T=matrix(K,[[0,1],[1,1]]);A=E.conjugate_transpose()*G*B*E
check('existing active hopping is gamma zero times golden channel matrix',A==X.tensor_product(T))
check('golden channel equation',T*T-T==I2)
check('active hopping anticommutes with phase charge',A*chi+chi*A==zero_matrix(K,4))
rot=diagonal_matrix(K,[z**(-1),z**(-1),z,z])
check('quarter phase is unitary',rot.conjugate_transpose()*rot==I4)
check('phase dressed actual Fricke equals i times spinor lift',rot*g0*rot.conjugate_transpose()==ii*S)
At=rot*A*rot.conjugate_transpose()
check('same phase dresses hopping into pseudoscalar channel matrix',At==(ii*S)*I2.tensor_product(T))
check('phase dressing preserves the active characteristic polynomial',At.charpoly()==A.charpoly())
# Match the recorded 16 -> 4 spinor intertwiner, not only the 4x4 notation.
r=json.loads((base/'_out/fricke_dirac_cell_action_2026_09_12.json').read_text())
J=matrix(K,[[K(q) for q in row] for row in r['intertwiner_rows']])/(2*rt2)
check('stored spinor intertwiner is isometric',J.conjugate_transpose()*J==I4)
F=E*J.conjugate_transpose(); Slift=J*S*J.conjugate_transpose()
check('rank four spinor map intertwines restricted lift with WQ',F.rank()==4 and F*Slift==W*Q*F)
R=PolynomialRing(K,names=('omega','scale','lambda','u','v'));omega,scale,lam,u,v=R.gens()
Ar=A.change_ring(R);Cr=chi.change_ring(R);Sr=S.change_ring(R);Ir=identity_matrix(R,4)
D=scale*Ar+omega*Cr
check('existing connection gives exact chiral mass square',D*D==scale**2*Ar**2+omega**2*Ir)
Dr=rot.change_ring(R)*D*rot.conjugate_transpose().change_ring(R)
check('connection remains chirality bias in pseudoscalar frame',Dr==scale*ii*Sr*I2.tensor_product(T).change_ring(R)+omega*Cr)
Hbranch=scale*lam*ii*Sr+omega*Cr
check('each golden branch has stated energy square',Hbranch*Hbranch==((scale*lam)**2+omega**2)*Ir)
Pp=(Ir+Cr)/2;Pm=(Ir-Cr)/2;U=u*Ir-ii*v*Hbranch;Ud=u*Ir+ii*v*Hbranch
check('branch transition numerator is the golden squared mass',Pp*Ud*Pm*U*Pp==v*v*scale*scale*lam*lam*Pp)
Hfull=3*identity_matrix(R,15)-B.change_ring(R)-omega*Q.change_ring(R)
check('existing full graph resonance is retained',Hfull.det()==36*omega**2*(29*omega**2-165))
odd=E*(I4-g0)/2;even=E*(I4+g0)/2
check('odd exits vanish and even exits have rank two',((I15-P)*B*odd).is_zero() and ((I15-P)*B*even).rank()==2)
check('active four cell sector has exits',((I15-P)*B*E).rank()==2)
speed=ii*(Cr*g0.change_ring(R)-g0.change_ring(R)*Cr)*omega
check('existing mirror velocity is minus twice omega times iS',speed==-2*omega*ii*Sr)
check('locked flip functional is twice squared rate',(speed*speed).trace()/8==2*omega**2)
L=QuadraticField(5,'root5');phi=(1+L.gen())/2
check('two golden eigenvalues and irrational exchange time ratio',phi**2-phi-1==0 and (-1/phi)**2+1/phi-1==0 and phi**2 not in QQ)
payload={'all_pass':True,'checks_passed':len(checks),'checks':checks,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
 'inputs':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in [old/'173_spiraling_involution_brandt.sage',old/'180_involution_energy_ricci_compression.sage',base/'_out/fricke_dirac_cell_action_2026_09_12.json']},
 'active_basis':order,'golden_channel_matrix':[[str(x) for x in row] for row in T.rows()],
 'scope':'Exact existing-operator matching: W maps to gamma0, Q to chi, WQ to S, and quarter-phase W to iS. Physical time scale, phase selection, and full-graph dynamics are not inferred from the isolated block.'}
(base/'_out/fricke_existing_phase_match_2026_09_12.json').write_text(json.dumps(payload,indent=2,default=int)+'\n')
print(json.dumps(payload,indent=2,default=int))
