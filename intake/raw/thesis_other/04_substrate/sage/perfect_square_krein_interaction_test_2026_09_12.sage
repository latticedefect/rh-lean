"""Exact golden-mode interaction test of the finite perfect square, 2026-09-12."""
from sage.all import *
from pathlib import Path
import hashlib
import json

checks=[]
def check(name,condition):
    ok=bool(condition);checks.append({'name':name,'passed':ok})
    print(('PASS ' if ok else 'FAIL ')+name,flush=True)
    assert ok,name

K=QuadraticField(5,'q',embedding=AA(5).sqrt());q=K.gen();phi=(1+q)/2
module=BrandtModule(167)
B=matrix(K,module.hecke_matrix(2));W=matrix(K,module.hecke_matrix(167))
G=diagonal_matrix(K,[1/K(w) for w in module.monodromy_weights()])
H=3*identity_matrix(K,15)-B
pairs=[]
for j in range(15):
    hit=[i for i in range(15) if W[i,j]!=0]
    if len(hit)==1 and j<hit[0]:pairs.append((j,hit[0]))
V=matrix(K,15,len(pairs),lambda i,j:1 if i==pairs[j][0] else (-1 if i==pairs[j][1] else 0))
positive=V*vector(K,[1,-1/phi]);negative=V*vector(K,[1,phi])
check('actual_golden_embedding',V.solve_right(B*V)==matrix(K,[[0,-1],[-1,-1]]))
check('positive_golden_B_eigenvalue',B*positive==positive/phi)
check('negative_golden_B_eigenvalue',B*negative==-phi*negative)
check('G_orthogonal_modes',positive.dot_product(G*negative)==0)
check('negative_mode_G_norm',negative.dot_product(G*negative)==5+q)
check('Krein_signs',positive.dot_product(G*B*positive)>0 and negative.dot_product(G*B*negative)<0)
check('linear_H_squared_does_not_mix',negative.dot_product(G*H**2*positive)==0)

P=PolynomialRing(K,names=('eps','t','lam'));eps,t,lam=P.gens()
s=eps*vector(P,positive)+t*vector(P,negative)
gamma=vector(P,[sum(B[i,j]*(s[i]-s[j])**2 for j in range(15))/2 for i in range(15)])
res=matrix(P,H)*s-lam*gamma
action=res.dot_product(matrix(P,G)*res)/2
derivative=action.derivative(t).subs({t:0})
expected=(25*q-53)*lam**2*eps**3/2
check('exact_interaction_directional_derivative',derivative==expected)
check('mixing_coefficient_is_nonzero',25*q-53!=0)
check('mixing_disappears_in_free_action',derivative.subs({lam:0})==0)
check('mixing_is_even_in_interaction_sign',derivative.subs({lam:-lam})==derivative)
check('negative_mode_gradient_coefficient',derivative/(5+q)==(89*q-195)*lam**2*eps**3/20)

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
here=src.parent
linear_source=here.parent.parent/'11_qm_brandt_arithmetic/sage/23_ghost_decoupling_superselection.sage'
payload={'checks':checks,'exact_checks':len(checks),'all_pass':all(x['passed'] for x in checks),
         'positive_vector':[str(x) for x in positive],
         'negative_vector':[str(x) for x in negative],
         'directional_derivative':str(derivative),
         'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
         'linear_receipt_sha256':hashlib.sha256(linear_source.read_bytes()).hexdigest(),
         'scope':'An interaction coefficient in the specific real finite action and failure of invariance for its G-gradient force. Does not invalidate the linear spectral theorem or establish a continuum physical ghost identification.'}
out=here/'_out'/'perfect_square_krein_interaction_test_2026_09_12.json'
out.write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps({'exact_checks':len(checks),'all_pass':payload['all_pass'],'derivative':str(derivative),'output':str(out)}))
