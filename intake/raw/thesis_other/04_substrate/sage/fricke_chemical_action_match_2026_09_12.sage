"""Charged oscillator kernel and the existing Fricke Clifford factorization."""
from sage.all import *
from pathlib import Path
import hashlib,json
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'):src=src.with_suffix('')
base=src.parent;checks=[]
def check(name,condition):
    assert bool(condition),name
    checks.append(name)
prior=base/'_out/fricke_existing_phase_match_2026_09_12.json'
rec=json.loads(prior.read_text())
check('existing phase receipt matches source',rec['all_pass'] and rec['checks_passed']==23 and rec['source_sha256']==hashlib.sha256((base/'fricke_existing_phase_match_2026_09_12.sage').read_bytes()).hexdigest())
K=CyclotomicField(8);zeta=K.gen();ii=zeta**2
I2=matrix(K,[[1,0],[0,1]]);W=matrix(K,[[0,1],[1,0]]);Q=matrix(K,[[1,0],[0,-1]]);S=W*Q
check('one-excitation number and charge',matrix(K,[[1,0],[0,0]])+matrix(K,[[0,0],[0,1]])==I2)
check('same charge exchange algebra',W*W==I2 and Q*Q==I2 and W*Q==-Q*W and S*S==-I2)
R=PolynomialRing(K,names=('m','nu','theta','frequency','scale','hbar','rate','energy','r'))
m,nu,theta,frequency,scale,hbar,rate,energy,r=R.gens()
Wr=W.change_ring(R);Qr=Q.change_ring(R);Sr=S.change_ring(R);Ir=I2.change_ring(R)
D=m*Wr+nu*Qr
check('charged oscillator scalar kernel has the stated Clifford factorization',D*D==(m*m+nu*nu)*Ir)
check('Dirac factor has determinant minus scalar kernel',D.det()==-(m*m+nu*nu))
check('substituting Matsubara shift preserves cross term',(D*D).subs({nu:frequency+theta})==(m*m+frequency**2+2*frequency*theta+theta**2)*Ir)
charge_kernel=m*m*Ir+(frequency*Ir+theta*Qr)**2
check('fixed-frequency physical charge doublet has opposite chemical shifts',charge_kernel==(m*m+frequency**2+theta**2)*Ir+2*frequency*theta*Qr)
check('zero Fourier mode has the same charge-doublet scalar square',charge_kernel.subs({frequency:0})==(D*D).subs({nu:theta}))
check('opposite-frequency charge conjugation preserves each scalar kernel',(-frequency-theta)**2==(frequency+theta)**2)
rot=diagonal_matrix(K,[zeta**(-1),zeta])
check('constant frame is unitary',rot.conjugate_transpose()*rot==I2)
check('constant frame sends W to iS and fixes charge',rot*W*rot.conjugate_transpose()==ii*S and rot*Q*rot.conjugate_transpose()==Q)
Dr=rot.change_ring(R)*D*rot.conjugate_transpose().change_ring(R)
check('chemical term survives the same frame change',Dr==ii*m*Sr+nu*Qr)
check('scalar Gaussian and Dirac squared have different determinant powers',(D*D).det()==(m*m+nu*nu)**2)
check('oscillator one-excitation Hamiltonian is a scalar',(energy*Ir)*Qr==Qr*(energy*Ir) and (energy*Ir).charpoly('x')==(PolynomialRing(R,'x').gen()-energy)**2)
check('Dirac factor is not the oscillator excitation Hamiltonian',D*Qr-Qr*D==2*m*Sr)
# Keep a symbolic unit-circle holonomy z and the exact bosonic Euler factor.
L=LaurentPolynomialRing(R,'z');z=L.gen(); Z=diagonal_matrix(L,[z,z**(-1)])
WL=W.change_ring(L);QL=Q.change_ring(L);SL=S.change_ring(L);IL=I2.change_ring(L)
check('holonomy reverses under exchange',WL*Z*WL==Z.inverse())
check('Fricke phase family doubles the chemical holonomy',Z*WL*Z.inverse()==Z**2*WL)
check('dressed exchange remains an involution',(Z*WL*Z.inverse())**2==IL)
check('one-excitation twisted trace', (r*Z).trace()==r*(z+z**(-1)))
check('bosonic local denominator is charged-pair determinant',(IL-r*Z).det()==1-r*(z+z**(-1))+r**2)
check('twisted trace is not similarity conjugation',(Z*(energy*IL)*Z.inverse()).trace()==2*energy and Z.trace()!=2)
Zd=matrix(L,2,2,lambda a,b:ii*rate*z*Z[a,b].derivative(z))
check('time dependent frame supplies fixed unit-charge connection',ii*hbar*Zd*Z.inverse()==-hbar*rate*QL)
# Two channel action uses the actual induced Brandt hopping and same embedding.
T=matrix(K,[[0,1],[1,1]]);A=W.tensor_product(T);chi=Q.tensor_product(I2);S4=S.tensor_product(I2);rot4=rot.tensor_product(I2)
D4=scale*A.change_ring(R)+nu*chi.change_ring(R)
check('Brandt two channel factor has the same Clifford square',D4*D4==scale**2*I2.tensor_product(T*T).change_ring(R)+nu**2*identity_matrix(R,4))
check('Brandt factor matches pseudoscalar channels after constant rotation',rot4.change_ring(R)*D4*rot4.conjugate_transpose().change_ring(R)==scale*ii*S4.change_ring(R)*I2.tensor_product(T).change_ring(R)+nu*chi.change_ring(R))
M=BrandtModule(167);B=matrix(K,M.hecke_matrix(2));W15=matrix(K,M.hecke_matrix(167));G=diagonal_matrix(K,[1/w for w in M.monodromy_weights()]);order=[4,7,6,8]
E=matrix(K,15,4,lambda a,b:1 if a==order[b] else 0)
check('factorization uses the actual weighted Brandt block',E.conjugate_transpose()*G*B*E==A and W15*E==E*W.tensor_product(I2))
# Normalized Satake pair -> weight-two Bass polynomial (r=sqrt(2)*u).
F=QuadraticField(5,'root5');phi=(1+F.gen())/2
P=PolynomialRing(F,'u');u=P.gen()
b1=1/phi;b2=-phi
den=(1-b1*u+2*u*u)*(1-b2*u+2*u*u)
Bg=matrix(F,[[0,-1],[-1,-1]])
check('golden chemical denominators equal the actual golden Bass determinant',den==(identity_matrix(P,2)-u*Bg.change_ring(P)+2*u*u*identity_matrix(P,2)).det())
check('golden denominator coefficients are rational',den==1+u+3*u*u+2*u**3+4*u**4)
payload={'all_pass':True,'checks_passed':len(checks),'checks':checks,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'input_receipt_sha256':hashlib.sha256(prior.read_bytes()).hexdigest(),
 'golden_paired_denominator':str(den),'scope':'Exact action-kernel factorization, phase and weighted active-block identities. The Dirac factor is an auxiliary square root, not the original oscillator Hamiltonian or a statistics identification.'}
(base/'_out/fricke_chemical_action_match_2026_09_12.json').write_text(json.dumps(payload,indent=2)+'\n')
print(json.dumps(payload,indent=2))
