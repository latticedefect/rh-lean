"""Weighted hopping, pseudoscalar extraction, and fixed-lift mass selection."""
from sage.all import *
from pathlib import Path
import hashlib,json
src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
base=src.parent; checks=[]
def check(name,condition):
    assert bool(condition),name
    checks.append(name)
prior=base/'_out/fricke_dirac_cell_action_2026_09_12.json'
receipt=json.loads(prior.read_text())
check('input source matches 37-check receipt',receipt['all_pass'] and receipt['checks_passed']==37 and receipt['source_sha256']==hashlib.sha256((base/'fricke_dirac_cell_action_2026_09_12.sage').read_bytes()).hexdigest())
K=QuadraticField(-1,'ii'); ii=K.gen()
X=matrix(K,[[0,1],[1,0]]); Y=matrix(K,[[0,-ii],[ii,0]]); Z=matrix(K,[[1,0],[0,-1]]); I2=identity_matrix(K,2); I4=identity_matrix(K,4)
g=[X.tensor_product(I2)]+[(ii*Y).tensor_product(s) for s in [X,Y,Z]]
chi=Z.tensor_product(I2); S=g[0]*chi; Q=ii*S
check('same lift and Hermitian generator',S*S==-I4 and S.transpose()==-S and Q.conjugate_transpose()==Q and Q*Q==I4)
paulis=[I2,X,Y,Z]; basis=[a.tensor_product(b) for a in paulis for b in paulis]
constraints=[I2.tensor_product(p) for p in [X,Y,Z]]+[S]
commutators=matrix(K,[[x for F in constraints for x in (A*F-F*A).list()] for A in basis]).transpose()
check('spin-rotation and fixed-lift commutant has complex dimension two',commutators.right_nullity()==2)
check('identity and original exchange generator span the commutant',all(A*F==F*A for A in [I4,Q] for F in constraints) and matrix(K,[I4.list(),Q.list()]).rank()==2)
M=BrandtModule(167); B=matrix(QQ,M.hecke_matrix(2)); T=matrix(QQ,M.hecke_matrix(11)); W=matrix(QQ,M.hecke_matrix(167)); weights=M.monodromy_weights()
G=diagonal_matrix(QQ,[1/w for w in weights]); adj=lambda A:G.inverse()*A.transpose()*G
check('B2 is self-adjoint in its actual metric',adj(B)==B)
check('T11 is self-adjoint in its actual metric',adj(T)==T)
check('both weighted anti-self-adjoint extractions vanish',(B-adj(B)).is_zero() and (T-adj(T)).is_zero())
C=[0,1,2,11]; BC=B.matrix_from_rows_and_columns(C,C); TC=T.matrix_from_rows_and_columns(C,C)
block=B.matrix_from_rows_and_columns([0,1],[0,1]); G2=G.matrix_from_rows_and_columns([0,1],[0,1])
Araw=(block-block.transpose())/2
check('unweighted two-vertex asymmetry reproduces the formal lift',(Araw.change_ring(K)).tensor_product(I2)==-S/2)
check('same extraction vanishes with weighted adjoint',block-G2.inverse()*block.transpose()*G2==zero_matrix(QQ,2))
cr=[3,-1,ii,1]; dr=[1,9,-ii,3]
Dshown=sum((cr[j]*g[j]+dr[j]*chi*g[j] for j in range(4)),zero_matrix(K,4))/4+(I4+chi+g[0]*g[3]-ii*g[1]*g[2])/4
check('assembled chapter expression equals actual T11 block',Dshown==TC.change_ring(K))
Hraw=g[0]*Dshown
Hherm=(Hraw+Hraw.conjugate_transpose())/2
extract=lambda H:(Q*H).trace()/4
check('published finite bilinear is not by itself a Hermitian rest Hamiltonian',Hraw!=Hraw.conjugate_transpose())
check('Hermitian completion contains zero target pseudoscalar coefficient',extract(Hherm)==0)
check('Fricke averaging does not manufacture the absent coefficient',extract((Hherm-S*Hherm*S)/2)==0)
# Universal coefficient extraction, in the fixed Chapter 10 spinor basis.
R=PolynomialRing(K,names=('a0','a1','a2','a3','r01','j01','r02','j02','r03','j03','r12','j12','r13','j13','r23','j23','ms','mp','h','c','s','k','energy'))
vv=R.gens(); diag=vv[:4]; ms,mp,h,c,s,k,energy=vv[16:]
H=diagonal_matrix(R,diag); pos=4
for r in range(4):
    for t in range(r+1,4):
        re,im=vv[pos:pos+2]; pos+=2
        H[r,t]=re+ii*im; H[t,r]=re-ii*im
QR=Q.change_ring(R); SR=S.change_ring(R); C5=chi.change_ring(R); G0=g[0].change_ring(R); I=identity_matrix(R,4)
check('coefficient extraction is the two imaginary chiral links',(QR*H).trace()/4==-(vv[7]+vv[13])/2)
Hreal=H.subs({vv[j]:0 for j in [5,7,9,11,13,15]})
check('every real symmetric four-component Hamiltonian has zero target coefficient',(QR*Hreal).trace()==0 and Hreal.transpose()==Hreal)
Hrest=ms*G0+mp*QR-h*C5
check('projection extracts the specified rest coefficient',(QR*Hrest).trace()/4==mp)
check('fixed exchange averages rest mass to its pseudoscalar part',(Hrest-SR*Hrest*SR)/2==mp*QR)
check('fixed exchange invariance forces scalar and axial terms to vanish',-SR*Hrest*SR-Hrest==-2*ms*G0+2*h*C5)
check('three rest coefficient matrices are independent',matrix(K,[g[0].list(),Q.list(),chi.list()]).rank()==3)
check('mass eigenvalues depend only on squared magnitude',Hrest.charpoly('z')==PolynomialRing(R,'z')([ (ms*ms+mp*mp+h*h)**2,0,-2*(ms*ms+mp*mp+h*h),0,1]))
U=c*I-ii*s*C5; Ud=c*I+ii*s*C5
check('chiral phase rotation formula',U*G0*Ud==(c*c-s*s)*G0+2*c*s*QR)
check('chiral phase rotation norm',Ud*U==(c*c+s*s)*I)
Hlink=k*matrix(R,[[0,c+ii*s],[c-ii*s,0]]).tensor_product(identity_matrix(R,2))
check('phase-bearing hopping supplies pseudoscalar component',Hlink==k*c*G0-k*s*QR)
check('link coefficient is minus hopping times sine',(QR*Hlink).trace()/4==-k*s)
check('quarter-turn link realizes exact original generator',Hlink.subs({c:0,s:-1})==k*QR)
check('phase-bearing hopping norm fixes mass magnitude',Hlink*Hlink==k*k*(c*c+s*s)*I)
shift=energy*I+mp*QR
check('internal energy offset leaves splitting and lift intact',shift.charpoly('z')==((PolynomialRing(R,'z').gen()-energy)**2-mp**2)**2 and shift*SR==SR*shift)
out={'all_pass':True,'checks_passed':len(checks),'checks':checks,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),'input_receipt_sha256':hashlib.sha256(prior.read_bytes()).hexdigest(),
     'brandt_weights':[int(w) for w in weights],'B2_chiral_block':[[str(x) for x in r] for r in BC.rows()],'T11_chiral_block':[[str(x) for x in r] for r in TC.rows()],
     'hermitian_completed_T11_rest_matrix':[[str(x) for x in r] for r in Hherm.rows()],
     'target_coefficient_from_completed_T11':str(extract(Hherm)),
     'scope':'Exact weighted extraction and conditional fixed-lift phase selection. No physical coupling, occupied cell state, or Kerr frequency is inferred.'}
(base/'_out/fricke_coupling_extraction_2026_09_12.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
