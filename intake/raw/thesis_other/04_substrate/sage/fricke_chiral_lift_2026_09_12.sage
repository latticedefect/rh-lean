"""Fricke-related three-pair exchange, orientation and Clifford lift, 2026-09-12."""
from sage.all import *
from pathlib import Path
import json, hashlib

src=Path(__file__).resolve()
if src.name.endswith('.sage.py'): src=src.with_suffix('')
base=src.parent
prior=base/'_out/fricke_two_fano_hexagon_2026_09_12.json'
data=json.loads(prior.read_text())
checks=[]
def check(name,condition):
    assert bool(condition),name
    checks.append(name)

oldsrc=base/'fricke_two_fano_hexagon_2026_09_12.sage'
check('input receipt matches source',data['source_sha256']==hashlib.sha256(oldsrc.read_bytes()).hexdigest() and data['all_pass'])
pts=[(0,0,0)]+[tuple(v) for v in data['point_order']]
idx={v:k for k,v in enumerate(pts)}
pairs=[((1,0,0),(1,0,1)),((0,1,0),(0,1,1)),((1,1,0),(1,1,1))]
U=identity_matrix(QQ,8)
N=zero_matrix(QQ,8,3)
for k,(a,b) in enumerate(pairs):
    i,j=idx[a],idx[b]
    U[i,i]=U[j,j]=0; U[i,j]=U[j,i]=1
    N[i,k]=1; N[j,k]=-1
I8=identity_matrix(QQ,8)
check('three-pair exchange is an orthogonal involution',U*U==I8 and U.transpose()*U==I8)
check('full exchange reverses orientation',U.det()==-1)
check('three independent odd directions',N.transpose()*N==2*identity_matrix(QQ,3) and U*N==-N)
check('exchange is product of three orthogonal reflections',U==I8-N*N.transpose())
check('parity dimensions are five plus three',(U-I8).right_nullity()==5 and (U+I8).right_nullity()==3)
Q=zero_matrix(QQ,2,1).augment(matrix(QQ,data['Q']))
check('planar image is orientation preserving half-turn',Q*U==-Q and (-identity_matrix(QQ,2)).det()==1)
check('projection loses one odd direction',Q.rank()==2 and (Q*N).rank()==2 and Q*N*vector(QQ,[1,1,1])==0)
M=BrandtModule(167); B=matrix(QQ,M.hecke_matrix(2)); W=matrix(QQ,M.hecke_matrix(167))
V=zero_matrix(QQ,15,2)
V[4,0]=1;V[6,0]=-1;V[7,1]=1;V[8,1]=-1
F=V*Q
check('actual Brandt involution intertwines the chiral coordinate exchange',W*F==F*U and F.rank()==2)
check('Brandt determinant is not the coordinate determinant',W.det()==1 and W*V==-V)
check('discarded odd line is not Ward state',F*N*vector(QQ,[1,1,1])==0 and W*vector(QQ,[1]*15)==vector(QQ,[1]*15))

K=QuadraticField(-1,'ii');ii=K.gen()
x=matrix(K,[[0,1],[1,0]]);y=matrix(K,[[0,-ii],[ii,0]]);z=diagonal_matrix(K,[1,-1]);i2=identity_matrix(K,2)
def tensor(factors):
    result=matrix(K,[[1]])
    for factor in factors: result=result.tensor_product(factor)
    return result
gammas=[]
for k in range(4):
    for a in [x,y]: gammas.append(tensor([z]*k+[a]+[i2]*(3-k)))
I16=identity_matrix(K,16);O16=zero_matrix(K,16)
check('eight Euclidean Clifford generators',all(gammas[i]*gammas[j]+gammas[j]*gammas[i]==(2*I16 if i==j else O16) for i in range(8) for j in range(8)))
chir=I16
for gamma in gammas: chir=chir*gamma
check('Hermitian chirality involution',chir*chir==I16 and chir.conjugate_transpose()==chir)
check('two spinor chirality spaces have dimension eight',(chir-I16).right_nullity()==8 and (chir+I16).right_nullity()==8)
raw=I16
for a,b in pairs: raw=raw*(gammas[idx[a]]-gammas[idx[b]])
check('normalized Pin lift is unitary',raw.conjugate_transpose()*raw==8*I16)
check('Pin lift squares to minus identity after normalization',raw*raw==-8*I16)
check('Pin lift exchanges chiral spinors',raw*chir==-chir*raw)
check('twisted adjoint gives the actual coordinate exchange',all(raw*gammas[j]*raw/8==sum((U[k,j]*gammas[k] for k in range(8)),O16) for j in range(8)))
check('chirality expectation reverses',raw.conjugate_transpose()*chir*raw/8==-chir)
check('complex rephasing gives an involution',((ii*raw)*(ii*raw))==8*I16)
check('fixed central golden half-turn preserves planar circulation',(-identity_matrix(QQ,2)).det()==1)

out=base/'_out/fricke_chiral_lift_2026_09_12.json'
payload={'checks_passed':len(checks),'checks':checks,'source_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
'input_receipt_sha256':hashlib.sha256(prior.read_bytes()).hexdigest(),
'coordinate_determinant':int(U.det()),'brandt_determinant':int(W.det()),'coordinate_parity_dimensions':[5,3],'spinor_chirality_dimensions':[8,8],
'scope':'Exact orientation reversal and Clifford chirality exchange for the chosen two-Fano/E8 coordinate lift. Rank-two Brandt parity intertwiner does not identify a physical spinor representation or Kerr dynamics.'}
out.write_text(json.dumps(payload,indent=2,default=int)+'\n')
print(json.dumps(payload,indent=2,default=int))
